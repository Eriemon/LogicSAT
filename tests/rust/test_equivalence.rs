//! Black-box tests. Each run sees only the executable and these source files.
use std::fs;
use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

fn run(args: &str, inputs: &[(&str, &str)], stdin: &str, status: i32) -> String {
    static SERIAL: AtomicUsize = AtomicUsize::new(0);
    let name = format!(
        "logic-{}-{}",
        std::process::id(),
        SERIAL.fetch_add(1, Ordering::Relaxed)
    );
    let dir = std::env::temp_dir().join(name);
    fs::create_dir(&dir).unwrap();
    for (path, data) in inputs {
        fs::write(dir.join(path), data).unwrap();
    }
    let mut process = Command::new(env!("CARGO_BIN_EXE_logicsat"))
        .current_dir(&dir)
        .env_clear()
        .env("PATH", dir.join("empty"))
        .args(args.split_whitespace())
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    process
        .stdin
        .take()
        .unwrap()
        .write_all(stdin.as_bytes())
        .unwrap();
    let reply = process.wait_with_output().unwrap();
    for (path, _) in inputs {
        fs::remove_file(dir.join(path)).unwrap();
    }
    fs::remove_dir(dir).unwrap();
    assert_eq!(reply.status.code(), Some(status), "{args}: {reply:?}");
    if status != 0 && !reply.stderr.is_empty() {
        assert!(reply.stdout.is_empty());
        return String::from_utf8(reply.stderr).unwrap();
    }
    String::from_utf8(reply.stdout).unwrap()
}

#[test]
fn dimacs_models_and_independent_replay() {
    // The four binary clauses forbid one distinct input each.
    let bank = ["1 2 0", "1 -2 0", "-1 2 0", "-1 -2 0"];
    for mask in 0u8..16 {
        let mut cnf = format!("p cnf 2 {}\n", mask.count_ones());
        for (i, row) in bank.iter().enumerate() {
            if mask & (1 << i) != 0 {
                cnf.push_str(row);
                cnf.push('\n');
            }
        }
        let input = [("q", &cnf[..])];
        let answer = run("sat q", &input, "", 0);
        if mask == 15 {
            assert_eq!(run("drup q", &input, &answer, 0), "VERIFIED RUP\n");
            run("drup q", &input, "0\n", 2);
        } else {
            assert!(answer.starts_with("s SATISFIABLE"));
            let bits: Vec<_> = answer
                .lines()
                .nth(1)
                .unwrap()
                .split_whitespace()
                .skip(1)
                .take(2)
                .map(|s| usize::from(!s.starts_with('-')))
                .collect();
            assert_eq!(mask & (1 << (2 * bits[0] + bits[1])), 0);
        }
    }
    run("sat q", &[("q", "p cnf 1 1\n2 0\n")], "", 2);
}

#[test]
fn compare_modes_for_undefined_literal() {
    let sides = [
        ("g", "module m(input x,output y);assign y=x;endmodule"),
        (
            "i",
            "module m(input x,output y);assign y=(x===1'bx)?1'b1:x;endmodule",
        ),
    ];
    let r = run("equiv m g -- i -verify", &sides, "", 1);
    assert!(r.contains("v 1 x 0") && r.contains("gold=0 gate=1"));
    assert!(run("equiv m g -- i -enable_undef", &sides, "", 0).contains("gold=x gate=1"));
    assert!(run(
        "equiv m g -- i -enable_undef -set-def-inputs",
        &sides,
        "",
        0
    )
    .contains("s EQUIVALENT"));
}

#[test]
fn whole_model_constraints_and_enumeration() {
    let file = [(
        "a",
        "module m(input [1:0] a,b, output [2:0] s); assign s=a+b; endmodule",
    )];
    let rows = run("sat m a -all", &file, "", 0);
    assert!(rows.contains("EXHAUSTED 16"));
    for i in 0..4 {
        for j in 0..4 {
            let pattern = format!("v 1 a {i:02b}\nv 1 b {j:02b}\nv 1 s {:03b}", i + j);
            assert_eq!(rows.matches(&pattern).count(), 1);
        }
    }
    assert!(run("sat m a -set a 3 -set b 2 -prove s 5", &file, "", 0).contains("s PROVED"));
    run(
        "sat m a -set a 3 -set b 2 -set s 1 -prove s 1",
        &file,
        "",
        2,
    );
    run("sat m a -set a 4", &file, "", 2);
}

#[test]
fn bytes_and_proof_bind_to_rtl() {
    let inputs = [
        ("g", "module f(input a,b,output x); assign x=a&b; endmodule"),
        ("i", "module f(input a,b,output x); assign x=b&a; endmodule"),
        (
            "bad",
            "module f(input a,b,output x); assign x=b|a; endmodule",
        ),
    ];
    let proof = run("prove f g -- i", &inputs, "", 0);
    assert!(proof.starts_with("c PROVED"));
    assert_eq!(run("check f g -- i", &inputs, &proof, 0), "VERIFIED RUP\n");
    run("check f g -- bad", &inputs, &proof, 2);
    let db = run("cnf f g -- i", &inputs, "", 0);
    assert_eq!(
        run("drup in.cnf", &[("in.cnf", &db)], &proof, 0),
        "VERIFIED RUP\n"
    );
}

#[test]
fn limited_proof_is_never_promoted() {
    let inputs = [
        (
            "a",
            "module f(input clk,d,output reg y);always @(posedge clk) y<=d; endmodule",
        ),
        (
            "b",
            "module f(input clk,d,output reg y);always @(posedge clk) y<=0; endmodule",
        ),
    ];
    assert_eq!(
        run("equiv f a -- b -seq 1 -set-init-zero", &inputs, "", 0),
        "s BOUNDED 1\n"
    );
    let out = run(
        "equiv f a -- b -seq 2 -set-init-zero -set-at 1 d 1",
        &inputs,
        "",
        0,
    );
    assert!(out.contains("v 2 y gold=1 gate=0"));
    run("equiv f a -- b -seq 2", &inputs, "", 2);
    assert!(run(
        "sat f a -tempinduct -seq 2 -set d 1 -set-init y 1 -prove y 1",
        &inputs,
        "",
        0
    )
    .contains("s INDUCTIVE"));
}

#[test]
fn truncation_never_restores_lost_carry() {
    let inputs=[("g","module f(input [2:0] a,b,output [3:0] y);assign y=a+b; endmodule"),
        ("i","module f(input [2:0] a,b,output [3:0] y);wire [2:0] t=a+b; assign y={1'b0,t}; endmodule")];
    assert!(run("equiv f g -- i -set a 7 -set b 1", &inputs, "", 0).contains("gold=1000 gate=0000"));
    assert!(run("equiv f g -- i -verify", &inputs, "", 1).contains("s COUNTEREXAMPLE"));
}

#[test]
fn renamed_state_still_needs_transition_closure() {
    let a =
        "module m(input c,r,d,output reg q);always @(posedge c) if(r) q<=0; else q<=d; endmodule";
    let b="module m(input c,r,d,output q); reg inverted; always @(posedge c) if(r) inverted<=1; else inverted<=~d; assign q=~inverted; endmodule";
    let bad = b.replace("<=~d", "<=d");
    let files = [("a", a), ("b", b), ("bad", &bad)];
    assert!(run("induct m a -- b -reset r 1", &files, "", 0).contains("s INDUCTIVE"));
    assert!(!run("induct m a -- bad -reset r 1 -verify", &files, "", 1).contains("s INDUCTIVE"));
}

#[test]
fn assertions_use_declared_assumptions() {
    let f=[("p","module m(input a,output y); assign y=~a; always @* begin assume(a);assert(!y);end endmodule")];
    assert!(run("sat m p -prove-asserts -set-assumes", &f, "", 0).contains("s PROVED"));
    assert!(run("sat m p -prove-asserts", &f, "", 0).contains("s COUNTEREXAMPLE"));
}

#[test]
fn eqy_checks_every_selected_output_and_rejects_unhandled_rules() {
    let gold = "module a(input u,output y,z); assign y=u; assign z=~u; endmodule";
    let gate = "module b(input v,output y,z); assign y=v; assign z=~v; endmodule";
    let job="[gold]\nread_verilog -sv g.v\nprep -top a\n[gate]\nread_verilog -sv i.v\nprep -top b\n[match a]\ngold-match u v\n[partition a]\nname pair y,z\n[strategy fallback]\nuse dummy\n[strategy local]\nuse sat\ndepth 4\n";
    let files = [("job.eqy", job), ("g.v", gold), ("i.v", gate)];
    let out = run("eqy job.eqy", &files, "", 0);
    assert!(out.contains("partition pair PASS") && out.contains("s EQUIVALENT"));
    let mutation = gate.replace("~v", "v");
    let invalid = job.replace("use sat", "use not-an-engine");
    assert!(run(
        "eqy job.eqy",
        &[("job.eqy", job), ("g.v", gold), ("i.v", &mutation)],
        "",
        2
    )
    .contains("s COUNTEREXAMPLE"));
    run(
        "eqy job.eqy",
        &[("job.eqy", &invalid), ("g.v", gold), ("i.v", gate)],
        "",
        1,
    );
}

#[test]
fn script_assumptions_and_undefined_query() {
    let script="read_verilog -sv p.v\nprep -top test\nsat -enable_undef -set-def-inputs -set a 1 -prove y 0 -verify";
    let file = "module test(input a,output y);assign y=~a;endmodule";
    let input = [("task.ys", script), ("p.v", file)];
    assert!(run("-s task.ys", &input, "", 0).contains("s PROVED"));
    let r = run("sat test p.v -set-any-undef a -show y", &input, "", 0);
    assert!(r.contains("v 1 y x"));
    let all = run("sat test p.v -enable_undef -all", &input, "", 0);
    assert_eq!(all.matches("s SATISFIABLE").count(), 3);
}

#[test]
fn larger_width_keeps_independent_product_columns() {
    let a = "module mac(input [3:0] a,b,input [7:0] c,output [7:0] y); assign y=a*b+c;endmodule";
    let b = "module mac(input [3:0] a,b,input [7:0] c,output [7:0] y);
      wire [7:0] row [0:3];
      genvar k;
      generate for(k=0;k<4;k=k+1) begin : term
        assign row[k]={4'b0,b & {4{a[k]}}} << k;
      end endgenerate
      assign y=(row[0]+row[2])+(row[1]+row[3])+c;
    endmodule";
    assert!(run("equiv mac a -- b", &[("a", a), ("b", b)], "", 0).contains("s EQUIVALENT"));
    let dropped = b.replace("row[1]+row[3]", "row[1]");
    let mismatch = run(
        "equiv mac a -- b -verify",
        &[("a", a), ("b", &dropped)],
        "",
        1,
    );
    assert!(mismatch.contains("s COUNTEREXAMPLE"));
}

#[test]
fn storage_invariant_checks_write_enable_not_only_data() {
    let a = "module m(input c,d,e,output reg y); reg [0:0] ram [0:1];
    always @(posedge c) begin if(e) ram[0]<=d; y<=ram[0]; end
    always @(posedge d) ram[1]<=e; endmodule";
    let changed = a.replace("if(e)", "if(!e)");
    assert!(run("induct m a -- a", &[("a", a)], "", 0).contains("EVENT_INDUCTIVE"));
    assert!(run(
        "induct m a -- b -verify",
        &[("a", a), ("b", &changed)],
        "",
        1
    )
    .contains("UNKNOWN"));
}

#[test]
fn certificate_deletions_and_ordered_hints() {
    let file = [("q", "p cnf 1 2\n1 0\n-1 0\n")];
    let converted = run("derive q", &file, "0\n", 0);
    assert!(run("lrat q", &file, &converted, 0).contains("VERIFIED LRAT"));
    run("lrat q", &file, "3 0 1 0\n", 2);
    run("drup q", &file, "d 1 0\n0\n", 2);
    run("drat q", &file, "0\n0\n", 2);
    run("drup q", &file, "2 0\n0\n", 2);
}

#[test]
fn parameter_override_changes_the_child_width() {
    let child =
        "module copy #(parameter W=2) (input [W-1:0] i,output [W-1:0] o); assign o=i;endmodule";
    let top = "module system_top(input [4:0] a,output [4:0] y);
              copy #(.W(5)) u(.i(a),.o(y));endmodule";
    let file = [("top.v", top), ("lib.v", child)];
    let result = run("sat system_top top.v lib.v -set a 19 -show y", &file, "", 0);
    assert!(result.contains("v 1 y 10011"));
    run("read system_top top.v", &file, "", 2);
}

#[test]
fn multi_event_requires_matching_edges() {
    let p = "module edges(input x,u,v,output reg a,b);
      initial a=0; initial b=0;
      always @(posedge u) a<=x;
      always @(negedge v) b<=a;
      endmodule";
    let wrong = p.replace("negedge v", "posedge v");
    let f = [("good", p), ("wrong", wrong.as_str())];
    assert!(run("induct edges good -- good", &f, "", 0).contains("EVENT_INDUCTIVE"));
    run("induct edges good -- wrong", &f, "", 2);
}

#[test]
fn divisor_branch_and_intermediate_digit_are_both_obligations() {
    // Signed residual register and a separate quotient register.
    let a = "module div(input [5:0] n,input [2:0] d,output reg [5:0] q,r);
      integer j;
      always @* begin
        r=0; q=0;
        for(j=5;j>=0;j=j-1) begin
          r={r[4:0],n[j]};
          if(r[5]) r=r+d; else r=r-d;
          q[j]=!r[5];
        end
        if(r[5]) r=r+d;
      end
    endmodule";
    let b = "module div(input [5:0] n,input [2:0] d,output wire [5:0] q,r);
        assign q=d!=0 ? n/d : 63-n[5];
        assign r=d!=0 ? n%d : n; endmodule";
    let eq = run(
        "equiv div left -- right",
        &[("left", a), ("right", b)],
        "",
        0,
    );
    assert!(eq.contains("s EQUIVALENT"), "{eq}");
    for variant in [
        b.replace("63-n[5]", "63"),
        b.replace("n/d", "(n/d)^2"),
        b.replace("n%d", "(n%d)^1"),
    ] {
        let err = run(
            "equiv div left -- right -verify",
            &[("left", a), ("right", &variant)],
            "",
            1,
        );
        assert!(err.contains("COUNTEREXAMPLE"));
    }
}

#[test]
fn finite_state_proof_rejects_wrong_explicit_encoding() {
    let a = "module a(input clk,d,output reg y); initial y=0;always @(posedge clk)y<=d;endmodule";
    let b = "module b(input clk,d,output reg y); initial y=0;always @(posedge clk)y<=d;endmodule";
    let ok="[gold]\nread_verilog g.v\nprep -top a\n[gate]\nread_verilog i.v\nprep -top b\n[recode a y]\n0 0\n1 1\n[strategy k]\nuse sat\ndepth 3\n";
    let bad = ok.replace("1 1", "1 0");
    assert!(run(
        "eqy ok.eqy",
        &[("ok.eqy", ok), ("g.v", a), ("i.v", b)],
        "",
        0
    )
    .contains("INDUCTIVE"));
    assert!(run(
        "eqy bad.eqy",
        &[("bad.eqy", &bad), ("g.v", a), ("i.v", b)],
        "",
        1
    )
    .contains("violated"));
}

#[test]
fn offset_select_and_macros_are_context_sensitive() {
    let h = "`define PAIR(X,Y) {X,Y}\n`define K 1\n";
    let d = "`include \"defs.vh\"\nmodule sub(input [3:0] a,output [1:0] y);
     wire [7:4] z=a;
     assign y=`PAIR(z[7],1'b`K);
     endmodule";
    let files = [("defs", h), ("d", d)];
    assert!(run("sat sub d -I=defs.vh=defs -set a 8 -show y", &files, "", 0).contains("v 1 y 11"));
    assert!(run("sat sub d -I=defs.vh=defs -set a 7 -show y", &files, "", 0).contains("v 1 y 01"));
    run("read sub d", &files, "", 2);
}

#[test]
fn zero_delay_cycle_and_overlapping_drivers_do_not_prove() {
    let overlap = "module m(input c, d, output reg [1:0] q);
        always @(posedge c) q[0]<=d; always @(posedge c) q[0]<=~d;
        endmodule";
    let independent = overlap.replace("q[0]<=~d", "q[1]<=~d");
    let looped = "module m(input a, output y); wire u;assign y=a&u;assign u=~y;endmodule";
    run("read m d", &[("d", looped)], "", 2);
    run("read m d", &[("d", overlap)], "", 2);
    let r = run(
        "sat m d -seq 2 -set-init-zero -set d 1 -show q",
        &[("d", &independent)],
        "",
        0,
    );
    assert!(r.contains("v 2 q 01"));
}

#[test]
fn signed_cast_extends_before_addition() {
    let code = "module f(input [3:0] a,b,output [4:0] s);assign s=$signed(a)+$signed(b);endmodule";
    assert!(run("sat f d -set a 15 -set b 2 -show s", &[("d", code)], "", 0).contains("s 00001"));
}

#[test]
fn eqy_unknowns_are_directional() {
    let job="[gold]\nread_verilog g.v\nprep -top m\n[gate]\nread_verilog i.v\nprep -top m\n[strategy s]\nuse sat\n";
    let zero = "module m(input a, output y);assign y=1'b0;endmodule";
    let any = "module m(input a, output y);assign y=1'bx;endmodule";
    let tied = "module m(input a, output y);wire z=1'bx;assign y=z^z;endmodule";
    assert!(run(
        "eqy input.eqy",
        &[("input.eqy", job), ("g.v", any), ("i.v", zero)],
        "",
        0
    )
    .contains("EQUIVALENT"));
    assert!(run(
        "eqy input.eqy",
        &[("input.eqy", job), ("g.v", zero), ("i.v", any)],
        "",
        2
    )
    .contains("COUNTEREXAMPLE"));
    assert!(run(
        "eqy input.eqy",
        &[("input.eqy", job), ("g.v", zero), ("i.v", tied)],
        "",
        0
    )
    .contains("EQUIVALENT"));
}

#[test]
fn the_base_case_cannot_be_skipped() {
    let f = [(
        "d",
        "module f(input clk,output reg q); initial q=1; always @(posedge clk) q<=0; endmodule",
    )];
    let report = run(
        "sat f d -tempinduct -maxsteps 2 -prove q 0 -verify",
        &f,
        "",
        1,
    );
    assert!(report.contains("COUNTEREXAMPLE") && report.contains("v 1 q 1"));
    let delayed = run(
        "sat f d -tempinduct -seq 2 -maxsteps 3 -prove q 0 -verify",
        &f,
        "",
        0,
    );
    assert!(delayed.contains("INDUCTIVE") && delayed.contains("prefix=2"));
}

#[test]
fn formal_lifetimes_and_initial_frame() {
    let src="module m(input a,output y); (* anyconst *) reg k; (* anyseq *) reg s; assign y = (k ^ s) | $initstate; endmodule";
    let files = [("main", src)];
    let stable = run(
        "sat m main -seq 2 -set-def-formal -set-at 1 k 0 -set-at 2 k 1",
        &files,
        "",
        0,
    );
    assert_eq!(stable, "s UNSATISFIABLE\n");
    let fresh = run(
        "sat m main -seq 2 -set-def-formal -set k 1 -set-at 1 s 0 -set-at 2 s 1 -show y",
        &files,
        "",
        0,
    );
    assert!(fresh.contains("v 1 y 1") && fresh.contains("v 2 y 0"));
}

#[test]
fn reruns_and_x_projection_match_the_reference() {
    let files = [("d", "module m(input a,b,output y);assign y=a&b;endmodule")];
    for (options, count) in [
        ("-max 1 -show y", 2),
        ("-max 2 -show-inputs", 3),
        ("-all -show y", 2),
    ] {
        let out = run(&format!("sat m d {options}"), &files, "", 0);
        assert_eq!(out.matches("s SATISFIABLE").count(), count);
    }
    assert!(run("sat m d -max_undef -show y", &files, "", 0).contains("y x"));
    assert!(run(
        "sat m d -seq 2 -set-def-inputs -set-all-undef-at 2 a -show a",
        &files,
        "",
        0
    )
    .contains("v 2 a x"));
    assert!(run("sat m d -set a 0 -set y 1 -verify", &files, "", 1).contains("UNSATISFIABLE"));
    run("sat m d -set a 0 -set y 1 -falsify", &files, "", 0);
    run(
        "sat m d -set a 0 -prove y 0 -falsify-no-timeout",
        &files,
        "",
        1,
    );
    run("sat m d -set a 1 -prove y 0 -falsify", &files, "", 0);
    run("sat m d -select-solver missing", &files, "", 2);
}

#[test]
fn base_and_step_have_distinct_outcomes() {
    let files = [(
        "d",
        "module m(input c,output reg q);initial q=0;always @(posedge c)q<=q;endmodule",
    )];
    let base = run(
        "sat m d -tempinduct-baseonly -maxsteps 3 -prove q 0",
        &files,
        "",
        0,
    );
    assert!(base.contains("BASE_CHECKED 3") && !base.contains("INDUCTIVE"));
    let step = run(
        "sat m d -tempinduct-inductonly -maxsteps 4 -initsteps 1 -stepsize 2 -prove q 0",
        &files,
        "",
        0,
    );
    assert!(step.contains("STEP_PROVED 2"));
    assert!(run(
        "sat m d -tempinduct-def -tempinduct-skip 1 -maxsteps 4 -prove q 0",
        &files,
        "",
        0
    )
    .contains("CONDITIONAL_INDUCTION"));
    run("sat m d -tempinduct -all -prove q 0", &files, "", 2);
}

#[test]
fn solver_domain_and_explicit_blackbox() {
    let f = [(
        "src",
        "module d(input [2:0] a,b, output [2:0] q); assign q=a/b;endmodule",
    )];
    for flag in ["-ignore-div-by-zero", "-ignore_div_by_zero"] {
        assert!(run(&format!("sat d src -set b 0 {flag}"), &f, "", 0).contains("UNSATISFIABLE"));
    }
    let b = [(
        "box",
        "(* blackbox *) module hidden(input a,output z);endmodule
                  module m(input a,output z);hidden u(.a(a),.z(z));endmodule",
    )];
    run("sat m box -prove z 0", &b, "", 2);
    for flag in ["-ignore-unknown-cells", "-ignore_unknown_cells"] {
        assert!(run(&format!("sat m box {flag} -all -show z"), &b, "", 0).contains("EXHAUSTED 2"));
    }
}

#[test]
fn pads_keep_drive_enable_and_released_input() {
    let files = [(
        "d",
        "module m(input tx,en,inout pin,output y);assign pin=en?tx:1'bz;assign y=pin;endmodule",
    )];
    assert!(run(
        "sat m d -set tx 1 -set en 0 -set pin$external 0 -show y -show pin$oe",
        &files,
        "",
        0
    )
    .contains("y 0"));
    let out = run(
        "sat m d -set tx 1 -set en 1 -set pin$external 0 -show y -show pin$oe",
        &files,
        "",
        0,
    );
    assert!(out.contains("y 1") && out.contains("pin$oe 1"));
}

#[test]
fn wildcard_match_capture_and_strategy_order() {
    let a = "module a(input [1:0] d,output [1:0] lane_2); assign lane_2=d; endmodule";
    let b = "module b(input [1:0] d,output [1:0] z2); assign z2=d; endmodule";
    let script = r"[options]
splitnets on
insbuf on
[gold]
read_verilog a.v
prep -top a
[gate]
read_verilog b.v
prep -top b
[match *]
nodefault
gold-match d
final-gold-match /lane_(?P<num>[0-9]+)/ z\g<num>
[collect *]
solo lane_*
[strategy skip]
use dummy
[strategy proof]
use sat
apply *
depth 2
";
    let files = [("a.v", a), ("b.v", b), ("job.eqy", script)];
    let r = run("eqy -j 2 job.eqy", &files, "", 0);
    assert!(
        r.contains("SKIP") && r.contains("lane_2[0] PASS") && r.contains("lane_2[1] PASS"),
        "{r}"
    );
    let glob = script.replace(r"/lane_(?P<num>[0-9]+)/ z\g<num>", r"lane_* z\1");
    run(
        "eqy job.eqy",
        &[("a.v", a), ("b.v", b), ("job.eqy", &glob)],
        "",
        0,
    );
    let broken = glob.replace("apply *", "noapply *");
    run(
        "eqy job.eqy",
        &[("a.v", a), ("b.v", b), ("job.eqy", &broken)],
        "",
        2,
    );
}

#[test]
fn selectors_and_timestep_precedence() {
    let files = [(
        "d",
        "module m(input [3:0] a,b,output [3:0] y); assign y=a&b;endmodule",
    )];
    let v = run(
        "sat m d -seq 2 -set b 15 -set a 7 -set-at 2 a[1:0] 0 -show a -show y[2:0] -prove y a",
        &files,
        "",
        0,
    );
    assert!(v.contains("BOUNDED 2"));
    let v = run(
        "sat m d -seq 2 -set b 15 -set a 7 -set-at 2 a[1:0] 0 -show y[2:0]",
        &files,
        "",
        0,
    );
    assert!(v.contains("v 1 y[2:0] 111") && v.contains("v 2 y[2:0] 100"));
    run("sat m d -set a[5] 1", &files, "", 2);
}

#[test]
fn full_case_fallthrough_and_directional_shift() {
    let src = "module m(input [3:0] d,input [1:0] c,output reg [3:0] y);
            always @* begin (* full_case *) case(c)
            0:y=d; 1:y=$signed(d) >>> 1;2:y=d << 1;endcase end endmodule";
    assert!(run("sat m d -set d 8 -set c 1 -show y", &[("d", src)], "", 0).contains("v 1 y 1100"));
    assert!(run(
        "sat m d -enable_undef -set-def-inputs -set c 3 -show y",
        &[("d", src)],
        "",
        0
    )
    .contains("v 1 y xxxx"));
}

#[test]
fn typed_cells_and_no_implicit_ip_cut() {
    let d="module m(input c,d,output q);ODDR #(.DDR_CLK_EDGE(\"SAME_EDGE\"),.INIT(1'b0)) u(.C(c),.D1(d),.D2(~d),.CE(1'b1),.R(1'b0),.S(1'b0),.Q(q));endmodule";
    run("read m d", &[("d", d)], "", 0);
    let invalid = d.replace("SAME_EDGE", "NOT_A_MODE");
    run("read m d", &[("d", &invalid)], "", 2);
    run("sat m d -ip-boundary mig_axis", &[("d", d)], "", 2);
    run("read m d -ip-boundary mig_axis", &[("d", d)], "", 2);
}

#[test]
fn floating_wire_is_not_a_proof() {
    let file = [(
        "d",
        "module m(input a,output y); wire loose;assign y=loose^a;endmodule",
    )];
    assert!(run("read m d", &file, "", 0).contains("READ"));
    run("equiv m d -- d", &file, "", 2);
}

#[test]
fn array_queries_preserve_declared_direction() {
    let src = "module shape;
        wire [6:3] rows [1:4][9:7];
        assert property ($bits(rows)==48);
        assert property ($dimensions(rows)==3);
        assert property ($unpacked_dimensions(rows[1])==1);
        assert property ($left(rows)==1 && $right(rows)==4 && $increment(rows)==-1);
        assert property ($high(rows[1])==9 && $low(rows[1])==7);
        assert property ($size(rows,3)==4 && $left(rows[1][9])==6);
        endmodule";
    let cmd = "read_verilog -sv shape.sv; prep; async2sync; sat -prove-asserts -verify";
    for (value, code) in [(48, 0), (47, 1)] {
        let file = src.replace("==48", &format!("=={value}"));
        let out = run(
            "-s check.ys",
            &[("shape.sv", &file), ("check.ys", cmd)],
            "",
            code,
        );
        assert!(out.contains(if code == 0 {
            "PROVED"
        } else {
            "COUNTEREXAMPLE"
        }));
    }
    let invalid = src.replace("$size(rows,3)", "$size(rows,4)");
    run(
        "-s check.ys",
        &[("shape.sv", &invalid), ("check.ys", cmd)],
        "",
        2,
    );
}

#[test]
fn formal_state_conversion_and_inline_source_boundaries() {
    let cmds = "read_verilog <<RTL
        module hold(input c,input x,output reg q);
        always @(posedge c) q<=x;
        endmodule
        RTL
        prep -top hold
        formalff -clk2ff
        sat -seq 1 -set-init-undef -set-def-formal -set-all-undef q -verify
        formalff -ff2anyinit
        select -assert-count 1 hold/t:$anyinit
        sat -seq 1 -set-init-undef -set-def-formal -set-all-undef q -falsify";
    let report = run("-s check.ys", &[("check.ys", cmds)], "", 0);
    assert!(report.contains("s SATISFIABLE") && report.contains("s UNSATISFIABLE"));
    let wrong = cmds.replace("-count 1", "-count 2").replace(
        "sat -seq 1 -set-init-undef -set-def-formal -set-all-undef q -verify",
        "",
    );
    assert!(run("-s check.ys", &[("check.ys", &wrong)], "", 2).contains("anyinit count"));
    let truncated = cmds.replace("<<RTL", "<<MISSING");
    assert!(run("-s check.ys", &[("check.ys", &truncated)], "", 2).contains("terminator"));
}

#[test]
fn internal_flip_flop_and_reset_of_script_design() {
    let cmds = "read_verilog <<SRC
        module m(input x,output y); assign y=~x; endmodule
        SRC
        sat -set x 1 -prove y 0 -verify
        design -reset
        read_verilog -icells <<SRC
        module m(input c, input x, output [1:0] y);
        (* init = 2'bx1 *) wire [1:0] y;
        assign y[1]=y[0];
        $_DFF_N_ ff(.C(c),.D(x),.Q(y[0]));
        endmodule
        SRC
        sat -seq 2 -set x 0 -show y";
    let report = run("-s check.ys", &[("check.ys", cmds)], "", 0);
    assert!(
        report.contains("s PROVED") && report.contains("v 1 y 11") && report.contains("v 2 y 00")
    );
    let broken = cmds
        .split_once("design -reset")
        .unwrap()
        .1
        .replace(".Q(y[0])", ".Q(y)");
    assert!(run("-s check.ys", &[("check.ys", &broken)], "", 2).contains("scalar"));
}

#[test]
fn exposed_nets_are_part_of_the_miter() {
    let code = "module left(input c, input d, output y);
        reg hidden=0;
        always @(posedge c) hidden<=d;
        assign y=0;
        endmodule
        module right(input c, input d, output y);
        reg hidden=0;
        always @(posedge c) begin repeat (1) hidden<=!d; end
        assign y=0;
        endmodule";
    let script = "read_verilog x.v
        proc; opt
        expose -shared left right
        miter -equiv -make_assert -make_outputs left right combined
        cd combined; flatten; opt
        sat -prove-asserts -verify -seq 2 -show-outputs";
    let files = [("x.v", code), ("check.ys", script)];
    let diff = run("-s check.ys", &files, "", 1);
    assert!(diff.contains("COUNTEREXAMPLE") && diff.contains("v 2 gate_hidden"));
    let ports_only = script.replace("expose -shared left right", "");
    let files = [("x.v", code), ("check.ys", &ports_only)];
    assert!(run("-s check.ys", &files, "", 0).contains("BOUNDED 2"));
}

#[test]
fn sampled_assertions_and_module_selection() {
    let src = "module good(input c, input d, output reg q=1);
        always @(posedge c) begin assert(q); q<=1; end endmodule
        module bad(input c, input d, output reg q=0);
        always @(posedge c) begin assert(q); q<=1; end endmodule";
    let cmds = "read_verilog -sv d.v; hierarchy; proc; opt; async2sync
        sat -verify -seq 1 -prove-asserts bad
        sat -falsify -seq 2 -prove-asserts bad
        sat -verify -seq 1 -tempinduct -prove-asserts good
        sat -falsify -seq 1 -tempinduct -prove-asserts bad";
    let input = [("c.ys", cmds), ("d.v", src)];
    let text = run("-s c.ys", &input, "", 0);
    assert!(text.contains("BOUNDED 1") && text.contains("INDUCTIVE"));
    assert_eq!(text.matches("COUNTEREXAMPLE").count(), 2);
    let unselected = "read_verilog -sv d.v; sat -seq 1 -prove-asserts";
    run("-s c.ys", &[("c.ys", unselected), ("d.v", src)], "", 2);
}

#[test]
fn initial_transition_and_steady_state_are_both_checked() {
    let src = "module m(input clk,output reg q);
        initial q=0;
        always @(posedge clk) q<=$initstate;
        endmodule";
    let gold = src.replace("$initstate", "0");
    let gate = src.replace("$initstate", "!$initstate");
    let files = [("src", src), ("gold", &gold), ("gate", &gate)];
    let induction = "sat m src -tempinduct -maxsteps 3 -prove q 0";
    for (mode, status) in [("-verify", 1), ("-falsify", 0)] {
        let result = run(&format!("{induction} {mode}"), &files, "", status);
        assert!(result.contains("COUNTEREXAMPLE") && result.contains("v 2 q 1"));
    }
    let finite = run("equiv m gold -- gate -seq 3", &files, "", 0);
    assert!(finite.contains("v 3 q gold=0 gate=1"));
    for op in ["induct", "prove"] {
        let result = run(&format!("{op} m gold -- gate -verify"), &files, "", 1);
        assert!(result.contains("UNKNOWN"));
    }
    assert!(run("induct m src -- src -verify", &files, "", 0).contains("s INDUCTIVE"));
}

#[test]
fn inconclusive_induction_does_not_falsify() {
    let src = "module m(input c,output reg [1:0] q);
        initial q=0;
        always @(posedge c) q<=q+1;
        endmodule";
    let cmd = "sat m d -tempinduct -prove q[1] 0 -falsify";
    let files = [("d", src)];
    let limited = run(&format!("{cmd} -maxsteps 1"), &files, "", 1);
    assert!(limited.contains("UNKNOWN"));
    let complete = run(&format!("{cmd} -maxsteps 3"), &files, "", 0);
    assert!(complete.contains("v 3 q 10"));
}

#[test]
fn partition_names_cannot_hide_split_outputs() {
    let gold = "module m(input d,output a,b); assign a=d; assign b=d; endmodule";
    let job = "[options]
splitnets on
[gold]
read_verilog gold.v
prep -top m
[gate]
read_verilog gate.v
prep -top m
[partition *]
name b[0] a
[strategy check]
use sat
";
    for pin in ["a", "b"] {
        let gate = gold.replace(&format!("{pin}=d"), &format!("{pin}=~d"));
        let files = [("gold.v", gold), ("gate.v", &gate), ("job.eqy", job)];
        assert!(run("eqy job.eqy", &files, "", 2).contains("COUNTEREXAMPLE"));
    }
}

#[test]
fn projected_state_needs_both_base_and_step() {
    let cfg="[gold]\nread_verilog a.v\nprep -top top\n[gate]\nread_verilog b.v\nprep -top top\n[strategy one]\nuse sat\ndepth 4\n";
    let a="module top(input clk,d,output y);reg q=0; always @(posedge clk)q<=q^d;assign y=q;endmodule";
    let b="module top(input clk,d,output y);reg z=1; always @(posedge clk)z<=z^d;assign y=~z;endmodule";
    let ok = run(
        "eqy job.eqy",
        &[("job.eqy", cfg), ("a.v", a), ("b.v", b)],
        "",
        0,
    );
    assert!(ok.contains("INDUCTIVE"));
    for fault in [b.replace("z=1", "z=0"), b.replace("z^d", "z|d")] {
        run(
            "eqy job.eqy",
            &[("job.eqy", cfg), ("a.v", a), ("b.v", &fault)],
            "",
            2,
        );
    }
}

#[test]
fn blif_checks_truth_tables_and_independent_cones() {
    let rtl = [(
        "dut.v",
        "module m(input a,b,c, output y);assign y=(a ^ b) & c;endmodule",
    )];
    let good = run("blif m dut.v", &rtl, "", 0);
    assert!(good.contains(".names i_a_0 i_b_0 i_c_0"));
    let check = |net: &str, code| run("equiv-blif m dut.v", &rtl, net, code);
    let result = check(&good, 0);
    assert!(result.contains("wide=1") && result.contains("COMB_EQUIVALENT"));
    // The original node's name is not evidence for its truth table.
    let bad = good.replacen("101 1", "111 1", 1);
    assert!(check(&bad, 1).contains("DIFFERENT o_y_0"));
    let swapped = good.replace(".names i_a_0 i_b_0 i_c_0", ".names i_a_0 i_c_0 i_b_0");
    assert!(check(&swapped, 1).contains("DIFFERENT"));
    let alternative=".model m\n.inputs i_a_0 i_b_0 i_c_0\n.outputs o_y_0\n.names i_a_0 i_b_0 diff\n01 1\n10 1\n.names diff i_c_0 o_y_0\n11 1\n.end\n";
    assert!(check(alternative, 0).contains("COMB_EQUIVALENT"));
    check(&alternative.replace(".outputs o_y_0", ".outputs"), 2);
    check(&alternative.replace(".end", ".names o_y_0\n1\n.end"), 2);
    check(&alternative.replace("diff i_c_0", "missing i_c_0"), 2);
    check(&alternative.replace("11 1", "11 0"), 2);
    check(&alternative.replace(".end", ""), 2);
}

#[test]
fn blif_checks_hidden_updates_and_event_polarity() {
    let rtl = [(
        "d",
        "module m(input clk,d,output y);reg q;always @(posedge clk)q<=d;assign y=clk;endmodule",
    )];
    let good = run("blif m d", &rtl, "", 0);
    assert!(run("equiv-blif m d", &rtl, &good, 0).contains("STATE_EQUIVALENT"));
    let mutant = good.replace("i_d_0 d_q_0\n1 1", "i_d_0 d_q_0\n0 1");
    assert!(run("equiv-blif m d", &rtl, &mutant, 1).contains("DIFFERENT d_q_0"));
    let edge = good.replace("event:0:true", "event:0:false");
    run("equiv-blif m d", &rtl, &edge, 2);
    let wire = [(
        "d",
        "module m(input d,output y);wire u;assign y=d & u;endmodule",
    )];
    run("blif m d", &wire, "", 2);
    run("blif m d -expose-wire y", &wire, "", 2);
    let exposed = run("blif m d -expose-wire u", &wire, "", 0);
    assert!(exposed.contains("i_u_0"));
    assert!(run("equiv-blif m d -expose-wire u", &wire, &exposed, 0).contains("COMB_EQUIVALENT"));
}

#[test]
fn unknown_relations_keep_the_output_width() {
    let rtl = [(
        "d",
        "module m(input [31:0] a,b,output y);assign y=(a<=b);endmodule",
    )];
    let r = run("sat m d -set-all-undef a -set b 3 -show y", &rtl, "", 0);
    assert!(r.contains("v 1 y x"));
}

#[test]
fn internal_latch_reset_precedes_transparency() {
    let job = "read_verilog -icells <<V
    module t(input e, r, d, output q);
    \\$_DLATCH_NP1_ cell0 (.E(e), .R(r), .D(d), .Q(q));
    endmodule
    V
    async2sync
    sat -seq 3 -set d 0 -set r 0 -set-at 1 r 1 -set e 0 -set-at 2 e 1 -show q";
    let r = run("-s job.ys", &[("job.ys", job)], "", 0);
    assert!(r.contains("v 1 q 1") && r.contains("v 2 q 1") && r.contains("v 3 q 0"));
}

#[test]
fn exposed_dff_checks_next_value_and_edge() {
    let file = "module left(input c, d, output reg q); always @(posedge c) q<=d;endmodule
    module right(input c, d, output reg q); wire neg=!c;always @(negedge neg) q<=d;endmodule";
    let cmd = "read_verilog in.v; proc; expose -shared -evert-dff left right;
    miter -equiv left right pair; flatten pair; opt pair; sat -verify -prove trigger 0 pair";
    let query = |src: &str, code| run("-s run.ys", &[("run.ys", cmd), ("in.v", src)], "", code);
    assert!(query(file, 0).contains("PROVED"));
    assert!(query(&file.replacen("q<=d", "q<=~d", 1), 1).contains("COUNTEREXAMPLE"));
    query(&file.replace("negedge", "posedge"), 2);
}

#[test]
fn identical_branch_writes_replace_the_prior_word() {
    let rtl = "module m(input a, input [1:0] s,output reg [2:0] y,output reg [2:0] z);
        always @* begin
            y=5;
            if(a)y[1:0]=0;else y[1:0]=0;
            z=5;
            case(s)
                0:z=5;
                1:z[0]=0;
                2:z[1:0]=0;
                3:z[2:0]=0;
            endcase
        end endmodule";
    let files = [("d", rtl)];
    assert!(run("sat m d -prove y 4 -verify", &files, "", 0).contains("PROVED"));
    for (s, z) in [(0, 5), (1, 4), (2, 4), (3, 0)] {
        run(
            &format!("sat m d -set s {s} -prove z {z} -verify"),
            &files,
            "",
            0,
        );
    }
    let clocked = "module m(input c,a,output reg q=0);
      always @(posedge c) begin q<=0; if(a)q<=1;else q<=1; end endmodule";
    run(
        "sat m d -seq 2 -prove-skip 1 -prove q 1 -verify",
        &[("d", clocked)],
        "",
        0,
    );
}

#[test]
fn continuation_replays_proofs_and_rejects_a_stale_result() {
    let dir = std::env::temp_dir().join(format!("eqy-continuation-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let exec = |args: &str, status| {
        let r = Command::new(env!("CARGO_BIN_EXE_logicsat"))
            .current_dir(&dir)
            .env_clear()
            .env("PATH", "/missing")
            .arg("eqy")
            .args(args.split_whitespace())
            .output()
            .unwrap();
        assert_eq!(r.status.code(), Some(status), "{args}: {r:?}");
        String::from_utf8(r.stdout).unwrap()
    };
    let a = "module u(input a,b,output y);assign y=a&b;endmodule";
    fs::write(dir.join("a.v"), a).unwrap();
    fs::write(dir.join("b.v"), a.replace("a&b", "~(~a|~b)")).unwrap();
    exec("--init-config-file job.eqy u a.v b.v", 0);
    exec("--init-config-file job.eqy u a.v b.v", 1);
    exec("-d result job.eqy", 0);
    exec("-d result job.eqy", 1);
    let again = "-c -d result job.eqy";
    assert!(exec(again, 0).contains("rechecked DRUP"));
    assert!(!exec("-c -d result -P u.y/simple job.eqy", 0).contains("rechecked DRUP"));
    fs::write(dir.join("result/p0.drup"), "123456789 0\n").unwrap();
    assert!(!exec(again, 0).contains("rechecked DRUP"));
    fs::write(dir.join("b.v"), a.replace("a&b", "a|b")).unwrap();
    let failed = exec(again, 2);
    assert!(!failed.contains("rechecked DRUP") && failed.contains("COUNTEREXAMPLE"));
    assert_eq!(
        fs::read_to_string(dir.join("result/status")).unwrap(),
        "FAIL\n"
    );
    assert!(dir.join("result.bak000").is_dir());
    fs::create_dir(dir.join("unrelated")).unwrap();
    exec("-f -d unrelated job.eqy", 1);
    assert!(dir.join("unrelated").is_dir());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn eqy_does_not_resolve_unknown_case_to_default() {
    let data = "module m(input c, output reg y);reg [1:0] sel;always @(posedge c)sel<=0;
        always @* casez(sel) 2'b1?: y=1; default:y=0; endcase endmodule";
    let config="[gold]\nread_verilog d\nprep -top m\n[gate]\nread_verilog d\nprep -top m\n[strategy p]\nuse sby\nengine smtbmc bitwuzla\n";
    let r = run("eqy -t -", &[("d", data)], config, 0);
    assert!(r.contains("backend=native-cdcl") && r.contains("INDUCTIVE"));
}

#[test]
fn shared_mux_guards_preserve_inverted_differences() {
    let a = "module m(input e,s,x,y,output q);assign q=e & (s ? x : y);endmodule";
    let b = "module m(input e,s,x,y,output q);assign q=~(~e | (s ? ~x : ~y));endmodule";
    let files = [("a", a), ("b", b)];
    assert!(run("equiv m a -- b -verify", &files, "", 0).contains("EQUIVALENT"));
    let changed = b.replace("~y", "y");
    let files = [("a", a), ("b", &changed)];
    let fail = run("equiv m a -- b -verify", &files, "", 1);
    assert!(fail.contains("v 1 e 1") && fail.contains("v 1 s 0"));
    run("equiv m a -- b -set s 1 -verify", &files, "", 0);
}

#[test]
fn spliced_connections_are_verified_against_the_copy() {
    let rtl = "module m(input [3:0] a,output [3:0] y);
        wire [1:0] h=a[3:2]; assign y={a[1:0],h}; endmodule";
    let script = "read_verilog d; copy m source; cd m; splice; cd ..;
        rename m candidate; miter -equiv -make_assert source candidate check;
        flatten check; sat -prove-asserts -verify check";
    let output = run("-s job", &[("job", script), ("d", rtl)], "", 0);
    assert!(output.contains("spliced 2") && output.contains("s PROVED"));
    let conflict = script.replace("copy m source", "copy m m");
    run("-s job", &[("job", &conflict), ("d", rtl)], "", 2);
}

#[test]
fn state_relation_compares_every_memory_write() {
    let a = "module m(input c,en,d,input [2:0] idx,output y);
        reg mem[0:7]; always @(posedge c) if(en) mem[idx]<=d; assign y=mem[idx];endmodule";
    let opts = "induct m a -- b -set-init-zero -timeout 2 -verify";
    let check = |b: &str, rc| run(opts, &[("a", a), ("b", b)], "", rc);
    assert!(check(&a.replace("if(en)", "if(en==1'b1)"), 0).contains("INDUCTIVE"));
    for bad in [
        a.replace("if(en)", "if(!en)"),
        a.replace("idx]<=", "~idx]<="),
        a.replace("<=d", "<=~d"),
    ] {
        assert!(!check(&bad, 1).contains("INDUCTIVE"));
    }
}

#[test]
fn unknown_selector_checks_complete_binary_coverage() {
    let rtl = "module m(input c,output reg y);reg [1:0] s;
        always @(posedge c)s<=0;
        always @* case(s)
        0:y=1;1:y=1;2:y=1;3:y=1;
        endcase endmodule";
    let cfg="[gold]\nread_verilog d\nprep -top m\n[gate]\nread_verilog d\nprep -top m\n[strategy prove]\nuse sat\n";
    let call = |code: &str, status| run("eqy -t -", &[("d", code)], cfg, status);
    assert!(call(rtl, 0).contains("INDUCTIVE"));
    assert!(call(&rtl.replace("3:y=1;", ""), 1).contains("undriven"));
}

#[test]
fn combinational_nonblocking_only_converts_final_writes() {
    let a = "module m(input s,input [4:0] a,b,c,d,output reg [5:0] y);
        always @(a,b,c,d,s) begin if(s) y<=a+b;else y<=c+d;end endmodule";
    let b = "module m(input s,input [4:0] a,b,c,d,output [5:0] y);
        assign y=s?{1'b0,a}+b:{1'b0,c}+d; endmodule";
    run("equiv m a -- b -verify", &[("a", a), ("b", b)], "", 0);
    let wrong = b.replace("+d", "-d");
    run("equiv m a -- b -verify", &[("a", a), ("b", &wrong)], "", 1);
    let hazard = "module m(input a, output reg y);reg x;always @* begin x<=a; y=x;end endmodule";
    run("read m d", &[("d", hazard)], "", 2);
}

#[test]
fn unsigned_constant_division_matches_integer_arithmetic() {
    for divisor in [
        1u64, 2, 3, 5, 7, 8, 10, 15, 16, 31, 63, 127, 128, 129, 251, 255,
    ] {
        let source = format!(
            "module m(input [7:0] a,output [7:0] q,r);
            assign q=a/8'd{divisor};assign r=a%8'd{divisor};endmodule"
        );
        let report = run("sat m d -show-ports -all", &[("d", &source)], "", 0);
        let mut seen = std::collections::BTreeSet::new();
        let mut a = 0;
        for line in report.lines().filter(|v| v.starts_with("v 1 ")) {
            let w: Vec<_> = line.split_whitespace().collect();
            let val = u64::from_str_radix(w[3], 2).unwrap();
            match w[2] {
                "a" => {
                    a = val;
                    assert!(seen.insert(a));
                }
                "q" => assert_eq!(val, a / divisor),
                "r" => assert_eq!(val, a % divisor),
                _ => panic!("unexpected signal"),
            }
        }
        assert_eq!(seen.len(), 256);
    }
    let d="module m(input [63:0] a,output [63:0] q,r);assign q=a/64'h8000000000000001;assign r=a%64'h8000000000000001;endmodule";
    run(
        "sat m d -set a 0xffffffffffffffff -prove q 1 -prove r 0x7ffffffffffffffe -verify",
        &[("d", d)],
        "",
        0,
    );
    let z = "module m(input [7:0] a,output [7:0] q);assign q=a/8;endmodule";
    assert!(run("sat m d -set-all-undef a -show q", &[("d", z)], "", 0).contains("q xxxxxxxx"));
}

#[test]
fn mod_arithmetic_cannot_move_through_a_truncation() {
    let f = "module m(input [7:0] a,b,c,output [7:0] y); assign y=(a-b)+c;endmodule";
    let g = f.replace("(a-b)+c", "(a+c)-b");
    run("equiv m f -- g -verify", &[("f", f), ("g", &g)], "", 0);
    let l = "module m(input [7:0] a,b,c,output [8:0] y);wire [7:0] t=a-b;assign y=t+c;endmodule";
    let r = g.replace("[7:0] y", "[8:0] y");
    run(
        "equiv m f -- g -set a 0 -set b 1 -set c 0 -verify",
        &[("f", l), ("g", &r)],
        "",
        1,
    );
}

#[test]
fn fminit_respects_z_width_clock_and_tail() {
    let source =
        "module t(input c,input [2:0] a,output reg [2:0] y);always @(posedge c)y<=a;endmodule";
    let script = "read_verilog t.v; prep -top t; fminit -posedge c -seq a 3'bz10,5,2'b11
        sat -seq 4 -set-assumes -set-at 1 a 6 -set-at 3 a 7 -set-at 4 a 3 -show a -verify";
    let run_case = |cmd: &str, code| run("-s f.ys", &[("t.v", source), ("f.ys", cmd)], "", code);
    let r = run_case(script, 0);
    assert!(r.contains("v 1 a 110") && r.contains("v 2 a 101") && r.contains("v 4 a 011"));
    assert!(run_case(&script.replace("4 a 3", "4 a 2"), 1).contains("UNSATISFIABLE"));
    run_case(&script.replace("-posedge", "-negedge"), 2);
    run_case(
        &script
            .replace(" -set-assumes", "")
            .replace("4 a 3", "4 a 2"),
        0,
    );
}

#[test]
fn control_partition_requires_every_arm() {
    let gold =
        "module m(input s,input [15:0] a,b,c,d,output [16:0] y);assign y=s?a+b:c+d; endmodule";
    let gate = gold.replace("s?a+b:c+d", "(s?a:c)+(s?b:d)");
    let ok = run(
        "equiv m a -- b -verify",
        &[("a", gold), ("b", &gate)],
        "",
        0,
    );
    assert!(ok.contains("s EQUIVALENT"));
    let left = gold.replace('+', "-");
    let right = gate.replace('+', "-");
    let split = run(
        "equiv m a -- b -verify",
        &[("a", &left), ("b", &right)],
        "",
        0,
    );
    assert!(split.contains("cofactors=2"));
    let fault = gate.replace("s?b:d", "s?b:c");
    assert!(run(
        "equiv m a -- b -verify",
        &[("a", gold), ("b", &fault)],
        "",
        1
    )
    .contains("COUNTEREXAMPLE"));
}

#[test]
fn reset_enable_priority_and_bit_mapping() {
    let job = r"read_verilog -icells <<V
module t(...);
input c,r,e;
input [2:0] x;
output [2:0] q;
\$sdffe #(.WIDTH(3),.CLK_POLARITY(1),.SRST_POLARITY(1),.SRST_VALUE(5),.EN_POLARITY(1)) f
 (.CLK(c),.D(x),.Q(q),.EN(e),.SRST(r));
endmodule
V
";
    let sat = "sat -seq 2 -set-init-zero -set r 1 -set e 0 -show q";
    let query = |script: &str, rc| run("-s test.ys", &[("test.ys", script)], "", rc);
    assert!(query(&format!("{job}{sat}"), 0).contains("v 2 q 101"));
    let priority = job.replace("sdffe", "sdffce");
    assert!(query(&format!("{priority}{sat}"), 0).contains("v 2 q 000"));
    for src in [job, priority.as_str()] {
        assert!(query(&format!("{src}equiv_opt -assert simplemap"), 0).contains("PROVED"));
    }
    query(
        &format!("{}{sat}", job.replace(".WIDTH(3)", ".WIDTH(2)")),
        2,
    );
}

#[test]
fn parallel_mux_checks_one_hot_and_word_order() {
    let job = r"read_rtlil <<IL
module \t
 wire width 2 input 1 \a
 wire width 4 input 2 \b
 wire width 2 input 3 \s
 wire width 2 output 4 \y
 cell $pmux \u
  parameter \S_WIDTH 2
  parameter \WIDTH 2
  connect \A \a
  connect \B \b
  connect \S \s
  connect \Y \y
 end
end
IL
assertpmux
";
    let check = |src: &str, rc| run("-s q.ys", &[("q.ys", src)], "", rc);
    assert!(check(job, 0).contains("SETUP assertions=1"));
    for (s, val) in [(0, 3), (1, 1), (2, 2)] {
        check(
            &format!("{job}sat -set a 3 -set b 9 -set s {s} -prove y {val} -prove-asserts -verify"),
            0,
        );
    }
    assert!(check(&format!("{job}sat -prove-asserts -falsify -show s"), 0).contains("v 1 s 11"));
    let unused = job.replace("width 2 output 4", "width 2");
    assert!(check(&format!("{unused}sat -prove-asserts -verify"), 0).contains("PROVED"));
    let forced = unused.replace("assertpmux", "assertpmux -always");
    assert!(check(&format!("{forced}sat -prove-asserts -falsify -show s"), 0).contains("v 1 s 11"));
    let delayed = forced.replace("-always", "-always -noinit");
    check(&format!("{delayed}sat -seq 1 -prove-asserts -verify"), 0);
    check(&format!("{delayed}sat -seq 2 -prove-asserts -falsify"), 0);
    check(&job.replace("width 4", "width 3"), 2);
}

#[test]
fn sparse_formula_preserves_external_variable_numbers() {
    let sat = "p cnf 18000 2\n-15117 18000 0\n15117 0\n";
    let model = run("sat problem", &[("problem", sat)], "", 0);
    assert!(model.contains(" 15117 ") && model.contains(" 18000 "));
    let unsat = "p cnf 18000 4\n15117 18000 0\n15117 -18000 0\n-15117 18000 0\n-15117 -18000 0\n";
    let proof = run("sat problem", &[("problem", unsat)], "", 0);
    assert!(proof.contains("UNSATISFIABLE"));
    run("drup problem", &[("problem", unsat)], &proof, 0);
    run("drup problem", &[("problem", sat)], &proof, 2);
}

#[test]
fn share_requires_mutual_exclusion_and_preserves_both_outputs() {
    let rtl = "module m(input s,input [3:0] a,b,c,output [7:0] y,z);
        assign y=s?a*b:0, z=!s?c*b:0;endmodule";
    let script="read_verilog d;copy m ref;share m; select -assert-count 1 m/t:$mul;
        miter -equiv -make_outcmp ref m test; sat -prove trigger 0 -prove cmp_y 1 -prove cmp_z 1 -verify";
    let check =
        |code: &str, cmd: &str, rc| run("-s check.ys", &[("d", code), ("check.ys", cmd)], "", rc);
    assert!(check(rtl, script, 0).contains("PROVED"));
    let overlapping = rtl.replace("!s?", "s?");
    assert!(check(&overlapping, script, 2).contains("found 2"));
    assert!(check(&overlapping, &script.replace("count 1", "count 2"), 0).contains("PROVED"));
}

#[test]
fn control_cone_must_include_nonzero_and_zero_cases() {
    let r = "module m(input [15:0] d,x,output [15:0] y);assign y=x+d;endmodule";
    let good = r.replace("x+d", "(d==0)?x:x+d");
    let bad = r.replace("x+d", "(d==0)?(x^16'h100):x+d");
    run("equiv m a -- b -verify", &[("a", r), ("b", &good)], "", 0);
    let trace = run("equiv m a -- b -verify", &[("a", r), ("b", &bad)], "", 1);
    assert!(trace.contains("v 1 d 0000000000000000"));
}

#[test]
fn converted_clock_uses_prior_data_and_reset_history() {
    let script="read_verilog <<V
module m(input clk,d,r, output reg q);
always @(posedge clk or negedge r) if(!r) q<=0;else q<=d;
endmodule
V
prep -top m
clk2fflogic
sat -seq 5 -set-init-zero -set d 0 -set-at 1 d 1 -set-at 4 d 1 -set r 1 -set-at 4 r 0 -set clk 1 -set-at 1 clk 0 -set-at 4 clk 0 -show q";
    let trace = run("-s q.ys", &[("q.ys", script)], "", 0);
    for (i, expected) in [0, 1, 1, 0, 0].iter().enumerate() {
        assert!(
            trace.contains(&format!("v {} q {expected}", i + 1)),
            "{trace}"
        );
    }
    let wrong = script.replace("negedge r", "posedge r");
    run("-s q.ys", &[("q.ys", &wrong)], "", 2);
}

#[test]
fn mapped_clocks_keep_both_edge_polarities() {
    let script = "read_verilog <<V
module m(input c,d, output reg p,n);
always @(posedge c) p<=d;
always @(negedge c) n<=d;
endmodule
V
select -assert-count 2 t:$dff
design -save original
simplemap
select -assert-count 1 t:$_DFF_N_
select -assert-count 1 t:$_DFF_P_
design -stash mapped
design -import original -as gold
design -import mapped -as gate
clk2fflogic
miter -equiv -make_assert gold gate m
sat -seq 4 -set-init-undef -prove-asserts -verify";
    let proof = run("-s q.ys", &[("q.ys", script)], "", 0);
    assert!(proof.contains("BOUNDED 4"));
    let mismatch = script.replace("1 t:$_DFF_N_", "2 t:$_DFF_N_");
    run("-s q.ys", &[("q.ys", &mismatch)], "", 2);
}

#[test]
fn modular_scaling_keeps_nested_word_weights() {
    let source = "module m(input [7:0] a,b,output [7:0] y);assign y=a+b;endmodule";
    let right = source.replace("a+b", "(a*8'd5+b*8'd5)*8'd205");
    let bad = right.replace("205", "204");
    let cfg="[gold]\nread_verilog a.v\nprep -top m\n[gate]\nread_verilog b.v\nprep -top m\n[strategy s]\nuse sat\n";
    run("eqy -t -", &[("a.v", source), ("b.v", &right)], cfg, 0);
    run("eqy -t -", &[("a.v", source), ("b.v", &bad)], cfg, 2);
}

#[test]
fn rup_propagates_permanent_units_and_rejects_forged_steps() {
    let f = "p cnf 4 7\n4 0\n-4 1 2 3 0\n-4 1 2 -3 0\n1 -2 0\n-1 2 0\n-1 -2 0\n3 -3 0\n";
    let cases = [("f", f)];
    let proof = "1 2 0\n1 1 0\n0\n";
    assert!(run("drup f", &cases, proof, 0).contains("VERIFIED RUP"));
    for bad in [
        "0\n",
        "1 2 0\n",
        "1 2 0\n1 0\n0\n1 0\n",
        "1 2 0\n1 0\n5 0\n0\n",
        "1 2 0\n1 0\n0 0\n",
        "1 2\n0\n",
    ] {
        run("drup f", &cases, bad, 2);
    }
    let contradictory = [("f", "p cnf 1 2\n1 0\n-1 0\n")];
    run("drup f", &contradictory, "0\n", 0);
    run("drup f", &contradictory, "d 1 0\n0\n", 2);
    // The eight sign combinations require moving the watches repeatedly.
    let mut cube = String::from("p cnf 3 8\n");
    for i in 0..8 {
        for bit in 0..3 {
            let lit = if i & (1 << bit) == 0 {
                bit + 1
            } else {
                -(bit + 1)
            };
            cube.push_str(&format!("{lit} "));
        }
        cube.push_str("0\n");
    }
    let inputs = [("c", cube.as_str())];
    run("drup c", &inputs, "1 0\n0\n", 2);
    run("drup c", &inputs, "1 2 0\n1 -2 0\n1 0\n-1 2 0\n0\n", 0);
}

#[test]
fn fst_round_trip_checks_the_signal_and_the_time_window() {
    let dir = std::env::temp_dir().join(format!("logicsat-fst-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let exec = |body: &str, rc| {
        fs::write(dir.join("job.ys"), body).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_logicsat"))
            .current_dir(&dir)
            .env_clear()
            .env("PATH", "/missing")
            .args(["-s", "job.ys"])
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(rc), "{result:?}");
        format!(
            "{}{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        )
    };
    let src="module test(input clk,rst,output reg [3:0] q); always @(posedge clk) if(rst) q<=0; else q<=q+1; endmodule";
    fs::write(dir.join("d.v"), src).unwrap();
    let init = "read_verilog d.v\nprep -top test\n";
    exec(
        &format!("{init}sim -clock clk -reset rst -n 6 -fst a.fst\n"),
        0,
    );
    let read =
        format!("{init}sim -clock clk -scope test -r a.fst -start 20ns -stop 40ns -sim-cmp\n");
    assert!(exec(&read, 0).contains("comparisons=5"));
    fs::write(dir.join("d.v"), src.replace("q+1", "q+2")).unwrap();
    assert!(exec(&read, 2).contains("Signal difference"));
    assert!(exec(&read.replace("scope test", "scope absent"), 2).contains("scope"));
    for name in ["a.fst", "job.ys", "d.v"] {
        fs::remove_file(dir.join(name)).unwrap();
    }
    fs::remove_dir(dir).unwrap();
}

#[test]
fn eqy_late_port_declarations_and_unmatched_private_registers() {
    let job="[gold]\nread_verilog a.v\nprep -top t\n[gate]\nread_verilog -icells b.v\nprep -top t\n[strategy induction]\nuse sat\ndepth 2\n";
    let left="module t(input clk,a,b,output reg q); reg discarded; always @(posedge clk) begin discarded<=a; q<=a^b; end endmodule";
    let right="module t(clk,a,b,q); wire s; input a; wire a; output q; reg q; input clk,b; assign s=(a|b)&~(a&b); always @(posedge clk) q<=s; endmodule";
    let inputs = [("a.v", left), ("b.v", right), ("j.eqy", job)];
    assert!(run("eqy -j 2 j.eqy", &inputs, "", 0).contains("INDUCTIVE"));
    let bad = right.replace("q<=s", "q<=a");
    let mismatch = [("a.v", left), ("b.v", bad.as_str()), ("j.eqy", job)];
    assert!(run("eqy j.eqy", &mismatch, "", 2).contains("COUNTEREXAMPLE"));
}

#[test]
fn eqy_written_state_matches_the_synchronous_primitive_netlist() {
    let job = "[gold]
read_verilog source.v wrapper.v
prep -top harness
[gate]
read_verilog -nowb -noblackbox +/xilinx/cells_sim.v
read_verilog impl.v wrapper.v
prep -top harness
[script]
sim -w -clock clk -reset rst -n 4
hierarchy -top dut
setundef -zero -undriven -init
[strategy native]
use sby
engine abc pdr -r
";
    let wrapper = "module harness(input clk,rst,output q); wire a,b;
        assign a=0;assign b=1;
        dut u(.clk(clk),.rst(rst),.a(a),.b(b),.q(q)); endmodule";
    let source = "module dut(input clk,rst,a,b,output reg q);
        always @(posedge clk) if(rst) q<=0;else q<=a^b; endmodule";
    let gate = "module dut(input clk,rst,a,b,output q);
        wire w,t,c;
        BUFG u(.I(clk),.O(c));
        VCC v(.P(t));
        LUT2 #(.INIT(4'h6)) logic_gate(.I0(a),.I1(b),.O(w));
        FDRE q_reg(.D(w),.C(c),.CE(t),.R(rst),.Q(q));
        endmodule";
    let compare = |rtl: &str, code| {
        run(
            "eqy proof.eqy",
            &[
                ("proof.eqy", job),
                ("wrapper.v", wrapper),
                ("source.v", source),
                ("impl.v", rtl),
            ],
            "",
            code,
        )
    };
    assert!(compare(gate, 0).contains("s INDUCTIVE"));
    assert!(compare(&gate.replace("4'h6", "4'h7"), 2).contains("COUNTEREXAMPLE"));
}

#[test]
fn eqy_private_async_register_is_a_partition_witness_only() {
    let job="[gold]\nread_verilog gold.v\nprep -top t\nasync2sync\n[gate]\nread_verilog gate.v\nprep -top t\nasync2sync\n[strategy sat]\nuse sat\ndepth 2";
    let gold = "module t(input clk,en,other,rstn,d,output reg q);
        reg aux; always @(posedge clk) if(en) q<=d;
        always @(posedge other or negedge rstn) if(!rstn) aux<=0;else aux<=d;
        endmodule";
    let gate=gold.replace("reg aux;","reg aux; reg extra; always @(posedge other or negedge rstn) if(!rstn) extra<=0;else extra<=~d;").replace("q<=d","q<=extra?~d:d");
    let r = run(
        "eqy t.eqy",
        &[("t.eqy", job), ("gold.v", gold), ("gate.v", &gate)],
        "",
        2,
    );
    assert!(r.contains("PARTITION_COUNTEREXAMPLE t.q") && r.contains("reachable=unchecked"));
    assert!(r.contains("v cut rstn 1") && r.contains("v gate extra 1"));
}

#[test]
fn watched_search_matches_enumeration_and_replays_learned_clauses() {
    let mut seed = 0x71ba42c9u32;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed
    };
    let mut counts = [0usize; 2];
    for case in 0..96 {
        let n = 3 + case % 6;
        let mut rows = Vec::new();
        for _ in 0..(n * (2 + case % 7)) {
            let len = 2 + draw() % 4;
            let row: Vec<i32> = (0..len)
                .map(|_| {
                    let var = 1 + (draw() % (n as u32)) as i32;
                    if draw() & 1 == 0 {
                        var
                    } else {
                        -var
                    }
                })
                .collect();
            rows.push(row);
        }
        if case % 4 == 0 {
            rows.push(vec![1, 1]);
        }
        let satisfies = |bits: usize| {
            rows.iter().all(|row| {
                row.iter()
                    .any(|&l| (bits & (1 << (l.unsigned_abs() - 1)) != 0) == (l > 0))
            })
        };
        let valid = (0..1usize << n).any(satisfies);
        counts[usize::from(valid)] += 1;
        let mut cnf = format!("p cnf {n} {}\n", rows.len());
        for row in &rows {
            for l in row {
                cnf.push_str(&format!("{l} "));
            }
            cnf.push_str("0\n");
        }
        let inputs = [("m", cnf.as_str())];
        let reply = run("sat m", &inputs, "", 0);
        if valid {
            let model = reply
                .lines()
                .find_map(|line| line.strip_prefix("v "))
                .unwrap();
            let values: Vec<i32> = model
                .split_whitespace()
                .map(|s| s.parse().unwrap())
                .collect();
            assert_eq!(values.len(), n + 1);
            assert_eq!(values[n], 0);
            let mut bits = 0usize;
            for (i, &l) in values[..n].iter().enumerate() {
                assert_eq!(l.unsigned_abs() as usize, i + 1);
                bits |= usize::from(l > 0) << i;
            }
            assert!(satisfies(bits));
        } else {
            assert!(reply.starts_with("c UNSATISFIABLE"));
            assert!(run("drup m", &inputs, &reply, 0).contains("VERIFIED RUP"));
        }
    }
    assert!(counts.iter().all(|n| *n > 0));
}

#[test]
fn shared_write_proof_preserves_every_destination_enable() {
    let job="[gold]\nread_verilog a.v\nprep -top bank\n[gate]\nread_verilog -icells b.v\nprep -top bank\n[strategy step]\nuse sat\ndepth 2\n";
    let ports = "module bank(input clk,en,input [1:0] sel,input [3:0] a,b,output [3:0] out);
       reg [3:0] q[0:3]; assign out=q[sel];";
    let gold =
        format!("{ports} wire [3:0] d=a^b; always @(posedge clk) if(en) q[sel]<=d; endmodule");
    let gate = format!(
        "{ports} wire [3:0] d=(a|b)&~(a&b);
      always @(posedge clk) begin
        if(en && sel==0) q[0]<=d;
        if(en && sel==1) q[1]<=d;
        if(en && sel==2) q[2]<=d;
        if(en && sel==3) q[3]<=d;
      end endmodule"
    );
    let compare = |g: &str, code| {
        run(
            "eqy -j 4 bank.eqy",
            &[("bank.eqy", job), ("a.v", &gold), ("b.v", g)],
            "",
            code,
        )
    };
    let positive = compare(&gate, 0);
    assert!(
        positive.contains("shared write targets=16") && positive.contains("s INDUCTIVE"),
        "{positive}"
    );
    for bad in [
        gate.replace("sel==2", "sel==1"),
        gate.replace("q[2]<=d", "q[2]<=~d"),
    ] {
        let fail = compare(&bad, 2);
        assert!(fail.contains("COUNTEREXAMPLE"), "{fail}");
    }
}

#[test]
fn signed_division_negative_literals_and_zero_follow_sat() {
    let sv = "module m(input signed [3:0] a,b,output signed [3:0] q,r,output signed [6:0] wide);
        assign q=a/b; assign r=a%b; assign wide=a; endmodule";
    let files = [("d.sv", sv)];
    let answer = run("sat m d.sv -all -show-ports", &files, "", 0);
    let mut values = std::collections::BTreeSet::new();
    for part in answer.split("s SATISFIABLE").skip(1) {
        let val = |name: &str| {
            let pre = format!("v 1 {name} ");
            i32::from_str_radix(
                part.lines()
                    .find_map(|line| line.strip_prefix(&pre))
                    .unwrap(),
                2,
            )
            .unwrap()
        };
        let signed = |n: i32| if n >= 8 { n - 16 } else { n };
        let (a, b) = (signed(val("a")), signed(val("b")));
        let (q, r) = if b == 0 {
            (if a < 0 { 1 } else { -1 }, a)
        } else {
            (a / b, a % b)
        };
        assert_eq!((val("q"), val("r"), val("wide")), (q & 15, r & 15, a & 127));
        values.insert((a, b));
    }
    assert_eq!(values.len(), 256);
    run(
        "sat m d.sv -set a -7 -set b 3 -prove r ~0 -prove q -2 -verify",
        &files,
        "",
        0,
    );
}

#[test]
fn yosys_signal_lists_and_partial_initialization() {
    let design = "module t(input clk,input [1:0] a,b,output reg [3:0] q,output [3:0] c);
      assign c={a,b}; initial q=9; always @(posedge clk) q<=c; endmodule";
    let script = "read_verilog t.v; prep -top t; select -set port_name t/c;
      sat -seq 1 -set-init q[2:1] 3 -prove q 15 -verify;
      sat -seq 1 -set a,b 4'b1001 -prove @port_name 9 -verify;
      sat -seq 2 -set a,b 4'b1111 -set-at 2 a 0 -prove-skip 1 -prove c 3 -verify";
    let answer = run("-s t.ys", &[("t.v", design), ("t.ys", script)], "", 0);
    assert_eq!(answer.matches("s BOUNDED").count(), 3);
    run(
        "sat t t.v -seq 1 -set-init q[5] 1",
        &[("t.v", design)],
        "",
        2,
    );
}

#[test]
fn internal_alu_sop_and_sequential_cells_use_real_inputs() {
    let same = "module m(input [2:0] a,b, output [2:0] y,x,co,output z);
      \\$alu #(.A_SIGNED(0),.B_SIGNED(0),.A_WIDTH(3),.B_WIDTH(3),.Y_WIDTH(3))
          c(.A(a),.B(b),.CI(1'b1),.BI(1'b0),.X(x),.Y(y),.CO(co));
      \\$sop #(.WIDTH(3),.DEPTH(1),.TABLE(6'b000110)) s(.A(a),.Y(z)); endmodule";
    let script = "read_verilog -icells d.v; hierarchy -top m; proc;
      sat -set a 5 -set b 3 -prove x 6 -prove y 1 -prove co 7 -prove z 1 -verify";
    assert!(run("-s job.ys", &[("job.ys", script), ("d.v", same)], "", 0).contains("PROVED"));
    let seq = "module m(input a,output q); \\$anyinit #(.WIDTH(1)) ff(.D(a),.Q(q));endmodule";
    let cmd = "read_verilog -formal -icells d.v; hierarchy -top m; proc;
      sat -seq 2 -set-init-def -set-def-inputs -set-at 1 a 1 -set-at 2 q 0";
    assert!(run("-s x.ys", &[("d.v", seq), ("x.ys", cmd)], "", 0).contains("UNSATISFIABLE"));
}

#[test]
fn native_eqy_partition_commands_do_not_execute_shell_text() {
    let job="[gold]\nread_verilog s.v\nprep -top u\n[gate]\nread_verilog s.v\nprep -top u\n[strategy proof]\nuse sby\noption mode prove\noption depth 3\n";
    let files = [
        ("c.eqy", job),
        (
            "s.v",
            "module u(input clk,a,output reg q);always @(posedge clk) q<=a;endmodule",
        ),
    ];
    let r = run("eqy -g -p stat u.q c.eqy", &files, "", 0);
    assert!(r.contains("partition u.q") && r.contains("SETUP") && !r.contains("s INDUCTIVE"));
    run("eqy -p invalid u.q c.eqy", &files, "", 1);
    run("eqy c.eqy", &files, "", 0);
    assert!(run("eqy --version", &[], "", 0).contains("LogicSAT"));
}

#[test]
fn rtlil_uses_name_table_and_constant_data_pin() {
    let design = r#"autoidx 4
metadata
  twines
    root 1001 "t"
    root 1002 "sta"
    suffix 1003 1002 "te"
    root 1004 "$ff_one"
  end
end
module $pub@1001
  attribute \init 1'1
  wire output 2 $pub@1003
  wire input 1 \clk
  cell $dff $priv@1004
    parameter \WIDTH 1
    parameter \CLK_POLARITY 1'1
    connect \Q $pub@1003
    connect \D 1'0
    connect \CLK \clk
  end
end"#;
    let script = "read_rtlil t.il; hierarchy -top t; sat -seq 1 -prove state 1 -verify;
       sat -seq 2 -prove-skip 1 -prove state 0 -verify";
    let answer = run("-s t.ys", &[("t.ys", script), ("t.il", design)], "", 0);
    assert_eq!(answer.matches("s BOUNDED").count(), 2);
    let broken = design.replace("connect \\Q $pub@1003", "connect \\Q $pub@9999");
    run("-s t.ys", &[("t.ys", script), ("t.il", &broken)], "", 2);
}

#[test]
fn asynchronous_reset_has_immediate_visible_value_and_stored_response() {
    let d = "module t(input clk,rst_n,d,output reg q);
        always @(posedge clk or negedge rst_n) if(!rst_n) q<=0; else q<=d; endmodule";
    let cmd = "read_verilog t.v; prep -top t; async2sync;
        sat -seq 2 -set d 1 -set-at 1 rst_n 0 -set-at 2 rst_n 1 -prove q 0 -verify;
        sat -seq 2 -set d 1 -set-at 1 rst_n 1 -set-at 2 rst_n 0 -prove-skip 1 -prove q 0 -verify";
    assert_eq!(
        run("-s t.ys", &[("t.v", d), ("t.ys", cmd)], "", 0)
            .matches("s BOUNDED")
            .count(),
        2
    );
}

#[test]
fn functional_library_uses_the_supplied_table_and_logic() {
    let job="[gold]\nread_verilog g.v\nprep -top m\nasync2sync\n[gate]\nexec -- python3 formal_pdk_proc.py primitives.v cells.v -o logic.v\nread -sv logic.v h.v\nprep -top m\nasync2sync\n[strategy test]\nuse sat\ndepth 2\n";
    let primitive = "primitive example__udp_dff$PR(Q,D,CLK,RESET);
        output Q; input D; input CLK; input RESET; reg Q; table
        * b 0:?:-;? (?0) 0:?:-;? b (?0):?:-;? ? 1:?:0;
        0 r ?:?:0;1 r 0:?:1;0 (x1) ?:0:0;1 (x1) 0:1:1;
        0 x ?:0:0;1 x 0:1:1;? b (?x):0:0;
        endtable endprimitive";
    let refsrc="module m(input clk,rst,a,output reg y); always @(posedge clk or posedge rst) if(rst)y<=0;else y<=a;endmodule";
    let gate = "module m(input clk,rst,a,output y);ff u(.d(a),.c(clk),.r(rst),.q(y));endmodule";
    let cells="module ff(input d,c,r,output q);wire tmp;example__udp_dff$PR u0(tmp,d,c,r);buf u1(q,tmp);endmodule";
    let exec = |cell: &str, udp: &str, exit| {
        run(
            "eqy test.eqy",
            &[
                ("test.eqy", job),
                ("primitives.v", udp),
                ("cells.v", cell),
                ("g.v", refsrc),
                ("h.v", gate),
            ],
            "",
            exit,
        )
    };
    assert!(exec(cells, primitive, 0).contains("EVENT_INDUCTIVE"));
    assert!(exec(&cells.replace("buf u1", "not u1"), primitive, 2).contains("COUNTEREXAMPLE"));
    assert!(exec(cells, &primitive.replace("1 r 0:?:1", "1 r 0:?:0"), 1)
        .contains("unsupported state table"));
}

#[test]
fn sat_clock_data_is_not_an_implicit_constraint() {
    let a = "module m(input clk,d,output reg q,output y);
        always @(posedge clk) q<=d; assign y=clk; endmodule";
    let b = a.replace("y=clk", "y=1");
    let job="[gold]\nread_verilog a.v\nprep -top m\n[gate]\nread_verilog b.v\nprep -top m\n[strategy s]\nuse sat\ndepth 2\n";
    let diff = run(
        "eqy m.eqy",
        &[("a.v", a), ("b.v", &b), ("m.eqy", job)],
        "",
        2,
    );
    assert!(
        diff.contains("s COUNTEREXAMPLE")
            && diff.contains("clk 0")
            && diff.contains("gold=0 gate=1"),
        "{diff}"
    );
    let output = run(
        "sat m a.v -seq 2 -set-init-zero -set d 1 -set clk 0 -show q -show y",
        &[("a.v", a)],
        "",
        0,
    );
    assert!(output.contains("v 2 y 0") && output.contains("v 2 q 1"));
}

#[test]
fn unsized_unknown_literal_fills_wide_state() {
    let source = "module m(input c,output reg [35:0] q,output [35:0] y);
        always @(posedge c) q<='bx;assign y=32'bx; endmodule";
    let r = run(
        "sat m d -enable_undef -seq 2 -set-init-zero -show q -show y",
        &[("d", source)],
        "",
        0,
    );
    assert!(r.contains(&format!("v 2 q {}", "x".repeat(36))), "{r}");
    assert!(r.contains(&format!("v 2 y 0000{}", "x".repeat(32))), "{r}");
}

#[test]
fn clock_conversion_samples_feedback_enable_and_simultaneous_edges() {
    let design = "module m(input c,n,en,input [3:0] d,output reg [3:0] a,b);
        wire edge_enable=c&en;
        initial a=5;
        always @(posedge edge_enable) a<=a^d;
        always @(negedge n) b<=a+1; endmodule";
    let cmd="read_verilog m.v; prep -top m; clk2fflogic; sat -seq 3 -set-init-zero -set d 9 -set-at 2 d 10 -set c 1 -set en 1 -set-at 1 en 0 -set n 0 -set-at 1 n 1 -show a -show b";
    let r = run("-s q.ys", &[("q.ys", cmd), ("m.v", design)], "", 0);
    assert!(
        r.contains("v 2 a 1100") && r.contains("v 2 b 0110") && r.contains("v 3 a 1100"),
        "{r}"
    );
}

#[test]
fn sampled_assertion_uses_prior_enable_and_prior_predicate() {
    let design =
        "module m(input c,en,d,output q);assign q=d;always @(negedge c) if(en) assert(d);endmodule";
    let cmd="read_verilog -formal d.v; prep -top m; clk2fflogic;
      sat -seq 2 -set-at 1 c 1 -set-at 2 c 0 -set-at 1 en 1 -set-at 2 en 0 -set-at 1 d 0 -set-at 2 d 1 -prove-asserts -verify";
    let r = run("-s t.ys", &[("t.ys", cmd), ("d.v", design)], "", 1);
    assert!(r.contains("COUNTEREXAMPLE"));
    let disabled = cmd.replace("1 en 1", "1 en 0");
    assert!(run("-s t.ys", &[("t.ys", &disabled), ("d.v", design)], "", 0).contains("BOUNDED"));
}

#[test]
fn rtlil_switch_inherits_hold_and_honors_reset() {
    let il = r#"module \t
wire input 1 \clk
wire input 2 \clear
wire input 3 \enable
wire width 3 input 4 \data
wire width 3 output 5 \q
wire width 3 \next
process \p
  assign \next \q
  switch \clear
    case 1'1
      assign \next 3'001
    case
      switch \enable
        case 1'1
          assign \next \data
        case
      end
  end
  sync posedge \clk
    update \q \next
  sync posedge \clear
    update \q \next
end
end"#;
    let script="read_rtlil t.il; hierarchy -top t; proc; clk2fflogic;
      sat -seq 4 -set-init-zero -set clear 0 -set-at 1 clear 1 -set clk 0 -set-at 4 clk 1 -set data 6 -set enable 1 -show q";
    let r = run("-s t.ys", &[("t.il", il), ("t.ys", script)], "", 0);
    assert!(
        r.contains("v 1 q 001") && r.contains("v 2 q 001") && r.contains("v 4 q 110"),
        "{r}"
    );
    let wrong = il.replace("sync posedge \\clear", "sync posedge \\data");
    run("-s t.ys", &[("t.il", &wrong), ("t.ys", script)], "", 2);
}

#[test]
fn rtlil_synchronous_write_preserves_disabled_lanes() {
    let il = r#"module \m
wire input 1 \clk
wire input 2 \addr
wire width 4 input 3 \mask
wire width 4 input 4 \d
wire width 4 output 5 \q
cell $mem_v2 \mem
    parameter \MEMID "\\store"
    parameter \WIDTH 4
    parameter \ABITS 1
    parameter \SIZE 2
    parameter \OFFSET 0
    parameter \INIT 8'00001010
    parameter \RD_PORTS 1
    parameter \WR_PORTS 1
    parameter \WR_CLK_ENABLE 1'1
    parameter \WR_CLK_POLARITY 1'1
    parameter \RD_CLK_ENABLE 1'0
    connect \RD_DATA \q
    connect \RD_ADDR \addr
    connect \RD_EN 1'1
    connect \WR_EN \mask
    connect \WR_DATA \d
    connect \WR_ADDR \addr
    connect \WR_CLK \clk
end
end"#;
    let cmd="read_rtlil m.il; prep -top m; memory_map; sat -seq 2 -set-init-zero -set addr 0 -set mask 5 -set d 7 -show q";
    let r = run("-s t.ys", &[("t.ys", cmd), ("m.il", il)], "", 0);
    assert!(r.contains("v 1 q 1010") && r.contains("v 2 q 1111"), "{r}");
    run(
        "-s t.ys",
        &[
            ("t.ys", cmd),
            (
                "m.il",
                &il.replace("WR_CLK_ENABLE 1'1", "WR_CLK_ENABLE 1'0"),
            ),
        ],
        "",
        2,
    );
}

#[test]
fn rtlil_case_with_signal_and_scattered_writes() {
    let il = r#"module \m
wire input 1 \a
wire input 2 \b
wire width 4 input 3 \d
wire width 6 output 4 \y
wire width 6 \tmp
process \combine
  assign \tmp 6'001110
  switch \a
    case \b
      assign { \tmp [5:4] \tmp [1:0] } \d
    case
  end
  sync always
    update \y \tmp
end
end"#;
    let cmd =
        "read_rtlil m.il; prep -top m; sat -seq 2 -set a 1 -set b 0 -set-at 2 b 1 -set d 9 -show y";
    let r = run("-s t.ys", &[("t.ys", cmd), ("m.il", il)], "", 0);
    assert!(
        r.contains("v 1 y 001110") && r.contains("v 2 y 101101"),
        "{r}"
    );
    run(
        "-s t.ys",
        &[("t.ys", cmd), ("m.il", &il.replace("[5:4]", "[6:5]"))],
        "",
        2,
    );
}

#[test]
fn rtlil_parallel_case_conflict_is_not_priority() {
    let design = r#"module \mux
wire input 1 \a
wire input 2 \b
wire width 2 output 3 \y
wire width 2 \tmp
process \combine
  attribute \parallel_case 1
  switch 1'1
    case \a
      assign \tmp 2'10
    case \b
      assign \tmp 2'01
    case
      assign \tmp 2'00
  end
  sync always
    update \y \tmp
end
end"#;
    let cmd="read_rtlil m.il; prep -top mux; sat -enable_undef -seq 2 -set a 1 -set b 0 -set-at 2 b 1 -show y";
    let result = run("-s t.ys", &[("t.ys", cmd), ("m.il", design)], "", 0);
    assert!(
        result.contains("v 1 y 10") && result.contains("v 2 y xx"),
        "{result}"
    );
    let priority = design.replace("\\parallel_case 1", "\\parallel_case 0");
    let result = run("-s t.ys", &[("t.ys", cmd), ("m.il", &priority)], "", 0);
    assert!(result.contains("v 2 y 10"), "{result}");
}

#[test]
fn rtlil_registered_read_reset_priorities() {
    let design = r#"module \m
wire input 1 \clk
wire input 2 \reset
wire input 3 \en
wire input 4 \addr
wire width 4 output 5 \q
cell $mem_v2 \mem
    parameter \MEMID "\\store"
    parameter \WIDTH 4
    parameter \ABITS 1
    parameter \SIZE 2
    parameter \OFFSET 0
    parameter \INIT 8'01010111
    parameter \RD_PORTS 1
    parameter \WR_PORTS 0
    parameter \RD_CLK_ENABLE 1'1
    parameter \RD_CLK_POLARITY 1'1
    parameter \RD_CE_OVER_SRST 1'0
    parameter \RD_INIT_VALUE 4'1001
    parameter \RD_SRST_VALUE 4'1010
    connect \RD_DATA \q
    connect \RD_ADDR \addr
    connect \RD_EN \en
    connect \RD_CLK \clk
    connect \RD_SRST \reset
end
end"#;
    let cmd="read_rtlil m.il; prep -top m; memory_map; clk2fflogic; sat -seq 4 -set clk 0 -set-at 2 clk 1 -set-at 4 clk 1 -set reset 0 -set-at 1 reset 1 -set en 1 -set-at 1 en 0 -set addr 0 -show q";
    for (il, first, second) in [
        (design.to_string(), "1001", "1010"),
        (
            design.replace("CE_OVER_SRST 1'0", "CE_OVER_SRST 1'1"),
            "1001",
            "1001",
        ),
        (design.replace("RD_SRST", "RD_ARST"), "1010", "1010"),
    ] {
        let actual = run("-s t.ys", &[("t.ys", cmd), ("m.il", &il)], "", 0);
        assert!(
            actual.contains(&format!("v 1 q {first}"))
                && actual.contains(&format!("v 2 q {second}"))
                && actual.contains("v 4 q 0111"),
            "{actual}"
        );
    }
}

#[test]
fn rtlil_latch_feedback_tracks_then_holds_and_resets() {
    let rtl = "module top(input e,r,input [3:0] d,output reg [3:0] q);
      initial q=6;always_latch if(r) q<=5; else if(e) q<=d; endmodule";
    let il = r#"module \top
wire input 1 \e
wire input 2 \r
wire width 4 input 3 \d
wire width 4 output 4 \q
wire width 4 \next
process \hold
  assign \next \q
  switch \r
    case 1'1
      assign \next 4'0101
    case
      switch \e
        case 1'1
          assign \next \d
        case
      end
  end
  sync always
    update \q \next
  sync init
    update \q 4'0110
end
end"#;
    for flow in ["async2sync", "clk2fflogic"] {
        for header in ["read_rtlil a.il", "read_verilog -sv a.sv"] {
            let cmd=format!("{header}; prep -top top; {flow}; sat -seq 5 -set e 0 -set-at 2 e 1 -set-at 4 e 1 -set r 0 -set-at 4 r 1 -set d 15 -set-at 2 d 9 -show q");
            let result = run(
                "-s t.ys",
                &[("a.sv", rtl), ("a.il", il), ("t.ys", &cmd)],
                "",
                0,
            );
            for (i, bits) in ["0110", "1001", "1001", "0101", "0101"].iter().enumerate() {
                assert!(
                    result.contains(&format!("v {} q {bits}", i + 1)),
                    "{result}"
                );
            }
        }
    }
}

#[test]
fn check_union_of_edges_uses_previous_enable_and_data() {
    let il = r#"module \watch
wire input 1 \up
wire input 2 \dn
wire input 3 \en
wire input 4 \d
wire output 5 \z
connect \z \d
cell $check \prop
  parameter \FLAVOR "assert"
  parameter \TRG_ENABLE 1
  parameter \TRG_POLARITY 2'01
  parameter \TRG_WIDTH 2
  connect \TRG { \dn \up }
  connect \A \d
  connect \EN \en
end
end"#;
    for (up, dn, en, expected) in [
        (1, 1, 1, 1),
        (0, 0, 1, 1),
        (1, 0, 1, 1),
        (0, 1, 1, 0),
        (1, 0, 0, 0),
    ] {
        let cmd=format!("read_rtlil a.il; prep -top watch; clk2fflogic; sat -seq 2 -set-at 1 up 0 -set-at 1 dn 1 -set-at 2 up {up} -set-at 2 dn {dn} -set-at 1 en {en} -set-at 2 en 0 -set-at 1 d 0 -set-at 2 d 1 -prove-asserts -verify");
        let result = run("-s t.ys", &[("a.il", il), ("t.ys", &cmd)], "", expected);
        assert_eq!(result.contains("COUNTEREXAMPLE"), expected == 1);
    }
}

#[test]
fn same_process_disjoint_updates_keep_their_own_edges() {
    let il = r#"module \split
wire input 1 \c
wire input 2 \d
wire output 3 \x
wire output 4 \y
process \p
  sync posedge \c
    update \x \d
  sync negedge \c
    update \y \d
end
end"#;
    let cmd="read_rtlil a.il; prep -top split; clk2fflogic; sat -seq 3 -set-init-zero -set c 0 -set-at 2 c 1 -set d 1 -show x -show y";
    let result = run("-s t.ys", &[("a.il", il), ("t.ys", cmd)], "", 0);
    assert!(
        result.contains("v 2 x 1") && result.contains("v 2 y 0") && result.contains("v 3 y 1"),
        "{result}"
    );
    run(
        "-s t.ys",
        &[
            ("a.il", &il.replace("update \\y", "update \\x")),
            ("t.ys", cmd),
        ],
        "",
        2,
    );
}

#[test]
fn packed_write_and_read_use_shared_wide_port_base() {
    let il = r#"module \wide
wire input 1 \c
wire width 8 input 2 \d
wire width 8 output 3 \q
cell $mem_v2 \ram
    parameter \MEMID "\\words"
    parameter \WIDTH 4
    parameter \SIZE 2
    parameter \ABITS 1
    parameter \OFFSET 0
    parameter \INIT 8'00110001
    parameter \RD_PORTS 2
    parameter \WR_PORTS 2
    parameter \RD_WIDE_CONTINUATION 2'10
    parameter \WR_WIDE_CONTINUATION 2'10
    parameter \WR_CLK_ENABLE 2'11
    parameter \WR_CLK_POLARITY 2'11
    parameter \WR_PRIORITY_MASK 4'0000
    parameter \RD_CLK_ENABLE 2'00
    connect \RD_ADDR 2'10
    connect \RD_DATA \q
    connect \RD_EN 2'11
    connect \WR_CLK { \c \c }
    connect \WR_DATA \d
    connect \WR_ADDR 2'10
    connect \WR_EN 8'11110011
end
end"#;
    let cmd="read_rtlil a.il; prep -top wide; memory_map -formal; clk2fflogic; sat -seq 2 -set c 0 -set-at 2 c 1 -set d 166 -show q";
    let result = run("-s t.ys", &[("a.il", il), ("t.ys", cmd)], "", 0);
    assert!(
        result.contains("v 1 q 00110001") && result.contains("v 2 q 10100010"),
        "{result}"
    );
    let async_write = il.replace("WR_CLK_ENABLE 2'11", "WR_CLK_ENABLE 2'00");
    assert!(
        run("-s t.ys", &[("a.il", &async_write), ("t.ys", cmd)], "", 0).contains("v 1 q 10100010")
    );
    for invalid in [
        il.replace("CONTINUATION 2'10", "CONTINUATION 2'11"),
        il.replace("PRIORITY_MASK 4'0000", "PRIORITY_MASK 4'0010"),
    ] {
        run("-s t.ys", &[("a.il", &invalid), ("t.ys", cmd)], "", 2);
    }
}

#[test]
fn named_selection_uses_declaration_order_and_set_operations() {
    let il = r#"module \pins
wire width 2 input 1 \src_a
wire width 2 input 2 \src_b
wire input 3 \en
wire width 4 output 4 \q
connect \q { \src_b \src_a }
end"#;
    for expr in [
        "pins/i:src_*",
        "pins/i:src_b pins/i:src_a",
        "@ports pins/s:2 %i",
        "@ports pins/w:en %d",
        "pins/w:en @ports %D",
        "pins/i:src_a %c pins/i:src_b %%",
    ] {
        let cmd=format!("read_rtlil pins.il; hierarchy -top pins; select -set ports pins/i:*; select -set pick {expr}; select -assert-count 2 @pick; sat -set @pick 4'b0110 -prove q 9 -verify");
        run("-s t.ys", &[("pins.il", il), ("t.ys", &cmd)], "", 0);
    }
    run(
        "-s t.ys",
        &[
            ("pins.il", il),
            (
                "t.ys",
                "read_rtlil pins.il; hierarchy -top pins; select -set broken %d; sat -show q",
            ),
        ],
        "",
        2,
    );
}

#[test]
fn rtlil_constants_and_concatenated_case_match_sat_rails() {
    let il = r#"module \top
wire width 2 input 1 \sel
wire width 2 input 2 \v
wire width 4 output 3 \q
wire width 4 \next
process \p
  switch \sel
    case { \v [0] \v [1] }
      assign \next 4's10101
    case
      assign \next 4'zm-x
  end
  sync always
    update \q \next
end
end"#;
    let cmd="read_rtlil t.il; prep -top top; sat -enable_undef -seq 2 -set sel 1 -set v 2 -set-at 2 sel 2 -show q";
    let log = run("-s t.ys", &[("t.ys", cmd), ("t.il", il)], "", 0);
    assert!(
        log.contains("v 1 q 0101") && log.contains("v 2 q 000x"),
        "{log}"
    );
}

#[test]
fn asynchronous_load_and_clock_priority_are_observable() {
    let source = "module top(input clk, load, reset,input [3:0] alt,d,output reg [3:0] q);
        initial q=7;
        always @(negedge reset or posedge clk or posedge load)
           if(!reset) q<=0;else if(load) q<=alt;else q<=d; endmodule";
    for flow in ["clk2fflogic", "async2sync"] {
        let cmd=format!("read_verilog a.v; prep -top top; {flow}; sat -seq 4 -set reset 1 -set-at 1 reset 0 -set clk 0 -set-at 3 clk 1 -set load 0 -set-at 1 load 1 -set-at 2 load 1 -set alt 11 -set d 3 -show q");
        let log = run("-s t.ys", &[("a.v", source), ("t.ys", &cmd)], "", 0);
        assert!(
            log.contains("v 1 q 0000") && log.contains("v 2 q 1011") && log.contains("v 3 q 1011"),
            "{log}"
        );
        assert!(
            log.contains(if flow == "clk2fflogic" {
                "v 4 q 1011"
            } else {
                "v 4 q 0011"
            }),
            "{log}"
        );
    }
}

#[test]
fn disjoint_bus_writers_sample_prior_data_and_reject_overlap() {
    let design = "module split(input a,b,r,input [3:0] d,output reg [3:0] q);
        initial q=4'b0110;
        always @(posedge a or negedge r) if(!r) q[1:0]<=0;else q[1:0]<=d[1:0];
        always @(negedge b or negedge r) if(!r) q[3:2]<=3;else q[3:2]<=d[3:2];
        endmodule";
    let cmd="read_verilog t.v; prep -top split; clk2fflogic; sat -seq 4 -set d 9 -set-at 1 d 3 -set a 1 -set-at 1 a 0 -set b 1 -set-at 3 b 0 -set r 1 -set-at 4 r 0 -show q";
    let actual = run("-s t.ys", &[("t.ys", cmd), ("t.v", design)], "", 0);
    for (i, x) in ["0110", "0111", "1011", "1100"].iter().enumerate() {
        assert!(actual.contains(&format!("v {} q {x}", i + 1)), "{actual}");
    }
    run(
        "-s t.ys",
        &[("t.ys", cmd), ("t.v", &design.replace("q[3:2]", "q[2:1]"))],
        "",
        2,
    );
}

#[test]
fn rtlil_selection_crosses_aliases_and_respects_direction() {
    let design = r#"module \top
attribute \keep 1
wire input 1 \a
wire input 2 \b
wire output 3 \y
wire \n
wire \t
memory width 1 size 2 \ram
attribute \stage 2
cell $and \g
  parameter \A_WIDTH 1
  parameter \B_WIDTH 1
  parameter \Y_WIDTH 1
  parameter \A_SIGNED 0
  parameter \B_SIGNED 0
  connect \A \a
  connect \B \b
  connect \Y \n
end
connect \t \n
process \p
  sync always
    update \y \t
end
end"#;
    let cmd = "read_rtlil d.il; hierarchy -top top;
       select -assert-count 1 top/m:ram; select -assert-count 1 top/p:*;
       select -assert-count 1 top/r:A_WIDTH=1 top/a:stage>=2 %i;
       select -assert-count 2 top/w:t %a;
       select -set cone top/w:t %ci*;
       select -assert-count 5 @cone;
       select -assert-count 1 top/w:a %co* top/t:$and %i;
       select -assert-count 0 top/w:t %ci*:+$and[A] top/i:* %i;
       select -assert-count 1 top/w:t %ci*:+$and[A,Y] top/i:* %i;
       select -set inputs @cone top/i:* %i;
       proc; sat -set @inputs 2'b11 -prove y 1 -verify";
    run("-s c.ys", &[("c.ys", cmd), ("d.il", design)], "", 0);
    run(
        "-s c.ys",
        &[
            ("c.ys", &cmd.replace("5 @cone", "4 @cone")),
            ("d.il", design),
        ],
        "",
        2,
    );
    run(
        "-s c.ys",
        &[("c.ys", &cmd.replace("%ci*;", "%bad;")), ("d.il", design)],
        "",
        2,
    );
}

#[test]
fn combinational_feedback_requires_a_unique_solution() {
    let rtl = "module looped(input a,b,output y);
       wire t;assign t=b?a:y;assign y=b?t:~a;endmodule";
    let cmd =
        "read_verilog d; hierarchy -top looped; sat -seq 2 -set a 1 -set b 0 -set-at 2 b 1 -show y";
    let r = run("-s c.ys", &[("d", rtl), ("c.ys", cmd)], "", 0);
    assert!(r.contains("v 1 y 0") && r.contains("v 2 y 1"), "{r}");
    let unique = "module one(input a,output [1:0] y);wire [1:0] x;
      assign x={~x[0]&x[1],~x[0]&~x[1]};assign y=x^{2{a}};endmodule";
    run(
        "sat one d -set a 0 -prove y 2 -verify",
        &[("d", unique)],
        "",
        0,
    );
    for expr in ["a?b:y", "~y", "a^y"] {
        let d = format!("module bad(input a,b,output y);assign y={expr};endmodule");
        let m = run("sat bad d -prove y 0 -verify", &[("d", &d)], "", 2);
        assert!(m.contains("feedback") && !m.contains("PROVED"), "{m}");
    }
}

#[test]
fn nested_mux_feedback_preserves_last_latch_value() {
    let net = r#"module \muxloop
wire input 1 \a
wire input 2 \b
wire input 3 \d
attribute \init 1'0
wire output 4 \q
wire \mid
wire \next
cell $mux \u
  parameter \WIDTH 1
  connect \A \q
  connect \B \d
  connect \S \b
  connect \Y \mid
end
cell $mux \v
  parameter \WIDTH 1
  connect \A \mid
  connect \B \q
  connect \S \a
  connect \Y \next
end
process \hold
  sync always
    update \q \next
end
end"#;
    for mode in ["clk2fflogic", "async2sync"] {
        let cmd=format!("read_rtlil n.il; hierarchy -top muxloop; proc; {mode}; sat -seq 3 -set b 1 -set a 1 -set-at 1 a 0 -set d 1 -set-at 2 d 0 -show q");
        let r = run("-s t.ys", &[("t.ys", &cmd), ("n.il", net)], "", 0);
        assert!(
            r.contains("v 1 q 1") && r.contains("v 2 q 1") && r.contains("v 3 q 1"),
            "{r}"
        );
    }
}

#[test]
fn complementary_latches_follow_write_priority() {
    let rtl =
        "module interlock(input phase,input [1:0] a,b, input force_set, output reg [1:0] q,p);
      initial begin q=2;p=1;end
      always_latch begin if(phase) q<=p; if(force_set) q<=a;end
      always_latch begin if(!phase) p<=q; if(!phase && force_set) p<=b;end
      endmodule";
    let cmd="read_verilog -sv t.sv; hierarchy -top interlock; proc; clk2fflogic;
       sat -seq 3 -set a 3 -set b 0 -set force_set 0 -set-at 2 force_set 1 -set phase 1 -set-at 3 phase 0 -show q -show p";
    let r = run("-s t.ys", &[("t.sv", rtl), ("t.ys", cmd)], "", 0);
    assert!(
        r.contains("v 1 q 01")
            && r.contains("v 2 p 01")
            && r.contains("v 2 q 11")
            && r.contains("v 3 p 11"),
        "{r}"
    );
}

#[test]
fn mixed_clocked_and_async_writes_observe_pass_order() {
    let net = r#"module \mixed
  wire input 1 \c
  wire input 2 \a
  wire input 3 \b
  wire width 4 input 4 \d
  wire width 4 input 5 \e
  wire width 4 input 6 \ma
  wire width 4 input 7 \mb
  wire input 8 \rd
  wire width 4 output 9 \q
  cell $mem_v2 \M
    parameter \MEMID "\\store"
    parameter \WIDTH 4
    parameter \SIZE 2
    parameter \ABITS 1
    parameter \OFFSET 0
    parameter \INIT 8'10100101
    parameter \RD_PORTS 1
    parameter \RD_CLK_ENABLE 1'0
    parameter \RD_CLK_POLARITY 1'0
    parameter \RD_TRANSPARENCY_MASK 2'00
    parameter \RD_COLLISION_X_MASK 2'00
    parameter \RD_WIDE_CONTINUATION 1'0
    parameter \RD_CE_OVER_SRST 1'0
    parameter \RD_ARST_VALUE 4'x
    parameter \RD_SRST_VALUE 4'x
    parameter \RD_INIT_VALUE 4'x
    parameter \WR_PORTS 2
    parameter \WR_CLK_ENABLE 2'01
    parameter \WR_CLK_POLARITY 2'01
    parameter \WR_PRIORITY_MASK 4'0000
    parameter \WR_WIDE_CONTINUATION 2'00
    connect \RD_CLK 1'x
    connect \RD_EN 1'1
    connect \RD_ARST 1'0
    connect \RD_SRST 1'0
    connect \RD_ADDR \rd
    connect \RD_DATA \q
    connect \WR_CLK { 1'0 \c }
    connect \WR_ADDR { \b \a }
    connect \WR_DATA { \e \d }
    connect \WR_EN { \mb \ma }
  end
end"#;
    for (flow, want) in [
        (
            "clk2fflogic; memory_map -formal",
            ["0101", "0101", "1110", "1110"],
        ),
        (
            "memory_map -formal; clk2fflogic",
            ["1100", "1101", "1110", "1100"],
        ),
    ] {
        let cmd=format!("read_rtlil m.il; hierarchy -top mixed; {flow}; opt_clean; sat -seq 4 -set-init-zero -enable_undef -set c 0 -set-at 3 c 1 -set d 12 -set-at 2 d 13 -set e 2 -set rd 0 -set a 0 -set b 0 -set ma 15 -set mb 3 -set-at 1 mb 0 -set-at 2 mb 0 -set-at 4 mb 0 -show q");
        let r = run("-s t.ys", &[("t.ys", &cmd), ("m.il", net)], "", 0);
        for (i, value) in want.iter().enumerate() {
            assert!(r.contains(&format!("v {} q {value}", i + 1)), "{flow}\n{r}");
        }
    }
}

#[test]
fn feedback_preserves_unknown_data_under_defined_phase() {
    let d = "module interx(input phase,en,input [1:0] a,output reg [1:0] q,p);
      initial begin q=1;p=2;end
      always_latch begin if(phase) q<=p;if(en) q<=a;end
      always_latch if(!phase) p<=q;
      endmodule";
    let cmd="read_verilog -sv x.sv; hierarchy -top interx; proc; clk2fflogic;
      sat -seq 4 -enable_undef -set-def phase -set-def en -set phase 1 -set-at 2 phase 0 -set a 3 -set en 0 -set-at 1 en 1 -set-at 1 a 2'bx1 -show q -show p";
    let r = run("-s t.ys", &[("t.ys", cmd), ("x.sv", d)], "", 0);
    assert!(
        r.contains("v 1 q x1") && r.contains("v 2 p x1") && r.contains("v 4 q x1"),
        "{r}"
    );
}

#[test]
fn source_memory_port_order_controls_simultaneous_writes() {
    let clock = "always @(posedge c) if(w) mem[a]<=d;";
    let level = "always @* if(v) mem[b]=e;";
    for (first, second, expected) in [(clock, level, "0011"), (level, clock, "0100")] {
        let sv = format!(
            "module both(input c,w,v,a,b,rd,input [3:0] d,e,output [3:0] q);
            (* nomem2reg *) reg [3:0] mem[0:1];
            initial begin mem[0]=5;mem[1]=10;end
            {first}
            {second}
            assign q=mem[rd];
            endmodule"
        );
        let script="read_verilog -sv d.sv; hierarchy -top both; proc; clk2fflogic; memory_map -formal;
            sat -seq 3 -set-init-zero -set c 0 -set-at 2 c 1 -set w 1 -set v 0 -set-at 2 v 1 -set rd 0 -set d 3 -set e 4 -set a 0 -set b 0 -show q";
        let result = run("-s job", &[("job", script), ("d.sv", &sv)], "", 0);
        assert!(
            result.contains("v 1 q 0101")
                && result.contains(&format!("v 2 q {expected}"))
                && result.contains(&format!("v 3 q {expected}")),
            "{result}"
        );
    }
}

#[test]
fn rtlil_private_selection_uses_twine_names() {
    let il = r#"metadata
  twines
    root 101 "$path"
    suffix 102 101 "$mux"
    suffix 103 102 "_Y"
  end
end
module \demo
wire input 1 \pin
wire $priv@103
wire output 2 \q
connect $priv@103 \pin
connect \q $priv@103
end"#;
    let cmd =
        "read_rtlil demo.il; select -assert-count 1 demo/w:*$mux_Y; select -list demo/w:q %ci*";
    let result = run("-s job", &[("job", cmd), ("demo.il", il)], "", 0);
    assert!(
        result.contains("demo/$path$mux_Y")
            && result.contains("demo/pin")
            && !result.contains("$rtlil_"),
        "{result}"
    );
}

const SELECT_RTLIL: &str = r#"attribute \class "peripheral"
module \leaf
  wire input 1 \D
  wire output 2 \Y
  connect \Y \D
end
attribute \class "main"
module \objects
  attribute \keep 1
  wire input 1 \a
  attribute \color "red"
  wire input 2 \b
  wire input 3 \c
  wire output 4 \q
  wire \n
  wire \tap
  wire \z
  wire \h
  memory width 1 size 2 \words
  attribute \stage 2
  cell $and \u_and
    parameter \A_WIDTH 1
    parameter \B_WIDTH 1
    parameter \Y_WIDTH 1
    parameter \A_SIGNED 0
    parameter \B_SIGNED 0
    connect \A \a
    connect \B \b
    connect \Y \n
  end
  cell $xor \u_xor
    parameter \A_WIDTH 1
    parameter \B_WIDTH 1
    parameter \Y_WIDTH 1
    parameter \A_SIGNED 0
    parameter \B_SIGNED 0
    connect \A \n
    connect \B \c
    connect \Y \q
  end
  cell \leaf \sub
    connect \D \n
    connect \Y \h
  end
  process \copy
    sync always
      update \z \b
  end
  connect \tap \n
end"#;

#[test]
fn random_selection_tracks_the_script_stream_and_object_kinds() {
    let code = "read_rtlil d.il; select -list objects/w:* %R3";
    let result = run("-s t", &[("d.il", SELECT_RTLIL), ("t", code)], "", 0);
    let names: std::collections::BTreeSet<_> = result.lines().collect();
    assert_eq!(
        names,
        ["objects/a", "objects/c", "objects/n"]
            .into_iter()
            .collect()
    );
    let code = "read_rtlil d.il; select -set first objects/w:* %R2;
       select -assert-count 2 @first;
       select -assert-none objects/p:* %R;
       select -assert-none objects/m:* %R;
       select -assert-none objects/* %R0;
       select -assert-count 11 objects/* %R99";
    run("-s t", &[("d.il", SELECT_RTLIL), ("t", code)], "", 0);
    run(
        "-s t",
        &[
            ("d.il", SELECT_RTLIL),
            ("t", "read_rtlil d.il; select -list %R"),
        ],
        "",
        2,
    );
}

#[test]
fn selections_rebind_live_names_after_clean_flatten_and_mapping() {
    let code = "read_rtlil d.il; hierarchy -top objects;
      select -set old objects/c:*; select -assert-count 1 objects/p:*;
      proc; opt_clean; select -assert-count 2 @old; select -assert-none objects/p:*;
      select -assert-none objects/m:*; select -assert-none objects/c:sub;
      simplemap; select -assert-none @old; select -assert-count 1 objects/t:$_AND_;
      select -assert-count 1 objects/t:$_XOR_; select -set in objects/i:*;
      sat -set @in 3'b110 -prove q 1 -verify";
    run("-s t", &[("d.il", SELECT_RTLIL), ("t", code)], "", 0);
    let flat = "read_rtlil d.il; hierarchy -top objects; proc; flatten;
      select -assert-count 1 objects/t:$scopeinfo;
      select -assert-count 2 objects/w:sub.*;
      select -assert-count 1 objects/w:h %ci* objects/i:a %i;
      select -assert-none leaf/*";
    run("-s t", &[("d.il", SELECT_RTLIL), ("t", flat)], "", 0);
}

#[test]
fn synthesis_rebuilds_connectivity_and_preserves_visible_outputs() {
    let rtl="module m(input a,b,c,output q); wire ab,dead; assign ab=a&b;assign dead=b|c;assign q=ab^c; endmodule";
    let code = "read_verilog m.v; synth -top m; select -assert-min 1 m/c:*;
      select -assert-count 3 m/o:* %ci* m/i:* %i; select -set pins m/i:*;
      sat -set @pins 3'b110 -prove q 1 -verify";
    run("-s t", &[("m.v", rtl), ("t", code)], "", 0);
    let negative = code.replace("-prove q 1", "-prove q 0");
    let trace = run("-s t", &[("m.v", rtl), ("t", &negative)], "", 1);
    assert!(trace.contains("COUNTEREXAMPLE"));
}

#[test]
fn dynamic_row_and_part_select_keep_unwritten_bits() {
    let rtl="module lanes(input clk,wr, input [1:0] addr,rd, input [2:0] pos, input [2:0] data,output [7:0] q);
 reg [7:0] mem[0:3];
 initial begin mem[0]=8'ha5;mem[1]=8'h5a;mem[2]=8'h3c;mem[3]=8'hc3;end
 always @(posedge clk) if(wr) mem[addr][pos +: 3]<=data;
 assign q=mem[rd];
endmodule";
    let code="read_verilog -sv l.sv; hierarchy -top lanes; proc; clk2fflogic; memory_map -formal;
      sat -seq 3 -set-init-zero -set clk 0 -set-at 2 clk 1 -set wr 1 -set addr 1 -set rd 1 -set pos 1 -set data 6 -show q";
    for (op, want) in [("+:", "01011100"), ("-:", "01011010")] {
        let src = rtl.replace("+:", op);
        let result = run("-s t", &[("l.sv", &src), ("t", code)], "", 0);
        assert!(
            result.contains("v 1 q 01011010")
                && result.contains(&format!("v 2 q {want}"))
                && result.contains(&format!("v 3 q {want}")),
            "{result}"
        );
    }
}

#[test]
fn enum_and_two_dimensional_indexing_follow_sequential_sampling() {
    let text = "module control(input c,en,clear,input [1:0] x, output logic [2:0] q);
typedef enum logic [2:0] { A, B=3, C } phase_t;
phase_t state;
logic [1:0] m [2][2];
always_ff @(posedge c) begin
  if (clear) begin
    state<=A;
    for(int i=0;i<2;++i) for(int j=0;j<2;j=j+1) m[i][j]<=i+j;
  end else if(en) begin
    state<=state==A ? B : C;
    m[x[1]][x[0]]<=x;
  end
end
assign q=state^3'(m[x[0]][x[1]]);
endmodule
";
    let script="read_verilog -sv d.sv; prep -top control; memory_map; opt_clean; sat -seq 9 -set-init-zero -set clear 0 -set-at 1 clear 1 -set en 1 -set-at 5 en 0 -set x 2 -set-at 3 x 1 -set-at 4 x 0 -set-at 6 x 3 -set-at 7 x 1 -show q";
    let result = run("-s t", &[("d.sv", text), ("t", script)], "", 0);
    for (step, value) in [
        "000", "001", "001", "100", "101", "110", "110", "101", "101",
    ]
    .iter()
    .enumerate()
    {
        assert!(
            result.contains(&format!("v {} q {value}", step + 1)),
            "{result}"
        );
    }
}

#[test]
fn automatic_top_requires_one_uninstantiated_module() {
    let rtl = "module sub(input a,output y);assign y=~a;endmodule
       module parent(input a,output q);sub u(.a(a),.y(q));endmodule";
    let net = run("blif -auto-top t", &[("t", rtl)], "", 0);
    assert!(net.starts_with(".model parent\n"));
    run("equiv-blif -auto-top t", &[("t", rtl)], &net, 0);
    let ambiguous = format!("{rtl} module unrelated(input a,output y);assign y=a;endmodule");
    let error = run("blif -auto-top t", &[("t", &ambiguous)], "", 2);
    assert!(error.contains("multiple independent tops"));
}

#[test]
fn driver_claims_respect_static_paths_and_independent_owners() {
    let conflict = "module m(input a,b,output y);assign y=a;assign y=b;endmodule";
    let overlap =
        "module m(input clk,a,output reg y);always @(posedge clk) y<=a;always @* y=~a;endmodule";
    let driven = "module sub(input a,output q);assign q=a;endmodule
        module m(input a,b,output y);sub p(a,y);sub r(b,y);endmodule";
    let initial = "module m(input [1:0] a,output logic [1:0] y);
        initial y='0;assign y[0]=a[0];assign y[1]=a[1];endmodule";
    for source in [conflict, overlap, driven, initial] {
        for cmd in ["blif m d", "sat m d -prove y 0 -verify"] {
            let msg = run(cmd, &[("d", source)], "", 2);
            assert!(msg.contains("drivers") && !msg.contains("PROVED"), "{msg}");
        }
    }
    let disjoint = "module m(input [1:0] a, output [1:0] y); genvar g;
        generate for(g=0;g<2;g=g+1) begin: lane assign y[g]=a[1-g];end endgenerate endmodule";
    run(
        "sat m d -set a 2 -prove y 1 -verify",
        &[("d", disjoint)],
        "",
        0,
    );
    let slot = "module m(input clk,d,output y);reg mem[0:1];
        always @(posedge clk) mem[1]<=d;assign y=mem[0];endmodule";
    let m = run("blif m d", &[("d", slot)], "", 2);
    assert!(m.contains("undriven memory"), "{m}");
    let error = run(
        "sat m d -seq 1 -set-init-zero -prove y 0 -verify",
        &[("d", slot)],
        "",
        2,
    );
    assert!(error.contains("undriven memory"), "{error}");
}

#[test]
fn elaborated_names_do_not_capture_unrelated_scopes() {
    let rtl = "module child(input a,output y);assign y=a^missing;endmodule
        module m(input a,missing,output y);child p(a,y);endmodule";
    run("blif m d", &[("d", rtl)], "", 2);
    let pass = "module leaf(input a,output b);assign b=~a;endmodule
        module m(input a,output y);leaf u(a,t);assign y=t;endmodule";
    run("sat m d -set a 1 -prove y 0 -verify", &[("d", pass)], "", 0);
    let strict = format!("`default_nettype none\n{pass}");
    run("blif m d", &[("d", &strict)], "", 2);
    let multiple = format!("{pass} module other(input a,output b); assign b=a;endmodule");
    assert!(run("blif -hierarchy-top d", &[("d", &multiple)], "", 0).starts_with(".model m\n"));
    run("blif -auto-top d", &[("d", &multiple)], "", 2);
}

#[test]
fn generated_scope_and_packed_stride_preserve_bit_order() {
    let src = "module m(input [3:0] a,output [3:0] y); genvar k;
        generate for(k=1;k<=2;k=k+1) begin: lane
          wire [1:0] local_data; assign local_data=a[(k-1)*2+:2];
        end endgenerate
        assign y={lane[1].local_data,lane[2].local_data};endmodule";
    let direct = "module m(input [3:0] a,output [3:0] y);assign y={a[1:0],a[3:2]};endmodule";
    run(
        "equiv m d -- r -verify",
        &[("d", src), ("r", direct)],
        "",
        0,
    );
    let matrix = "module m(input [1:0][1:0] a,output [3:0] y);
        assign y={a[0],a[1][1],a[1][0]};endmodule";
    run(
        "equiv m d -- r -verify",
        &[("d", matrix), ("r", direct)],
        "",
        0,
    );
    let flipped = direct.replace("{a[1:0],a[3:2]}", "a");
    run(
        "equiv m d -- r -verify",
        &[("d", matrix), ("r", &flipped)],
        "",
        1,
    );
}

#[test]
fn tasks_capture_inputs_and_function_reads_use_the_current_frame() {
    let task = "module m(input clk,input [2:0] a,output reg [2:0] q);
        task put; input [2:0] x; begin q<=x+1;end endtask
        always @(posedge clk) put(a);endmodule";
    run(
        "sat m d -seq 2 -set a 5 -set-init-zero -prove-skip 1 -prove q 6 -verify",
        &[("d", task)],
        "",
        0,
    );
    let f = "module m(input [2:0] a,b,output [4:0] y);
        function automatic logic signed [2:0] op(input [2:0] x);
            op=x^b;endfunction assign y=op(a);endmodule";
    let log = run(
        "sat m d -seq 2 -set a 6 -set b 0 -set-at 2 b 7 -show y",
        &[("d", f)],
        "",
        0,
    );
    assert!(
        log.contains("v 1 y 11110") && log.contains("v 2 y 00001"),
        "{log}"
    );
}

#[test]
fn partial_selection_and_latch_are_observable() {
    let cut = "module m(input [2:0] a, output [3:0] y);assign y=a[4:1];endmodule";
    let log = run(
        "sat m d -set a 5 -enable_undef -show y",
        &[("d", cut)],
        "",
        0,
    );
    assert!(log.to_lowercase().contains("v 1 y xx10"), "{log}");
    let latch = "module m(input en,d,output reg y,z);
        always @* begin if(en)y=d;else y=y;z=~d;end endmodule";
    let log=run("sat m d -seq 2 -set-init-zero -set en 0 -set-at 1 en 1 -set-at 1 d 1 -set-at 2 d 0 -show y -show z",&[("d",latch)],"",0);
    assert!(log.contains("v 2 y 1") && log.contains("v 2 z 1"), "{log}");
}

#[test]
fn ambiguity_requires_two_stable_valuations() {
    let x = "module m(input a,output y);assign y=a^y;endmodule";
    let msg = run("blif m d", &[("d", x)], "", 2);
    assert!(msg.contains("two fixed points"), "{msg}");
    let y = x.replace("a^y", "~y");
    let msg = run("blif m d", &[("d", &y)], "", 2);
    assert!(
        !msg.contains("two fixed points") && msg.contains("feedback"),
        "{msg}"
    );
}

#[test]
fn retained_memory_must_have_an_applicable_strategy() {
    let src = "module m(input clk,wr,addr,d,output y);
        reg mem[0:1];always @(posedge clk) if(wr) mem[addr]<=d;
        assign y=mem[addr];endmodule";
    let gate = src.replace("mem[addr]<=d", "mem[addr]<=~d");
    let cfg="[gold]\nread_verilog g.v\nprep -top m\nmemory_map\n[gate]\nread_verilog i.v\nprep -top m\n[strategy a]\nuse sat\ndepth 3\n";
    for (kind, hint) in [("sat", "No configured strategy"), ("sby", "Unhandled cell")] {
        let plan = cfg.replace("use sat", &format!("use {kind}"));
        let msg = run(
            "eqy p.eqy",
            &[("p.eqy", &plan), ("g.v", src), ("i.v", &gate)],
            "",
            1,
        );
        assert!(
            msg.contains(hint) && msg.contains("gate.mem") && !msg.contains("PASS"),
            "{msg}"
        );
    }
    let mapped = cfg.replace("[strategy a]", "memory_map\n[strategy a]");
    let alias = src.replace("mem[addr]<=d", "mem[addr]<=~~d");
    run(
        "eqy p.eqy",
        &[("p.eqy", &mapped), ("g.v", src), ("i.v", &alias)],
        "",
        0,
    );
    run(
        "eqy p.eqy",
        &[("p.eqy", &mapped), ("g.v", src), ("i.v", &gate)],
        "",
        2,
    );
}

#[test]
fn eqy_accepts_only_literal_sleep_without_a_shell() {
    let a = "module m(input a,output y);assign y=a;endmodule";
    let b = "module m(input a,output y);assign y=~~a;endmodule";
    let cfg="[gold]\nread_verilog a.v\nprep -top m\nexec -- sleep 0\n[gate]\nread_verilog b.v\nprep -top m\n[strategy c]\nuse sat\n";
    run(
        "eqy p.eqy",
        &[("p.eqy", cfg), ("a.v", a), ("b.v", b)],
        "",
        0,
    );
    for token in ["sleep -1", "sleep xyz", "sleep 0 extra", "other 0"] {
        let invalid = cfg.replace("sleep 0", token);
        run(
            "eqy p.eqy",
            &[("p.eqy", &invalid), ("a.v", a), ("b.v", b)],
            "",
            1,
        );
    }
}

#[test]
fn held_word_is_visible_to_downstream_parity() {
    let prev = "module m(input en,input [3:0] d, output reg [3:0] y,output reg p);
        always @* begin if(!en)y=y;else y=d; p=^y;end endmodule";
    let split = prev.replace("p=^y;end", "end always @* p=^y;");
    let job="[gold]\nread_verilog -sv g.sv\nprep -top m\n[gate]\nread_verilog -sv i.sv\nprep -top m\n[strategy step]\nuse sat\ndepth 3\n";
    let status = run(
        "eqy m.eqy",
        &[("m.eqy", job), ("g.sv", prev), ("i.sv", &split)],
        "",
        0,
    );
    assert!(status.contains("s INDUCTIVE"), "{status}");
    let fault = split.replace("p=^y", "p=^d");
    run(
        "eqy m.eqy",
        &[("m.eqy", job), ("g.sv", prev), ("i.sv", &fault)],
        "",
        2,
    );
    for code in [
        prev.to_owned(),
        prev.replace("if(!en)y=y;else y=d;", "y=en?d:y;"),
    ] {
        let trace=run("sat m d -seq 2 -set-init-def -set en 0 -set-at 1 en 1 -set-at 1 d 1 -set-at 2 d 0 -show p -show y",&[("d",&code)],"",0);
        assert!(
            trace.contains("v 2 p 1") && trace.contains("v 2 y 0001"),
            "{trace}"
        );
    }
    let no_storage = prev.replace("always @*", "always_comb");
    run("blif m d", &[("d", &no_storage)], "", 2);
}

#[test]
fn unpacked_word_pins_keep_indices_and_reject_input_writes() {
    let src = "module m(input [2:0] a[2:1], output [2:0] y[1:2]);
        assign y[1]=a[2];assign y[2]=~a[1];endmodule";
    let net = run("blif m d", &[("d", src)], "", 0);
    assert!(net.contains("i_a[2]_2") && net.contains("o_y[1]_0"));
    run("equiv-blif m d", &[("d", src)], &net, 0);
    let other = src.replace("~a[1]", "a[1]");
    run("equiv-blif m d", &[("d", &other)], &net, 1);
    let invalid = src.replace("endmodule", "assign a[1]=3'b000;endmodule");
    run("blif m d", &[("d", &invalid)], "", 2);
}

#[test]
fn hierarchical_pin_binding_does_not_create_a_free_net() {
    let src = "module leaf(input a,output y);assign y=~a;endmodule
     module m(input a,output z);leaf first(.a(a));leaf second(.a(first.y),.y(z));endmodule";
    run("sat m d -prove z a -verify", &[("d", src)], "", 0);
    let bad = src.replace("first.y", "first.missing");
    run("blif m d", &[("d", &bad)], "", 2);
    let implicit = "module m(input [1:0] a,output y);assign unseen=a; assign y=unseen;endmodule";
    run(
        "sat m d -set a 2 -prove y 0 -verify",
        &[("d", implicit)],
        "",
        0,
    );
    let strict = format!("`default_nettype none\n{implicit}");
    run("blif m d", &[("d", &strict)], "", 2);
}

#[test]
fn function_return_and_unsigned_subtraction_loop() {
    let src = "module m(input [7:0] a,output [7:0] y);
      function automatic [7:0] reduce(input [7:0] x);
        reg [7:0] z; z=x;while(z>=8'd13) z=z-8'd13;return z;
      endfunction assign y=reduce(a);endmodule";
    let alt = "module m(input [7:0] a, output [7:0] y);assign y=a % 8'd13;endmodule";
    run("equiv m d -- r -verify", &[("d", src), ("r", alt)], "", 0);
    let trace = run("sat m d -show-ports -all", &[("d", src)], "", 0);
    let mut seen = 0;
    let mut a = 0;
    for l in trace.lines().filter(|l| l.starts_with("v 1 ")) {
        let s: Vec<_> = l.split_whitespace().collect();
        let n = usize::from_str_radix(s[3], 2).unwrap();
        if s[2] == "a" {
            a = n;
        } else {
            assert_eq!(a % 13, n);
            seen += 1;
        }
    }
    assert_eq!(seen, 256);
    let invalid = src.replace("z-8'd13", "z-8'd12");
    run("blif m d", &[("d", &invalid)], "", 2);
}

#[test]
fn signed_based_values_allow_whitespace_and_macro_digits() {
    let rtl = "`define VAL 15\nmodule m(input a,output [7:0] y,z);
        assign y=4'sD `VAL;
        assign z=a ? -4'sd 3 : 4'SH F; endmodule";
    for (a, value) in [(0, 255), (1, 253)] {
        let cmd = format!("sat m d -set a {a} -prove y 255 -prove z {value} -verify");
        run(&cmd, &[("d", rtl)], "", 0);
    }
    let misplaced = rtl.replace("-4'sd 3", "4'sd-3");
    run("blif m d", &[("d", &misplaced)], "", 2);
}

#[test]
fn nested_generate_labels_bind_the_selected_branch() {
    let a = "module m(input [2:0] a, output reg [2:0] y);
       genvar i;
       generate for(i=0;i<3;i=i+1)begin: lane
          if(i==1)begin: invert
             wire bit_value;assign bit_value=~a[i];
          end else begin: copy
             wire bit_value;assign bit_value=a[i];
          end
       end endgenerate
       always @* begin
          y[0]=lane[0].copy.bit_value;
          y[1]=lane[1].invert.bit_value;
          y[2]=lane[2].copy.bit_value;
       end endmodule";
    let b = "module m(input [2:0] a,output [2:0] y);assign y=a^3'b010;endmodule";
    run("equiv m a -- b -verify", &[("a", a), ("b", b)], "", 0);
    let invalid = a.replace("lane[1].invert", "lane[1].copy");
    run("blif m a", &[("a", &invalid)], "", 2);
}

#[test]
fn signed_unpacked_words_retain_their_type_until_bit_selection() {
    let src = "module m(input signed [3:0] a,b,input s,output [7:0] y,z,part);
        wire signed [3:0] lanes [0:1]; assign lanes[0]=a;assign lanes[1]=b;
        assign y=lanes[s]*lanes[1-s];
        assign z=(lanes[0]+lanes[1])>>>1;
        assign part=lanes[s][3:0];endmodule";
    let flat = "module m(input signed [3:0] a,b,input s,output [7:0] y,z,part);
        assign y=a*b;assign z=(a+b)>>>1;assign part=s?b[3:0]:a[3:0];endmodule";
    run("equiv m a -- b -verify", &[("a", src), ("b", flat)], "", 0);
    let wrong = src.replace("wire signed", "wire");
    let log = run(
        "equiv m a -- b -verify",
        &[("a", src), ("b", &wrong)],
        "",
        1,
    );
    assert!(log.contains("COUNTEREXAMPLE"), "{log}");
    run(
        "sat m t -set a 14 -set b 3 -set s 0 -prove y 250 -prove z 0 -prove part 14 -verify",
        &[("t", src)],
        "",
        0,
    );
}

#[test]
fn mixed_signed_context_reaches_nested_operands_but_stops_at_casts() {
    let rtl = "module m(input signed [2:0] a,b,input [2:0] u,input sel,
        output [5:0] sum,prod,arm,shifted,wrapped);
        assign sum=(a+b)+u;assign prod=(a*b)+u;
        assign arm=sel? a:u;assign shifted=(a>>>1)+u;
        assign wrapped=$unsigned(a+b)+u;endmodule";
    run("sat m t -set a 7 -set b 2 -set u 1 -set sel 1 -prove sum 10 -prove prod 15 -prove arm 7 -prove shifted 4 -prove wrapped 2 -verify",&[("t",rtl)],"",0);
}

#[test]
fn untyped_thresholds_and_explicit_scalar_parameters_have_different_types() {
    let rtl = "module m(input signed [7:0] a,output lt,ul,hit,output [3:0] len);
       parameter LIMIT=10;parameter unsigned U=10;parameter logic WIDTH=24;
       assign lt=a<LIMIT;assign ul=a<U;
       assign hit=(a>=LIMIT)||(a<=-LIMIT);assign len=$bits(WIDTH);endmodule";
    run(
        "sat m d -set a 255 -prove lt 1 -prove ul 0 -prove hit 0 -prove len 1 -verify",
        &[("d", rtl)],
        "",
        0,
    );
    run(
        "sat m d -set a 246 -prove hit 1 -verify",
        &[("d", rtl)],
        "",
        0,
    );
}

#[test]
fn ascending_ranges_and_clipped_part_selects_use_physical_bit_order() {
    let rtl = "module m(input [0:3] a,input [3:0] b,output [1:0] y,output [3:0] z);
       assign y=a[0:1];assign z=b[2:-1];endmodule";
    let log = run(
        "sat m t -enable_undef -set a 9 -set b 5 -show y -show z",
        &[("t", rtl)],
        "",
        0,
    );
    assert!(
        log.contains("v 1 y 10") && log.to_lowercase().contains("v 1 z 101x"),
        "{log}"
    );
    let short = "module m(input a,output y); wire [3:0] stage [0:1];
       assign stage[1][0]=a; assign y=stage[1];endmodule";
    run("sat m d -prove y a -verify", &[("d", short)], "", 0);
    let bad = short.replace("output y", "output [1:0] y");
    run("blif m d", &[("d", &bad)], "", 2);
}

#[test]
fn matrix_reset_and_linearized_column_arithmetic_agree() {
    let rtl =
        "module m(input clk,rst_n,we,input [1:0] r,input [2:0] c,input [3:0] d,output [3:0] y);
       reg [3:0] mem [0:2][0:3];
       always @(posedge clk or negedge rst_n)
         if(!rst_n)begin
           for(int i=0;i<3;i=i+1)for(int j=0;j<4;j=j+1)mem[i][j]<=0;
         end else if(we)mem[r][c]<=d;
       assign y=mem[r][c];endmodule";
    let script="read_verilog -sv a.sv;prep -top m;async2sync;memory_map;
       sat -seq 4 -set-init-zero -set rst_n 1 -set-at 1 rst_n 0 -set we 0 -set-at 2 we 1 -set r 2 -set c 0 -set-at 2 r 1 -set-at 2 c 4 -set-at 4 rst_n 0 -set d 13 -show y";
    let trace = run("-s t.ys", &[("a.sv", rtl), ("t.ys", script)], "", 0);
    for expected in ["v 1 y 0000", "v 2 y 0000", "v 3 y 1101", "v 4 y 0000"] {
        assert!(trace.contains(expected), "{trace}");
    }
    let invalid = rtl.replace("j<4", "j<3");
    run("-s t.ys", &[("a.sv", &invalid), ("t.ys", script)], "", 2);
}

#[test]
fn parameter_reset_and_internal_reset_remain_visible() {
    let rtl = "module m(input clk,a,b,d,output reg q,output reg y);
        localparam LOW=1'b0;wire combined=a&b;
        always @(posedge clk or negedge a)if(a==LOW)q<=1;else q<=d;
        always @(posedge clk or negedge combined)if(!combined)y<=1;else y<=d;endmodule";
    let cmd="read_verilog -sv d;prep -top m;async2sync;
      sat -seq 3 -set-init-zero -set a 1 -set b 1 -set d 0 -set-at 2 b 0 -set-at 3 a 0 -show q -show y";
    let trace = run("-s t.ys", &[("d", rtl), ("t.ys", cmd)], "", 0);
    assert!(
        trace.contains("v 2 q 0") && trace.contains("v 2 y 1") && trace.contains("v 3 q 1"),
        "{trace}"
    );
    let bad = rtl.replace("if(a==LOW)", "if(a!=LOW)");
    run("-s t.ys", &[("d", &bad), ("t.ys", cmd)], "", 2);
}

#[test]
fn independent_json_checks_every_edge_and_state_bit() {
    let rtl = "module t(input clk,d,output reg q); always @(posedge clk) q<=d; endmodule";
    let json = r#"{"modules":{"t":{"ports":{"clk":{"direction":"input","bits":[2]},"d":{"direction":"input","bits":[3]},"q":{"direction":"output","bits":[4]}},"netnames":{"q":{"bits":[4]}},"cells":{"ff":{"type":"$dff","parameters":{"WIDTH":"1","CLK_POLARITY":"1"},"connections":{"CLK":[2],"D":[3],"Q":[4]}}}}}}"#;
    let cmd = "equiv-json t t.sv -- mapped.json";
    let check = |s: &str, rc| run(cmd, &[("t.sv", rtl), ("mapped.json", s)], "", rc);
    assert!(check(json, 0).contains("s ALIGNED_INDUCTIVE"));
    for bad in [
        json.replace(r#""D":[3]"#, r#""D":[2]"#),
        json.replace(r#""CLK_POLARITY":"1""#, r#""CLK_POLARITY":"0""#),
    ] {
        assert!(check(&bad, 1).contains("s STEP_DIFFERENCE"));
    }
    assert!(check(&json.replace(r#""Q":[4]"#, r#""Q":[5]"#), 2).contains("unmatched register"));
    assert!(check(&json.replace(r#""D":[3]"#, r#""D":["x"]"#), 1).contains("s DEFINED_ONLY"));
}

#[test]
fn statement_labels_retain_the_named_process_and_conflicting_drivers() {
    let good =
        "module t(input a,output reg y);always @* begin label_one: begin y=a; end end endmodule";
    assert!(run("sat t t.sv -prove y a -verify", &[("t.sv", good)], "", 0).contains("s "));
    let bad = good.replace("endmodule", "always @* y=~a; endmodule");
    assert!(run("blif t t.sv", &[("t.sv", &bad)], "", 2).contains("conflicting"));
}

#[test]
fn explicit_zero_initialization_does_not_hide_a_reachable_counterexample() {
    let json = r#"{"modules":{"t":{"ports":{"clk":{"direction":"input","bits":[2]},"y":{"direction":"output","bits":[4]}},"netnames":{"q":{"bits":[3,4]}},"cells":{"ff":{"type":"$dff","parameters":{"WIDTH":"10","CLK_POLARITY":"1"},"connections":{"CLK":[2],"D":[4,4],"Q":[3,4]}}}}}}"#;
    let rtl="module t(input clk,output y);reg [1:0] q;always @(posedge clk)q<={q[1],1'b0};assign y=q[1];endmodule";
    let cmd = "equiv-json t -set-init-zero t.sv -- t.json";
    let files = [("t.sv", rtl), ("t.json", json)];
    assert!(run("equiv-json t t.sv -- t.json", &files, "", 1).contains("STEP_DIFFERENCE"));
    assert!(run(cmd, &files, "", 0).contains("ZERO_INDUCTIVE"));
    let bad = json.replace(r#""D":[4,4]"#, r#""D":[4,"1"]"#);
    assert!(run(cmd, &[("t.sv", rtl), ("t.json", &bad)], "", 1).contains("STEP_DIFFERENCE"));
}

#[test]
fn independent_word_cones_check_signed_multipliers_and_high_bits() {
    let rtl = "module s(input signed [3:0] a,b, output signed [7:0] y);assign y=a*b;endmodule";
    let json = r#"{"modules":{"s":{"ports":{"a":{"direction":"input","bits":[2,3,4,5]},"b":{"direction":"input","bits":[6,7,8,9]},"y":{"direction":"output","bits":[10,11,12,13,14,15,16,17]}},"netnames":{},"cells":{"mul":{"type":"$mul","parameters":{"A_SIGNED":"1","B_SIGNED":"1","A_WIDTH":"100","B_WIDTH":"100","Y_WIDTH":"1000"},"connections":{"A":[2,3,4,5],"B":[6,7,8,9],"Y":[10,11,12,13,14,15,16,17]}}}}}}"#;
    let cmd = "equiv-json s s.sv -- s.json";
    let ok = run(cmd, &[("s.sv", rtl), ("s.json", json)], "", 0);
    assert!(ok.contains("products=1") && ok.contains("s COMBINATIONAL"));
    let other = json.replace(r#""B_SIGNED":"1""#, r#""B_SIGNED":"0""#);
    assert!(run(cmd, &[("s.sv", rtl), ("s.json", &other)], "", 1).contains("STEP_DIFFERENCE"));
}

#[test]
fn invalid_json_or_unmapped_drivers_are_not_proofs() {
    let rtl = "module t(input a,output y);assign y=a;endmodule";
    let cmd = "equiv-json t t.sv -- ref.json";
    let json = r#"{"modules":{"t":{"ports":{"a":{"direction":"input","bits":[2]},"y":{"direction":"output","bits":[3]}},"netnames":{},"cells":{}}}}"#;
    assert!(run(cmd, &[("t.sv", rtl), ("ref.json", json)], "", 2).contains("unconnected"));
    assert!(run(cmd, &[("t.sv", rtl), ("ref.json", "{")], "", 2).contains("[logicsat]"));
}

#[test]
fn unknown_or_high_impedance_payloads_never_prove_zero() {
    let gold = r#"{"modules":{"t":{"ports":{"a":{"direction":"input","bits":[2]},"y":{"direction":"output","bits":["0"]}},"netnames":{},"cells":{}}}}"#;
    for value in ["1'bx", "1'bz", "a ? 1'b0 : 1'bx", "a ? 1'bz : 1'b0"] {
        let rtl = format!("module t(input a,output y);assign y={value};endmodule");
        let text = run(
            "equiv-json t t.sv -- g.json",
            &[("t.sv", &rtl), ("g.json", gold)],
            "",
            1,
        );
        assert!(text.contains("s RTL_UNDEFINED"), "{value} {text}");
    }
    let rtl = "module t(input a,output y);assign y=a^a;endmodule";
    assert!(run(
        "equiv-json t t.sv -- g.json",
        &[("t.sv", rtl), ("g.json", gold)],
        "",
        0
    )
    .contains("COMBINATIONAL"));
}

#[test]
fn reset_proof_checks_both_polarity_and_initial_transition() {
    let rtl="module t(input clk,rst,output reg [1:0] q);always @(posedge clk) if(rst) q<=2'b10;else q<={q[1],~q[1]};endmodule";
    let gold = r#"{"modules":{"t":{"ports":{"clk":{"direction":"input","bits":[2]},"rst":{"direction":"input","bits":[3]},"q":{"direction":"output","bits":[4,5]}},"netnames":{"q":{"bits":[4,5]}},"cells":{"hold":{"type":"$mux","parameters":{"WIDTH":"10"},"connections":{"A":["0",5],"B":["0","1"],"S":[3],"Y":[6,7]}},"reg":{"type":"$dff","parameters":{"WIDTH":"10","CLK_POLARITY":"1"},"connections":{"CLK":[2],"D":[6,7],"Q":[4,5]}}}}}}"#;
    let run_ref = |mode: &str, reference: &str, status| {
        run(
            &format!("equiv-json t {mode} t.sv -- t.json"),
            &[("t.sv", rtl), ("t.json", reference)],
            "",
            status,
        )
    };
    assert!(run_ref("", gold, 1).contains("STEP_DIFFERENCE"));
    assert!(run_ref("-set-init-zero", gold, 1).contains("STEP_DIFFERENCE"));
    assert!(run_ref("-reset rst 1", gold, 0).contains("RESET_INDUCTIVE"));
    let bad = gold.replace(r#""B":["0","1"]"#, r#""B":["0","0"]"#);
    assert!(run_ref("-reset rst 1", &bad, 1).contains("STEP_DIFFERENCE"));
    assert!(run_ref("-reset missing 1", gold, 2).contains("reset"));
    assert!(run_ref("-reset rst 2", gold, 2).contains("reset"));
}

#[test]
fn bidirectional_equivalence_checks_the_enable_and_external_sample() {
    let rtl =
        "module t(input en,a,inout pad,output y); assign pad=en?a:1'bz;assign y=pad;endmodule";
    let json = r#"{"modules":{"t":{"ports":{"en":{"direction":"input","bits":[2]},"a":{"direction":"input","bits":[3]},"pad":{"direction":"inout","bits":[4]},"y":{"direction":"output","bits":[4]}},"netnames":{},"cells":{"drive":{"type":"$mux","parameters":{"WIDTH":"1"},"connections":{"A":["z"],"B":[3],"S":[2],"Y":[4]}}}}}}"#;
    let cmd = "equiv-json t t.sv -- t.json";
    let check = |other: &str, rc| run(cmd, &[("t.sv", rtl), ("t.json", other)], "", rc);
    assert!(check(json, 0).contains("COMBINATIONAL"));
    for bad in [
        json.replace(r#""S":[2]"#, r#""S":[3]"#),
        json.replace(r#""B":[3]"#, r#""B":[2]"#),
        json.replace(
            r#""y":{"direction":"output","bits":[4]"#,
            r#""y":{"direction":"output","bits":[3]"#,
        ),
    ] {
        assert!(check(&bad, 1).contains("STEP_DIFFERENCE"));
    }
}

#[test]
fn asynchronous_control_data_changes_are_not_clock_edges() {
    let rtl="module t(input clk,rst,load,data,output reg q);always @(posedge clk or posedge rst or posedge load) if(rst) q<=0;else if(load) q<=data;else q<=q;endmodule";
    let net = r#"{"modules":{"t":{"ports":{"clk":{"direction":"input","bits":[2]},"rst":{"direction":"input","bits":[3]},"load":{"direction":"input","bits":[4]},"data":{"direction":"input","bits":[5]},"q":{"direction":"output","bits":[6]}},"netnames":{"q":{"bits":[6]}},"cells":{"s":{"type":"$and","parameters":{},"connections":{"A":[4],"B":[5],"Y":[7]}},"n":{"type":"$not","parameters":{},"connections":{"A":[5],"Y":[8]}},"r":{"type":"$and","parameters":{},"connections":{"A":[4],"B":[8],"Y":[9]}},"o":{"type":"$or","parameters":{},"connections":{"A":[9],"B":[3],"Y":[10]}},"ff":{"type":"$dffsr","parameters":{"WIDTH":"1","CLR_POLARITY":"1","SET_POLARITY":"1","CLK_POLARITY":"1"},"connections":{"CLK":[2],"SET":[7],"CLR":[10],"D":[6],"Q":[6]}}}}}}"#;
    let text = run(
        "equiv-json t t.sv -- t.json",
        &[("t.sv", rtl), ("t.json", net)],
        "",
        1,
    );
    assert!(text.contains("STEP_DIFFERENCE"));
}

#[test]
fn array_directions_and_high_index_bits_are_checked_before_cutting() {
    let rtl="module t(input [2:0]i,input [7:0]d, output [1:0]y);wire [1:0]v[0:3];genvar k;generate for(k=0;k<4;k=k+1)begin:a assign v[k]=d[k*2+:2];end endgenerate assign y=v[i];endmodule";
    let x = run(
        "sat t t.sv -enable_undef -set i 4 -set d 255 -show y",
        &[("t.sv", rtl)],
        "",
        0,
    );
    assert!(x.contains("y xx"), "{x}");
    let x = run(
        "sat t t.sv -enable_undef -set i 2 -set d 16 -show y",
        &[("t.sv", rtl)],
        "",
        0,
    );
    assert!(x.contains("y 01"), "{x}");
    let x = run(
        "sat t t.sv -enable_undef -set i 3'b0x0 -set d 255 -show y",
        &[("t.sv", rtl)],
        "",
        0,
    );
    assert!(x.contains("y xx"), "{x}");
}

#[test]
fn constant_stimulus_respects_time_overrides_slices_and_unset() {
    let rtl = "module t(input [1:0] a,output [1:0] y);assign y=a;endmodule";
    let files = [("t.sv", rtl)];
    let text = run(
        "sat t t.sv -seq 3 -enable_undef -set a 2 -set-at 2 a 1 -show y",
        &files,
        "",
        0,
    );
    for s in ["v 1 y 10", "v 2 y 01", "v 3 y 10"] {
        assert!(text.contains(s), "{text}");
    }
    let part = run(
        "sat t t.sv -seq 1 -enable_undef -set a 2 -set-at 1 a[0] 1 -show y",
        &files,
        "",
        0,
    );
    assert!(part.contains("v 1 y 11"), "{part}");
    // An unset frame must remain free, so it can take a value different
    // from the unconditional assignment.
    let unset = run(
        "sat t t.sv -seq 2 -enable_undef -set a 2 -unset-at 2 a -set-at 2 y 1 -show y",
        &files,
        "",
        0,
    );
    assert!(unset.contains("v 2 y 01"), "{unset}");
    let conflict = run(
        "sat t t.sv -seq 1 -enable_undef -set a 2 -set-any-undef a -show y",
        &files,
        "",
        0,
    );
    assert!(conflict.contains("UNSATISFIABLE"), "{conflict}");
}

#[test]
fn reset_trace_preserves_held_unknowns_and_rejects_data_dependent_loads() {
    let rtl="module t(input clk,rst,x,output reg a,b);always @(posedge clk or posedge rst) if(rst) a<=0;else begin a<=1;b<=x;end endmodule";
    let args = "sat t t.sv -seq 2 -enable_undef -reset rst 1 -set x 1 -show a -show b";
    let text = run(args, &[("t.sv", rtl)], "", 0);
    for s in ["v 1 a 0", "v 1 b x", "v 2 b 1"] {
        assert!(text.contains(s), "{text}");
    }
    let bad = rtl.replace("a<=0;", "a<=x;");
    assert!(run(args, &[("t.sv", &bad)], "", 2).contains("reset does not determine"));
    let proof = format!("{args} -prove a 0");
    assert!(run(&proof, &[("t.sv", rtl)], "", 2).contains("reset does not determine"));
}

#[test]
fn self_sensitive_nba_never_certifies_a_synthesized_fixed_point() {
    let hazard =
        "module t(input a,output reg y);always @(*) begin y=0; if(a && !y)y<=1;end endmodule";
    let stable = hazard.replace("a && !y", "a");
    let reference = r#"{"modules":{"t":{"ports":{"a":{"direction":"input","bits":[2]},"y":{"direction":"output","bits":[2]}},"netnames":{},"cells":{}}}}"#;
    let cmd = "equiv-json t t.sv -- t.json";
    let text = run(cmd, &[("t.sv", hazard), ("t.json", reference)], "", 1);
    assert!(
        text.contains("potential delta feedback on y") && text.contains("s UNKNOWN"),
        "{text}"
    );
    assert!(
        run(cmd, &[("t.sv", &stable), ("t.json", reference)], "", 0).contains("s COMBINATIONAL")
    );
    let nested = format!("{hazard}\nmodule parent(input a,output y);t child(a,y);endmodule");
    assert!(run("sat parent t.sv -show y", &[("t.sv", &nested)], "", 2).contains("child.y"));
    let edge="module t(input clk,a,output reg y);always @(posedge clk) begin y<=0;if(a&&!y)y<=1;end endmodule";
    assert!(run(
        "sat t t.sv -seq 2 -set-init-zero -show y",
        &[("t.sv", edge)],
        "",
        0
    )
    .contains("SATISFIABLE"));
}

#[test]
fn constant_dividend_matching_preserves_undefined_and_different_inputs() {
    use serde_json::json;
    let number = |x: usize| {
        (0..16)
            .map(|i| if (x >> i) & 1 == 1 { "1" } else { "0" })
            .collect::<Vec<_>>()
    };
    let a: Vec<_> = (2..18).collect();
    let input: Vec<_> = (20..36).collect();
    let q: Vec<_> = (40..56).collect();
    let mut net = json!({"modules":{"t":{
        "ports":{"a":{"direction":"input","bits":a},"s":{"direction":"input","bits":[18]},"y":{"direction":"output","bits":q}},
        "netnames":{},
        "cells":{
            "gate":{"type":"$mux","parameters":{},"connections":{"A":vec!["x";16],"B":a,"S":[18],"Y":input}},
            "div":{"type":"$div","parameters":{},"connections":{"A":input,"B":number(13),"Y":q}}
        }
    }}});
    let source = "module t(input [15:0]a,input s,output [15:0] y);assign y=a/16'd13;endmodule";
    let execute = |v: &serde_json::Value, status| {
        run(
            "equiv-json t t.sv -- t.json",
            &[("t.sv", source), ("t.json", &v.to_string())],
            "",
            status,
        )
    };
    let undef = execute(&net, 1);
    assert!(
        undef.contains("UNDEFINED") || undef.contains("DEFINED_ONLY"),
        "{undef}"
    );
    net["modules"]["t"]["cells"]["gate"]["connections"]["A"] = json!(a);
    assert!(execute(&net, 0).contains("s COMBINATIONAL"));
    net["modules"]["t"]["cells"]["gate"]["connections"]["B"][15] = json!(2);
    assert!(execute(&net, 1).contains("STEP_DIFFERENCE"));
}

#[test]
fn variable_product_sharing_checks_the_tail_and_unknown_inputs() {
    use serde_json::json;
    let a: Vec<_> = (2..19).collect();
    let b: Vec<_> = (19..36).collect();
    let operand: Vec<_> = (40..57).collect();
    let y: Vec<_> = (60..77).collect();
    let mut net = json!({"modules":{"t":{
        "ports":{
            "a":{"direction":"input","bits":a},"b":{"direction":"input","bits":b},
            "s":{"direction":"input","bits":[36]},"u":{"direction":"input","bits":[37]},
            "y":{"direction":"output","bits":y}
        },
        "netnames":{},
        "cells":{
            "both":{"type":"$and","parameters":{},"connections":{"A":[36],"B":[37],"Y":[38]}},
            "first":{"type":"$mux","parameters":{},"connections":{"A":b,"B":a,"S":[38],"Y":operand}},
            "product":{"type":"$mul","parameters":{},"connections":{"A":operand,"B":b,"Y":y}}
        }
    }}});
    let rtl =
        "module t(input [16:0] a,b,input s,u,output [16:0] y);assign y=(s?(u?a:b):b)*b;endmodule";
    let check = |v: &serde_json::Value, rc| {
        run(
            "equiv-json t t.sv -- t.json",
            &[("t.sv", rtl), ("t.json", &v.to_string())],
            "",
            rc,
        )
    };
    let pass = check(&net, 0);
    assert!(
        pass.contains("s COMBINATIONAL") && pass.contains("c checked arithmetic operand"),
        "{pass}"
    );
    net["modules"]["t"]["cells"]["first"]["connections"]["B"][16] = json!(2);
    let changed = check(&net, 1);
    assert!(changed.contains("s STEP_DIFFERENCE"), "{changed}");
    let pin = |name: &str| changed.lines().any(|line| line == format!("v i_{name} 1"));
    // This fault can affect bit 16 only when both selects and the
    // multiplier low bit are high, and the changed input bits differ.
    assert!(pin("s_0") && pin("u_0") && pin("b_0"), "{changed}");
    assert_ne!(pin("a_16"), pin("a_0"), "{changed}");
    net["modules"]["t"]["cells"]["first"]["connections"]["B"][16] = json!("x");
    let invalid = check(&net, 1);
    assert!(
        invalid.contains("UNDEFINED") || invalid.contains("DEFINED_ONLY"),
        "{invalid}"
    );
}

#[test]
fn combinational_datapaths_reject_local_faults() {
    let inputs = [
        ("gold.sv", include_str!("../complex_rtl/test_gold.sv")),
        ("gate.sv", include_str!("../complex_rtl/test_gate.sv")),
    ];
    for top in ["sat_mac", "shift32", "rr8", "secded13"] {
        let cmd = format!("equiv {top} gold.sv -- gate.sv");
        let pass = run(&format!("{cmd} -verify"), &inputs, "", 0);
        assert!(pass.contains("s EQUIVALENT"), "{top}: {pass}");
        let fail = run(&format!("{cmd} -DINJECT_FAULT=1 -verify"), &inputs, "", 1);
        assert!(fail.contains("s COUNTEREXAMPLE"), "{top}: {fail}");
        assert!(
            fail.lines().any(|l| {
                let Some((_, both)) = l.split_once(" gold=") else {
                    return false;
                };
                both.split_once(" gate=").is_some_and(|(a, b)| a != b)
            }),
            "{top}: {fail}"
        );
    }
}

#[test]
fn sequential_datapaths_prove_and_expose_the_first_bad_frame() {
    let inputs = [
        ("gold.sv", include_str!("../complex_rtl/test_gold.sv")),
        ("gate.sv", include_str!("../complex_rtl/test_gate.sv")),
    ];
    for (top, frame, pin) in [
        ("crc16_stream", 2, "crc"),
        ("elastic_pipe", 4, "out_valid"),
        ("dual_ram", 2, "q"),
        ("fifo4", 6, "level"),
    ] {
        let pair = format!("{top} gold.sv -- gate.sv");
        let prove = format!("induct {pair} -reset rst 1 -verify");
        let pass = run(&prove, &inputs, "", 0);
        assert!(pass.contains("s INDUCTIVE"), "{top}: {pass}");

        // A passing prefix alone must never certify the faulty implementation.
        let faulty = format!("equiv {pair} -DINJECT_FAULT=1 -reset rst 1 -verify -seq");
        let prefix = run(&format!("{faulty} {}", frame - 1), &inputs, "", 0);
        assert!(
            prefix.contains(&format!("s BOUNDED {}", frame - 1)),
            "{top}: {prefix}"
        );
        let trace = run(&format!("{faulty} {frame}"), &inputs, "", 1);
        assert!(trace.contains("s COUNTEREXAMPLE"), "{top}: {trace}");
        let key = format!("v {frame} {pin} gold=");
        let diff = trace
            .lines()
            .find_map(|l| l.strip_prefix(&key))
            .and_then(|s| s.split_once(" gate="));
        assert!(diff.is_some_and(|(a, b)| a != b), "{top}: {trace}");
    }
}

#[test]
fn binary_deletions_preserve_the_complete_witness_and_fixed_bits() {
    // The all-ones corner satisfies both. Bit zero only becomes removable
    // after the next bit has changed, so reducing once is insufficient.
    let files = [
        (
            "g",
            "module m(input [15:0] a,output y);assign y=a[2] & (a[0] | ~a[1]);endmodule",
        ),
        (
            "i",
            "module m(input [15:0] a,output y);assign y=0;endmodule",
        ),
    ];
    let s = run("equiv m g -- i -verify", &files, "", 1);
    assert!(
        s.contains("v 1 a 0000000000000100") && s.contains("signals=y"),
        "{s}"
    );
    let s = run("equiv m g -- i -set a[15] 1 -verify", &files, "", 1);
    assert!(s.contains("v 1 a 1000000000000100"), "{s}");
}

#[test]
fn shortest_fifo_witness_survives_reconvergence_and_eliminates_noise() {
    let rtl = [
        ("gold.sv", include_str!("../complex_rtl/test_gold.sv")),
        ("gate.sv", include_str!("../complex_rtl/test_gate.sv")),
    ];
    let cmd = "equiv fifo4 gold.sv -- gate.sv -DINJECT_FAULT=1 -reset rst 1 -verify";
    for options in [
        "-seq 6",
        "-seq 10",
        "-seq 20 -partition",
        "-seq 10 -set push 1 -set pop 0 -set-at 5 pop 1",
    ] {
        let s = run(&format!("{cmd} {options}"), &rtl, "", 1);
        assert!(s.contains("c first_diff frame=6 signals=full,level"), "{s}");
        assert!(s.contains("v 0 rst 1") && s.contains("v 0 clk 0->1"));
        assert_eq!(s.matches(" clk 0->1").count(), 7);
        assert_eq!(s.matches(" din 00000000").count(), 6);
        assert_eq!(s.matches(" rst 0").count(), 6);
        assert!(s.contains("v 5 pop 1") && s.contains("v 5 push 1"));
        assert!(s.contains("v 6 level gold=100 gate=011") && !s.contains("v 7 "));
    }
    let delayed = run(
        &format!("{cmd} -seq 12 -set-at 1 push 0 -set-at 2 din 193 -show din"),
        &rtl,
        "",
        1,
    );
    assert!(delayed.contains("frame=7 signals=full,level"), "{delayed}");
    assert!(delayed.contains("v 2 din 11000001") && !delayed.contains("v 8 "));
}

#[test]
fn falling_clock_data_and_reset_are_distinct_from_the_transition_event() {
    let a = "module m(input c,r,d,output reg q); always @(negedge c) if(!r) q<=0; else q<=c & d; endmodule";
    let b = a.replace("c & d", "1'b0");
    let inputs = [("a", a), ("b", b.as_str())];
    let cmd = "equiv m a -- b -seq 9 -reset r 0 -verify";
    let s = run(cmd, &inputs, "", 1);
    assert!(
        s.contains("first_diff frame=2 signals=q") && !s.contains("v 3 "),
        "{s}"
    );
    assert!(s.contains("v 0 r 0") && s.contains("v 1 r 1"));
    assert!(s.contains("v 1 c 1->0") && s.contains("v 1 c$sample 1"));
    assert!(s.contains("v 1 d 1") && s.contains("v 2 d 0"));
    assert!(run(&format!("{cmd} -set c 0"), &inputs, "", 0).contains("s BOUNDED 9"));
}

#[test]
fn shortest_witness_crosses_search_windows_and_preserves_future_constraints() {
    let src =
        "module m(input clk,r,d,output reg q);always @(posedge clk) if(r) q<=0;else q<=d;endmodule";
    let bad = src.replace("q<=d", "q<=0");
    let rtl = [("a", src), ("b", bad.as_str())];
    let base = "equiv m a -- b -seq 40 -reset r 1 -set d 0 -verify";
    let none = run(base, &rtl, "", 0);
    assert!(none.contains("s BOUNDED 40") && !none.contains("EQUIVALENT"));
    for target in [8, 9, 11, 16, 17, 27, 33, 40] {
        let cmd = format!("{base} -set-at {} d 1", target - 1);
        let s = run(&cmd, &rtl, "", 1);
        assert!(
            s.contains(&format!("first_diff frame={target} signals=q")),
            "{s}"
        );
        assert!(s.contains(&format!("v {target} q gold=1 gate=0")));
        assert!(!s.contains(&format!("v {} ", target + 1)));
    }
    // Assuming q=0 at t=2 excludes the otherwise feasible first failure
    // at t=1, even though t=2 is outside that putative witness.
    let trace = run(
        "sat m a -seq 40 -reset r 1 -set-at 2 q 0 -prove d 0 -verify",
        &[("a", src)],
        "",
        1,
    );
    assert!(
        trace.contains("first_diff frame=2 signals=d") && trace.contains("v 1 d 0"),
        "{trace}"
    );
}

#[test]
fn shortest_property_respects_skip_unknowns_and_whole_horizon_guards() {
    let inputs = [("m", "module m(input a,output y); assign y=a; endmodule")];
    let s = run(
        "sat m m -seq 7 -prove-skip 2 -prove y 0 -verify",
        &inputs,
        "",
        1,
    );
    assert!(
        s.contains("first_diff frame=3 signals=y") && !s.contains("v 4 "),
        "{s}"
    );
    let x = run(
        "sat m m -seq 6 -set-all-undef-at 2 a -set-at 1 a 0 -prove y 0 -verify",
        &inputs,
        "",
        1,
    );
    assert!(
        x.contains("first_diff frame=2 signals=y") && x.contains("v 2 y x"),
        "{x}"
    );
    let impossible = run(
        "sat m m -seq 6 -set-at 6 a 0 -set-all-undef-at 6 a -prove y 0 -verify",
        &inputs,
        "",
        2,
    );
    assert!(
        impossible.contains("unsatisfiable assumptions"),
        "{impossible}"
    );
    let all = run("sat m m -seq 2 -prove y 0 -all -show a", &inputs, "", 0);
    assert!(
        all.contains("EXHAUSTED 3") && all.matches("v 2 a ").count() == 3,
        "{all}"
    );
}

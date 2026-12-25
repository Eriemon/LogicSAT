//! Digital models for a limited set of I/O primitive configurations and
//! explicit, non-executable IP cut contracts. All parsing is internal.
use crate::elab::{static_value, Library};
use crate::logic::Logic;
use crate::rtl::{cell_definition, Action, Decl, Expr, Module, Res};
use std::collections::{BTreeMap, BTreeSet};

pub fn primitive(name: &str) -> Res<Module> {
    let text = match name {
        "RAM16X1D" => {
            r#"module lut_ram #(parameter INIT=16'd0,parameter IS_WCLK_INVERTED=0)
            (output DPO,SPO,input D,WCLK,WE,A0,A1,A2,A3,DPRA0,DPRA1,DPRA2,DPRA3);
            reg [15:0] bits;
            initial bits=INIT;
            wire [3:0] index={A3,A2,A1,A0};
            wire sample=WCLK^IS_WCLK_INVERTED;
            always @(posedge sample) if(WE) bits[index]<=D;
            assign SPO=bits[index];
            assign DPO=bits[{DPRA3,DPRA2,DPRA1,DPRA0}];
        endmodule"#
        }
        "ODDR" => {
            r#"module ddr_out #(parameter DDR_CLK_EDGE="OPPOSITE_EDGE",parameter INIT=0,parameter SRTYPE="SYNC")
            (output Q,input C,CE,D1,D2,R,S);
            reg first,second;
            initial begin
                if(DDR_CLK_EDGE!="SAME_EDGE"||SRTYPE!="SYNC") $error();
                first=INIT; second=INIT;
            end
            always @(posedge C) begin
                if(R) begin first<=0;second<=0;end
                else if(S) begin first<=1;second<=1;end
                else if(CE) begin first<=D1;second<=D2;end
            end
            assign Q=C?first:second;
        endmodule"#
        }
        "IDDR" => {
            r#"module ddr_in #(parameter DDR_CLK_EDGE="OPPOSITE_EDGE",parameter INIT_Q1=0,parameter INIT_Q2=0,parameter SRTYPE="SYNC")
            (output reg Q1,Q2,input C,CE,D,R,S);
            reg rising,falling;
            initial begin
                if(DDR_CLK_EDGE!="SAME_EDGE_PIPELINED"||SRTYPE!="SYNC") $error();
                Q1=INIT_Q1; rising=INIT_Q1; Q2=INIT_Q2; falling=INIT_Q2;
            end
            always @(negedge C) if(R) falling<=0;else if(S) falling<=1;else if(CE) falling<=D;
            always @(posedge C) begin
                if(R) begin rising<=0; Q1<=0; Q2<=0;end
                else if(S) begin rising<=1; Q1<=1; Q2<=1;end
                else if(CE) begin Q1<=rising; Q2<=falling; rising<=D;end
            end
        endmodule"#
        }
        "IDELAYE2" => {
            r#"module input_delay #(parameter REFCLK_FREQUENCY=200,parameter DELAY_SRC="IDATAIN",
                parameter HIGH_PERFORMANCE_MODE="FALSE",parameter IDELAY_TYPE="FIXED",parameter SIGNAL_PATTERN="DATA",
                parameter IDELAY_VALUE=0,parameter PIPE_SEL="FALSE")
                (input C,LD,IDATAIN,CE,INC,CINVCTRL,DATAIN,LDPIPEEN,REGRST,input [4:0] CNTVALUEIN,
                 output DATAOUT,output reg [4:0] CNTVALUEOUT);
            initial begin
                if(IDELAY_TYPE!="VAR_LOAD"||PIPE_SEL!="FALSE"||REFCLK_FREQUENCY!=200||DELAY_SRC!="IDATAIN") $error();
                CNTVALUEOUT=IDELAY_VALUE;
            end
            always @(posedge C) if(LD) CNTVALUEOUT<=CNTVALUEIN;
                else if(CE) CNTVALUEOUT<=INC?CNTVALUEOUT+1:CNTVALUEOUT-1;
            assign DATAOUT=IDATAIN;
        endmodule"#
        }
        "OSERDESE2" => {
            r#"module serializer #(parameter DATA_RATE_OQ="DDR",parameter DATA_RATE_TQ="SDR",
                parameter DATA_WIDTH=8,parameter SERDES_MODE="MASTER",parameter TRISTATE_WIDTH=1)
                (input OCE,TCE,CLK,CLKDIV,D1,D2,D3,D4,D5,D6,D7,D8,RST,TBYTEIN,T1,T2,T3,T4,
                output OQ,OFB,TFB,TQ);
            initial if(DATA_WIDTH!=8||SERDES_MODE!="MASTER"||DATA_RATE_OQ!="DDR"||DATA_RATE_TQ!="SDR"||TRISTATE_WIDTH!=1) $error();
            reg [7:0] parallel,shift;
            reg phase,previous,drive;
            initial begin parallel=0;shift=0;phase=0;previous=0;drive=0;end
            always @(posedge CLKDIV) begin
                if(RST) begin parallel<=0;phase<=0;drive<=0;end
                else begin
                    phase<=~phase;
                    if(OCE) parallel<={D1,D2,D3,D4,D5,D6,D7,D8};
                    if(TCE) drive<=T1;
                end
            end
            always @(posedge CLK or negedge CLK) begin
                if(RST) begin previous<=0;shift<=0;end
                else if(OCE) begin
                    shift<=phase!=previous?parallel:{shift[6:0],1'b0};
                    previous<=phase;
                end
            end
            assign OQ=shift[7]; assign OFB=shift[7]; assign TQ=drive; assign TFB=drive;
        endmodule"#
        }
        "ISERDESE2" => {
            r#"module deserializer #(parameter SERDES_MODE="MASTER",parameter DATA_RATE="DDR",
                parameter DATA_WIDTH=8,parameter INTERFACE_TYPE="NETWORKING",parameter NUM_CE=1,parameter IOBDELAY="NONE",
                parameter INIT_Q1=0,parameter INIT_Q2=0,parameter INIT_Q3=0,parameter INIT_Q4=0,
                parameter SRVAL_Q1=0,parameter SRVAL_Q2=0,parameter SRVAL_Q3=0,parameter SRVAL_Q4=0,
                parameter DYN_CLK_INV_EN="FALSE",parameter DYN_CLKDIV_INV_EN="FALSE",parameter OFB_USED="FALSE")
                (input BITSLIP,CE1,CLK,CLKB,CLKDIV,CLKDIVP,D,DDLY,DYNCLKDIVSEL,DYNCLKSEL,OCLK,OCLKB,RST,
                 output O,Q1,Q2,Q3,Q4,Q5,Q6,Q7,Q8);
            initial if(DATA_WIDTH!=8||DATA_RATE!="DDR"||SERDES_MODE!="MASTER"||INTERFACE_TYPE!="NETWORKING"||NUM_CE!=1||OFB_USED!="FALSE"||DYN_CLK_INV_EN!="FALSE"||DYN_CLKDIV_INV_EN!="FALSE") $error();
            wire selected=IOBDELAY=="BOTH"?DDLY:D;
            reg [7:0] seq,parallel;
            initial begin seq=0;parallel={4'd0,INIT_Q4,INIT_Q3,INIT_Q2,INIT_Q1};end
            always @(posedge CLK or negedge CLK) if(RST) seq<=0;else if(CE1) seq<={seq[6:0],selected};
            always @(posedge CLKDIV) if(RST) parallel<={4'd0,SRVAL_Q4,SRVAL_Q3,SRVAL_Q2,SRVAL_Q1};
                else parallel<=BITSLIP?{seq[0],seq[7:1]}:seq;
            assign {Q8,Q7,Q6,Q5,Q4,Q3,Q2,Q1}=parallel; assign O=selected;
        endmodule"#
        }
        _ => return Err(format!("missing module {name}")),
    };
    cell_definition(text)
}

pub(crate) fn port(kind: &str, name: String, width: usize) -> Decl {
    let packed = (width > 1).then(|| (Expr::Id((width - 1).to_string()), Expr::Id("0".into())));
    Decl {
        signed: false,
        inherit_sign: false,
        kind: kind.into(),
        name,
        packed,
        rows: None,
        inner: None,
        init: None,
    }
}

// Top-level tri-state pads have an external sample and independent output
// enable. No claim is made about analogue contention between two drivers.
pub fn pads(m: &mut Module) -> Res<()> {
    let mut add = vec![];
    for pad in &mut m.names {
        if pad.kind != "inout" {
            continue;
        }
        let id = &pad.name;
        let mut count = 0;
        for action in &mut m.body {
            let Action::Assign(Expr::Id(target), expr, false) = action else {
                continue;
            };
            if target != id {
                continue;
            }
            let Expr::Choice(enable, left, right) = expr else {
                return Err("expected a tri-state assignment".into());
            };
            let z = |e: &Expr| {
                let Expr::Id(v) = e else {
                    return false;
                };
                let Some((_, literal)) = v.split_once('\'') else {
                    return false;
                };
                let lower = literal.to_ascii_lowercase().replace('_', "");
                if lower == "z" {
                    return true;
                }
                lower
                    .strip_prefix(['h', 'b', 'o'])
                    .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b == b'z'))
            };
            let (cond, data) = match (z(left), z(right)) {
                (false, true) => ((**enable).clone(), (**left).clone()),
                (true, false) => (Expr::Unary("!".into(), enable.clone()), (**right).clone()),
                _ => return Err("expected exactly one high impedance arm".into()),
            };
            let mut ext = pad.clone();
            ext.kind = "input".into();
            ext.name = format!("{id}$external");
            let oe = format!("{id}$oe");
            *expr = Expr::Choice(
                Box::new(Expr::Id(oe.clone())),
                Box::new(data),
                Box::new(Expr::Id(ext.name.clone())),
            );
            let mut drive = port("output", oe, 1);
            drive.init = Some(Expr::Unary(
                "!".into(),
                Box::new(Expr::Unary("!".into(), Box::new(cond))),
            ));
            add.extend([ext, drive]);
            count += 1;
        }
        if count != 1 {
            return Err(format!("unresolved bi-directional drivers on {id}"));
        }
        pad.kind = "output".into();
    }
    m.names.extend(add);
    Ok(())
}

// MIG is an external interface, never a source of assumed proof results.
pub fn mig_boundary(lib: &mut Library, top: &str, f: &Logic) -> Res<usize> {
    let mut m = lib.remove(top).ok_or("missing wrapper")?;
    let param = |n: &str| static_value(lib, &m, f, &Expr::Id(n.into()));
    let (dq, aw, dw, id) = (
        param("DDRWIDTH")?,
        param("RAMABITS")?,
        param("AXIWIDTH")?,
        param("AXIDWIDTH")?,
    );
    if dq == 0 || dq % 8 != 0 || dw != dq * 8 || aw == 0 || id == 0 {
        return Err("invalid DDR/AXI parameters".into());
    }
    let mut expect = BTreeMap::<String, (&str, usize)>::new();
    let mut pins = |kind, width, names: &str| {
        for n in names.split_whitespace() {
            expect.insert(n.into(), (kind, width));
        }
    };
    pins("inout", dq, "ddr3_dq");
    pins("inout", dq / 8, "ddr3_dqs_p ddr3_dqs_n");
    pins("out", dq / 8, "ddr3_dm");
    pins("out", 14, "ddr3_addr");
    pins("out", 3, "ddr3_ba");
    pins("out", 12, "device_temp");
    pins("out",1,"ddr3_ck_p ddr3_ck_n ddr3_reset_n ddr3_cke ddr3_cs_n ddr3_ras_n ddr3_cas_n ddr3_we_n ddr3_odt ui_clk ui_clk_sync_rst mmcm_locked init_calib_complete app_sr_active app_ref_ack app_zq_ack s_axi_awready s_axi_wready s_axi_bvalid s_axi_arready s_axi_rlast s_axi_rvalid");
    pins("out", id, "s_axi_bid s_axi_rid");
    pins("out", dw, "s_axi_rdata");
    pins("out", 2, "s_axi_bresp s_axi_rresp");
    pins("in",1,"sys_clk_i clk_ref_i sys_rst aresetn app_sr_req app_ref_req app_zq_req s_axi_awlock s_axi_awvalid s_axi_wlast s_axi_wvalid s_axi_bready s_axi_arlock s_axi_arvalid s_axi_rready");
    pins("in", id, "s_axi_awid s_axi_arid");
    pins("in", aw, "s_axi_awaddr s_axi_araddr");
    pins("in", 8, "s_axi_awlen s_axi_arlen");
    pins(
        "in",
        3,
        "s_axi_awsize s_axi_arsize s_axi_awprot s_axi_arprot",
    );
    pins("in", 2, "s_axi_awburst s_axi_arburst");
    pins(
        "in",
        4,
        "s_axi_awcache s_axi_arcache s_axi_awqos s_axi_arqos",
    );
    pins("in", dw, "s_axi_wdata");
    pins("in", dw / 8, "s_axi_wstrb");
    let k = m
        .body
        .iter()
        .position(|v| matches!(v,Action::Instance(t,..) if t=="mig_axis"))
        .ok_or("MIG instance not found")?;
    let Action::Instance(_, _, overrides, connections) = m.body.remove(k) else {
        unreachable!()
    };
    if !overrides.is_empty() {
        return Err("unexpected MIG parameters".into());
    }
    let count = expect.len();
    let mut driven = BTreeSet::new();
    for (pin, actual) in connections {
        let (direction, w) = expect
            .remove(&pin)
            .ok_or_else(|| format!("unknown or duplicate MIG pin {pin}"))?;
        let Expr::Id(net) = &actual else {
            return Err(format!("expected direct connection at {pin}"));
        };
        if let Some(d) = m.names.iter().find(|d| d.name == *net) {
            let width = match &d.packed {
                Some((a, b)) => {
                    static_value(lib, &m, f, a)?.abs_diff(static_value(lib, &m, f, b)?) + 1
                }
                None => 1,
            };
            if w != width
                || (direction == "inout") != (d.kind == "inout")
                || (direction == "out" && d.kind == "input")
            {
                return Err(format!("MIG {pin}: direction or width mismatch on {net}"));
            }
        } else if direction != "in" || w != 1 || !matches!(net.as_str(), "1'b0" | "1'b1") {
            return Err(format!("unbound {pin}"));
        }
        let endpoint = format!("$mig_{pin}");
        match direction {
            "in" => {
                let mut d = port("output", endpoint, w);
                d.init = Some(actual);
                m.names.push(d);
            }
            "out" => {
                if !driven.insert(net.clone()) {
                    return Err(format!("shorted MIG output {net}"));
                }
                m.names.push(port("input", endpoint.clone(), w));
                m.body
                    .push(Action::Assign(actual, Expr::Id(endpoint), false));
            }
            _ => {
                m.names.iter_mut().find(|d| d.name == *net).unwrap().kind = "input".into();
            }
        }
    }
    if !expect.is_empty() {
        return Err(format!("missing MIG pins {:?}", expect.keys()));
    }
    lib.insert(top.into(), m);
    Ok(count)
}

"""Directed Icarus checks for each RTL repair, with independent arithmetic oracles."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import tempfile

from test_repaired_sources import DATA, ROOT, digest, rows, write

# Each bench is run in isolation. A check compares all bits including X and Z.
CLOCK = """
    reg clk = 0;
    task tick;
        begin
            #1 clk = 1;
            #1 clk = 0;
            #1;
        end
    endtask
"""
GCD = """
    reg rst, go;
    reg [3:0] a, b, c;
    wire [3:0] value;
    wire done;
    DUT
    function integer gcd(input integer x, y);
        integer z;
        begin
            while (y != 0) begin
                z = x % y;
                x = y;
                y = z;
            end
            gcd = x;
        end
    endfunction
    initial begin
        rst = 1;
        go = 0;
        tick;
        rst = 0;
        for (i = 0; i < LIMIT; i = i+1) begin
            {c,b,a} = i;
            go = 1;
            tick;
            go = 0;
            for (j = 0; j < 96 && done !== 1; j = j+1) tick;
            check(done && value == gcd(gcd(a,b),c));
            tick;
            check(!done);
        end
    end
"""
GRAY = """
    reg [5:0] binary_in;
    wire [5:0] gray_out;
    binary_to_gray dut(.*);
    initial for (i = 0; i < 64; i = i+1) begin
        binary_in = i;
        #1;
        check(gray_out == (i ^ (i >> 1)));
    end
"""
HAMMING = """
    reg [3:0] data_in;
    wire [7:0] data_out;
    hamming_tx dut(.*);
    initial for (i = 0; i < 16; i = i+1) begin
        data_in = i;
        #1;
        check({data_out[7:5],data_out[3]} == i && !data_out[0] &&
              !(^(data_out & 8'haa)) && !(^(data_out & 8'hcc)) && !(^(data_out & 8'hf0)));
    end
"""
DIVIDE = """
    reg rst, start;
    reg [5:0] dividend, divisor;
    wire [5:0] quotient, remainder;
    wire valid;
    restoring_division dut(.*);
    initial begin
        rst = 0;
        start = 0;
        tick;
        rst = 1;
        for (i = 1; i < 4096; i = i+1) if (i % 64 != 0) begin
            {dividend, divisor} = i;
            start = 1;
            tick;
            start = 0;
            for (j = 0; j < 10 && valid !== 1; j = j+1) tick;
            check(valid && quotient == dividend/divisor && remainder == dividend%divisor);
        end
    end
"""
BOOTH = """
    reg signed [7:0] A, B;
    reg rst, start;
    wire signed [15:0] result;
    wire done;
    signed_sequential_booth_multiplier dut(.*);
    initial begin
        rst = 1;
        start = 0;
        tick;
        rst = 0;
        for (i = 0; i < 65536; i = i+1) begin
            {A,B} = i;
            start = 1;
            tick;
            start = 0;
            for (j = 0; j < 16 && done !== 1; j = j+1) tick;
            check(done && result == A*B);
            tick;
        end
    end
"""
MAXIMUM = """
    reg rst_ni;
    reg [63:0] values_i;
    reg [7:0] valid_i;
    wire [7:0] max_value_o;
    wire [2:0] max_idx_o;
    wire max_valid_o;
    prim_max_find dut(.clk_i(clk), .*);
    integer best;
    initial begin
        rst_ni = 0;
        tick;
        rst_ni = 1;
        for (i = 0; i < 512; i = i+1) begin
            values_i = i < 256 ? 64'hfe0304ff05060708 : {8{8'h77}};
            valid_i = i;
            best = -1;
            for (j = 0; j < 8; j = j+1)
                if (valid_i[j] && (best < 0 || values_i[j*8+:8] > values_i[best*8+:8]))
                    best = j;
            repeat (4) tick;
            check(max_valid_o == (best >= 0));
            if (best >= 0) check(max_idx_o == best && max_value_o == values_i[best*8+:8]);
        end
    end
"""
MATRIX = """
    reg srst, valid_in;
    wire valid_out;
    reg [47:0] matrix_a, matrix_b;
    wire [71:0] matrix_c;
    reg [71:0] expected [0:19];
    integer k, p, total;
    matrix_multiplier #(.ROW_A(2), .COL_A(3), .ROW_B(3), .COL_B(2),
                        .OUTPUT_DATA_WIDTH(18)) dut(PORTS);
    initial begin
        srst = 1;
        valid_in = 0;
        tick;
        srst = 0;
        for (i = 0; i < 20; i = i+1) begin
            valid_in = i % 4 != 1;
            matrix_a = 48'hffeeddccbbaa - i*513;
            matrix_b = 48'hf1023319faff + i*9593;
            for (p = 0; p < 4; p = p+1) begin
                total = 0;
                for (k = 0; k < 3; k = k+1)
                    total = total + matrix_a[8*((p/2)*3+k)+:8]*matrix_b[8*(2*k+p%2)+:8];
                expected[i][18*p+:18] = total;
            end
            tick;
            CHECK_RESULT
        end
    end
"""
ALLOCATOR = """
    reg reset, acquire_en, release_en;
    reg [1:0] release_addr;
    wire [1:0] acquire_addr;
    wire empty, full;
    cvdp_copilot_mem_allocator dut(.*);
    initial begin
        reset = 1;
        acquire_en = 0;
        release_en = 0;
        tick;
        check(empty && !full);
        reset = 0;
        acquire_en = 1;
        for (i = 0; i < 4; i = i+1) begin
            tick;
            check(acquire_addr == i && full == (i == 3) && !empty);
        end
        acquire_en = 0;
        release_en = 1;
        release_addr = 2;
        tick;
        check(!empty && !full);
        release_en = 0;
        acquire_en = 1;
        tick;
        check(full && acquire_addr == 2);
    end
"""
BORDER = """
    reg resetn, m_axis_tready;
    wire s_axis_tready, m_axis_tvalid, m_axis_tlast, m_axis_tuser;
    wire [15:0] m_axis_tdata;
    integer n, in_count, row, col;
    wire inner = row > 0 && row < 3 && col > 0 && col < 4;
    axis_image_border_gen #(.IMG_WIDTH(3), .IMG_HEIGHT(2)) dut(
        .s_axis_tdata(in_count[15:0]), .s_axis_tvalid(in_count < 6),
        .s_axis_tuser(in_count == 0), .s_axis_tlast(in_count % 3 == 2), .*);
    initial begin
        resetn = 0;
        in_count = 0;
        n = 0;
        tick;
        resetn = 1;
        for (i = 0; i < 50; i = i+1) begin
            m_axis_tready = i % 3 != 0;
            row = n/5;
            col = n%5;
            #1;
            if (m_axis_tvalid) begin
                check(m_axis_tlast == (col == 4) && m_axis_tuser == (n == 0));
                check(m_axis_tdata == (inner ? in_count : 65535));
                if (m_axis_tready) n = n+1;
            end
            j = s_axis_tready && in_count < 6;
            tick;
            in_count = in_count+j;
        end
        check(n == 20 && in_count == 6);
    end
"""
HEBB = """
    reg rst, start;
    wire signed [3:0] w1, w2, bias;
    wire [3:0] present_state;
    hebb_gates dut(.clk(clk), .rst(rst), .start(start), .a(4'sd1), .b(-4'sd1),
                   .gate_select(2'd0), .w1(w1), .w2(w2), .bias(bias), .present_state(present_state));
    initial begin
        rst = 0;
        start = 0;
        tick;
        rst = 1;
        for (i = 0; i < 2; i = i+1) begin
            start = 1;
            tick;
            start = 0;
            for (j = 0; j < 40 && present_state !== 10; j = j+1) tick;
            check(present_state == 10);
            repeat (3) tick;
            check(w1 == -2 && w2 == 2 && bias == -2);
        end
    end
"""
PERCEPTRON = """
    reg rst_n;
    wire signed [3:0] percep_w1, percep_w2, percep_bias, y;
    wire [3:0] present_addr;
    wire [2:0] input_index;
    wire stop;
    perceptron_gates dut(.clk(clk), .rst_n(rst_n), .learning_rate(1'b1),
        .gate_select(2'd0), .threshold(4'd0), .x1(4'sd1), .x2(-4'sd1),
        .percep_w1(percep_w1), .percep_w2(percep_w2), .percep_bias(percep_bias),
        .present_addr(present_addr), .input_index(input_index), .stop(stop), .y(y));
    initial begin
        rst_n = 0;
        tick;
        rst_n = 1;
        for (i = 0; i < 6; i = i+1) begin
            check(present_addr == i && input_index == 0 && !stop);
            tick;
            if (i == 1) check(y == 0);
        end
        check(input_index == 1 && present_addr == 1);
        check((percep_w1 == 1 || percep_w1 == -1) &&
              percep_w2 == -percep_w1 && percep_bias == percep_w1);
    end
"""
FIFO = """
    reg w_rst, r_rst, w_inc, r_inc;
    reg [7:0] w_data;
    wire [7:0] r_data;
    wire w_full, r_empty;
    fifo_async dut(.w_clk(clk), .r_clk(clk), .*);
    initial begin
        w_rst = 1;
        r_rst = 1;
        w_inc = 0;
        r_inc = 0;
        tick;
        w_rst = 0;
        r_rst = 0;
        for (j = 0; j < 2; j = j+1) begin
            w_inc = 1;
            for (i = 0; i < 16; i = i+1) begin
                w_data = i+16*j;
                check(!w_full);
                tick;
            end
            check(w_full);
            tick;
            w_inc = 0;
            r_inc = 1;
            for (i = 0; i < 16; i = i+1) begin
                check(!r_empty && r_data == i+16*j);
                tick;
            end
            check(r_empty);
            r_inc = 0;
        end
    end
"""
SKID = """
    reg rst, valid_i, ready_i;
    reg [3:0] data_i;
    wire ready_o, valid_o;
    wire [3:0] data_o;
    integer tx, rx;
    pipelined_skid_buffer dut(.clock(clk), .*);
    initial begin
        rst = 1;
        tx = 0;
        rx = 0;
        tick;
        rst = 0;
        for (i = 0; i < 200; i = i+1) begin
            valid_i = tx < 80;
            data_i = tx;
            ready_i = i % 5 >= 2;
            #1;
            if (valid_i && ready_o) tx = tx+1;
            if (valid_o && ready_i) begin
                check(data_o == rx%16);
                rx = rx+1;
            end
            tick;
        end
        check(tx == 80 && rx == 80);
    end
"""
QAM = """
    reg [17:0] I, Q;
    wire [15:0] bits;
    wire error_flag;
    qam16_demapper_interpolated dut(.*);
    integer a, b, c, d;
    initial begin
        for (i = 0; i < 256; i = i+1) begin
            a = 2*(i%4)-3;
            b = 2*((i>>2)%4)-3;
            c = 2*((i>>4)%4)-3;
            d = 2*((i>>6)%4)-3;
            I = {d[2:0],3'b0,c[2:0],b[2:0],3'b0,a[2:0]};
            I[3+:3] = (a+b)/2;
            I[12+:3] = (c+d)/2;
            Q = I;
            #1;
            check(!error_flag && bits == {i[7:6],i[7:6],i[5:4],i[5:4],
                                          i[3:2],i[3:2],i[1:0],i[1:0]});
            Q[12+:3] = c+d < 0 ? 3 : -3;
            #1;
            check(error_flag);
        end
    end
"""
GF = """
    reg [31:0] a, b;
    wire [7:0] result;
    wire error_flag, valid_result;
    gf_mac dut(.*);
    initial for (i = 0; i < 256; i = i+1) begin
        a = {8'h42,8'h53,8'h78,i[7:0]};
        b = 32'h01010101;
        #1;
        check(valid_result && !error_flag && result == (8'h42 ^ 8'h53 ^ 8'h78 ^ i));
    end
"""
AXIS = """
    reg rst, i_block_fifo_rdy, i_axi_ready;
    reg [24:0] i_block_fifo_data;
    wire o_block_fifo_act, o_block_fifo_stb, o_axi_valid, o_axi_last;
    wire [23:0] o_axi_data;
    wire [3:0] o_axi_user;
    ping_pong_fifo_2_axi_stream dut(.i_axi_clk(clk), .i_block_fifo_size(24'd1),
                                    .i_axi_user(4'h9), .*);
    initial begin
        rst = 1;
        i_axi_ready = 0;
        i_block_fifo_rdy = 1;
        tick;
        check(!o_axi_valid && !o_block_fifo_act && !o_block_fifo_stb);
        rst = 0;
        i_block_fifo_data = 25'h1abcdef;
        tick;
        i_block_fifo_data = 0;
        i_block_fifo_rdy = 0;
        repeat (4) begin
            tick;
            check(o_axi_valid && o_axi_last && o_axi_data == 24'habcdef && o_axi_user == 9);
        end
        i_axi_ready = 1;
        tick;
        check(!o_axi_valid);
    end
"""
ELEVATOR = """
    reg reset;
    reg [7:0] call_requests;
    wire [2:0] current_floor;
    wire door_open;
    elevator_control_system dut(.clk(clk), .reset(reset), .call_requests(call_requests),
        .emergency_stop(1'b0), .overload_detected(1'b0), .current_floor(current_floor), .door_open(door_open));
    initial begin
        reset = 1;
        call_requests = 0;
        tick;
        check(current_floor == 0);
        reset = 0;
        call_requests = 8'h20;
        tick;
        call_requests = 0;
        repeat (10) tick;
        check(current_floor == 5 && door_open);
    end
"""
CLOCKS = """
    reg clk_A, clk_B, rst_n;
    wire valid, A_faster_than_B;
    FindFasterClock dut(.*);
    initial for (i = 0; i < 2; i = i+1) begin
        clk_A = 0;
        clk_B = 0;
        rst_n = 1;
        #1 rst_n = 0;
        #1 rst_n = 1;
        for (j = 0; j < 32; j = j+1) begin
            #1;
            clk_A = i ? j[0] : j[2];
            clk_B = i ? j[2] : j[0];
        end
        #1;
        check(valid && A_faster_than_B == i);
    end
"""
BIST = """
    reg resetn;
    wire bist_done, bist_fail;
    cvdp_copilot_register_file_2R1W dut(.clk(clk), .resetn(resetn), .test_mode(1'b1),
        .din(32'd0), .wad1(5'd0), .rad1(5'd0), .rad2(5'd0), .wen1(1'b0),
        .ren1(1'b0), .ren2(1'b0), .bist_done(bist_done), .bist_fail(bist_fail));
    initial for (i = 0; i < 3; i = i+1) begin
        resetn = 0;
        tick;
        resetn = 1;
        repeat (33) tick;
        if (i == 1) dut.rf_mem[0] = ~dut.rf_mem[0];
        if (i == 2) dut.rf_mem[31] = ~dut.rf_mem[31];
        repeat (33) tick;
        check(bist_done && bist_fail == (i != 0));
    end
"""
MSHR = """
    reg reset, allocate_valid;
    reg [9:0] allocate_addr;
    wire allocate_ready, allocate_pending;
    wire [4:0] allocate_id;
    cache_mshr dut(.clk(clk), .reset(reset), .allocate_valid(allocate_valid),
        .allocate_ready(allocate_ready), .allocate_addr(allocate_addr), .allocate_rw(1'b0),
        .allocate_data('0), .allocate_id(allocate_id), .allocate_pending(allocate_pending),
        .finalize_valid(1'b0), .finalize_id(5'd0));
    initial begin
        reset = 1;
        allocate_valid = 0;
        tick;
        reset = 0;
        tick;
        allocate_valid = 1;
        for (i = 0; i < 32; i = i+1) begin
            allocate_addr = i;
            check(allocate_ready);
            tick;
            check(allocate_id == i && !allocate_pending);
        end
        check(!allocate_ready);
    end
"""


AXI = """
    reg reset_in, axi_awvalid_i, axi_wvalid_i, axi_bready_i, axi_arvalid_i, axi_rready_i;
    wire axi_awready_o, axi_wready_o, axi_bvalid_o, axi_arready_o, axi_rvalid_o, axi_rlast_o;
    wire [1:0] axi_bresp_o, axi_rresp_o;
    wire [31:0] axi_rdata_o;
    wire [63:0] result_o;
    reg [31:0] axi_wdata_i;
    reg [7:0] axi_awlen_i, axi_arlen_i;
    reg axi_wlast_i;
    integer count;
    axi_alu dut(.axi_clk_in(clk), .fast_clk_in(clk), .axi_awaddr_i(32'd0),
        .axi_awsize_i(3'd2), .axi_awburst_i(2'd1), .axi_wstrb_i(4'hf), .axi_araddr_i(32'd0),
        .axi_arsize_i(3'd2), .axi_arburst_i(2'd1), .*);
    initial begin
        reset_in = 1;
        axi_awvalid_i = 0;
        axi_wvalid_i = 0;
        axi_bready_i = 0;
        axi_arvalid_i = 0;
        axi_rready_i = 0;
        tick;
        reset_in = 0;
        tick;
        for (i = 0; i < 2; i = i+1) begin
            axi_awlen_i = i;
            axi_arlen_i = i;
            axi_awvalid_i = 1;
            axi_wvalid_i = 1;
            count = 0;
            for (j = 0; j < 20 && (axi_awvalid_i || axi_wvalid_i); j = j+1) begin
                axi_wlast_i = count == i;
                axi_wdata_i = 32'ha1230bcd + i + count;
                #1;
                if (axi_awvalid_i && axi_awready_o) axi_awvalid_i <= 0;
                if (axi_wvalid_i && axi_wready_o) begin
                    count = count+1;
                    if (count > i) axi_wvalid_i <= 0;
                end
                clk = 1;
                #1 clk = 0;
                #1;
            end
            check(count == i+1 && !axi_awvalid_i);
            repeat (2) tick;
            check(axi_bvalid_o && axi_bresp_o == 0);
            axi_bready_i = 1;
            tick;
            axi_bready_i = 0;
            axi_arvalid_i = 1;
            for (j = 0; j < 16 && axi_arready_o !== 1; j = j+1) tick;
            check(axi_arready_o);
            tick;
            axi_arvalid_i = 0;
            for (count = 0; count <= i; count = count+1) begin
                for (j = 0; j < 16 && axi_rvalid_o !== 1; j = j+1) tick;
                repeat (2) begin
                    check(axi_rvalid_o && axi_rresp_o == 0 && axi_rlast_o == (count == i));
                    check(axi_rdata_o == 32'ha1230bcd + i + count);
                    tick;
                end
                axi_rready_i = 1;
                tick;
                axi_rready_i = 0;
            end
            check(!axi_rvalid_o);
        end
    end
"""
PLRU = """
    reg reset, access, hit;
    reg [1:0] way_select;
    wire [1:0] way_replace;
    pseudo_lru_tree_policy dut(.clock(clk), .index(5'd0), .*);
    initial begin
        reset = 1;
        access = 0;
        hit = 0;
        tick;
        reset = 0;
        access = 1;
        for (i = 0; i < 8; i = i+1) begin
            check(way_replace == {i[0],i[1]});
            tick;
        end
        hit = 1;
        way_select = 3;
        tick;
        check(way_replace < 2);
    end
"""
AVERAGE = """
    reg reset;
    reg [11:0] data_in;
    wire [11:0] data_out;
    integer sum;
    moving_average dut(.*);
    initial begin
        reset = 1;
        tick;
        reset = 0;
        for (i = 0; i < 48; i = i+1) begin
            data_in = (i*731)%4096;
            sum = 0;
            for (j = 0; j < 8 && j <= i; j = j+1)
                sum = sum + ((i-j)*731)%4096;
            tick;
            check(data_out == sum/8);
        end
    end
"""
SORT = """
    reg rst, start;
    reg [63:0] in_data;
    wire [63:0] out_data;
    wire done;
    sorting_engine dut(.*);
    initial begin
        rst = 1;
        start = 0;
        tick;
        rst = 0;
        start = 1;
        in_data = 64'h00ff412080551055;
        tick;
        start = 0;
        for (i = 0; i < 65 && done !== 1; i = i+1) tick;
        check(done && out_data == 64'hff80555541201000);
    end
"""
CHANGE = """
    reg reset;
    reg [7:0] data_in;
    wire word_change_pulse;
    Word_Change_Pulse dut(.clk(clk), .reset(reset), .data_in(data_in), .mask(8'h0f),
        .match_pattern(8'h00), .enable(1'b1), .latch_pattern(1'b0), .word_change_pulse(word_change_pulse));
    initial begin
        reset = 1;
        data_in = 0;
        tick;
        reset = 0;
        data_in = 8'h80;
        tick;
        check(!word_change_pulse);
        data_in = 8'h81;
        tick;
        check(word_change_pulse);
        tick;
        check(!word_change_pulse);
    end
"""


# Short benches target the modified path, including submodules with independent interfaces.
ENCODE = """
    reg rst;
    wire [65:0] data;
    encoder_64b66b dut(clk,rst,64'h0123456789abcdef,8'd0,data);
    initial begin
        rst = 1;
        tick;
        rst = 0;
        tick;
        check(data == {2'b01,64'h0123456789abcdef});
    end
"""
APB = """
    reg presetn, pwrite, penable;
    reg [9:0] paddr;
    reg [7:0] pwdata;
    wire pready, pslverr;
    wire [7:0] prdata, sram_rdata, sram_wdata;
    wire [9:0] sram_addr;
    wire sram_we;
    apb_dsp_unit dut(.pclk(clk), .pselx(1'b1), .sram_valid(1'b1), .*);
    initial begin
        paddr = 4;
        pwdata = 8'hb3;
        presetn = 0;
        pwrite = 1;
        penable = 0;
        tick;
        presetn = 1;
        tick;
        penable = 1;
        tick;
        check(pready && !pslverr);
        pwrite = 0;
        penable = 0;
        tick;
        penable = 1;
        tick;
        check(pready && !pslverr && prdata == 8'hb3);
        SRAM_CHECK
    end
"""
CA = """
    reg reset;
    wire [15:0] CA_out;
    reg [15:0] expected;
    pseudoRandGenerator_ca dut(clk,reset,16'h37ab,CA_out);
    initial begin
        reset = 1;
        expected = 16'h37ab;
        tick;
        reset = 0;
        for (i = 0; i < 32; i = i+1) begin
            expected = {expected[14:0],expected[15]} ^ {expected[0],expected[15:1]} ^ (expected & 16'h5556);
            tick;
            check(CA_out == expected);
        end
    end
"""
DOT = """
    reg rst, start;
    wire [31:0] data;
    wire valid, error;
    dot_product dut(clk,rst,start,8'd1,32'h00020003,1'b1,32'd4,1'b1,1'b1,1'b0,data,valid,error);
    initial begin
        rst = 1;
        start = 0;
        tick;
        rst = 0;
        start = 1;
        tick;
        start = 0;
        repeat (2) tick;
        check(valid && !error && data == 32'h0008000c);
    end
"""
PIPE = """
    reg rst_n, start;
    wire [17:0] dv_out;
    wire valid;
    reg [17:0] numerator, denominator;
    divider dut(clk,rst_n,start,numerator,denominator,dv_out,valid);
    initial begin
        rst_n = 0;
        start = 0;
        tick;
        rst_n = 1;
        for (i = 0; i < 16; i = i+1) begin
            start = i < 3;
            numerator = (i == 0) ? 128 : (i == 1) ? 512 : 16;
            denominator = (i == 0) ? 256 : (i == 1) ? 512 : 64;
            tick;
            check(valid == (i >= 12 && i <= 14));
            if (valid) begin
                j = (i == 12) ? 256 : (i == 13) ? 512 : 128;
                check(dv_out >= j-1 && dv_out <= j+1);
            end
        end
    end
"""
TARGET = """
    reg [1:0] gate_select;
    reg signed [3:0] x1, x2;
    wire signed [3:0] target;
    gate_target dut(.*);
    initial for (i = 0; i < 16; i = i+1) begin
        gate_select = i>>2;
        x1 = i%2;
        x2 = (i/2)%2;
        #1;
        check(target == (((gate_select[0] ? (x1 || x2) : (x1 && x2)) ^ gate_select[1]) ? 1 : -1));
    end
"""
TUPLE = """
    reg [1:0] gate_select;
    wire [3:0] a,b,c,d;
    gate_target dut(gate_select,a,b,c,d);
    initial for (i = 0; i < 4; i = i+1) begin
        gate_select = i;
        #1;
        check({a,b,c,d} == (i == 1 || i == 2 ? 16'h111f : 16'h1fff));
    end
"""
TAG = """
    reg rst, write_enable;
    wire [8:0] data_0_out, data_1_out;
    wire ram_t0_we, ram_t1_we;
    wire [7:0] ram_t0_addr, ram_t1_addr;
    tag_controller dut(.read_addr_0(8'd7), .read_addr_1(8'd2), .write_addr(9'd7),
        .ram_t0_data(8'hcd), .ram_t1_data(8'hab), .*);
    initial begin
        rst = 1;
        write_enable = 0;
        tick;
        check(!ram_t0_we && !ram_t1_we && data_0_out == 0 && data_1_out == 0);
        rst = 0;
        write_enable = 1;
        tick;
        write_enable = 0;
        tick;
        check(ram_t0_addr == 7 && ram_t1_addr == 2 && data_0_out == 9'h1cd && data_1_out == 9'hab);
    end
"""
IRQ = """
    reg rst_n;
    reg [3:0] interrupt_requests;
    wire [3:0] interrupt_service;
    wire cpu_interrupt;
    CONTROLLER
    initial begin
        rst_n = 0;
        interrupt_requests = 0;
        tick;
        rst_n = 1;
        interrupt_requests = 4;
        for (i = 0; i < 10 && cpu_interrupt !== 1; i = i+1) tick;
        check(cpu_interrupt && interrupt_service == 4);
    end
"""
PRIORITY = """
    reg rst_n;
    reg [9:0] interrupt_requests;
    wire interrupt_valid;
    wire [3:0] interrupt_id;
    interrupt_controller dut(.interrupt_ack(1'b0), .interrupt_trig(1'b1), .interrupt_mask(10'd0),
        .priority_override(4'd0), .override_interrupt_id(4'd0), .priority_override_en(1'b0),
        .reset_interrupts(1'b0), .clk(clk), .rst_n(rst_n), .interrupt_requests(interrupt_requests),
        .interrupt_valid(interrupt_valid), .interrupt_id(interrupt_id));
    initial begin
        rst_n = 0;
        interrupt_requests = 0;
        tick;
        rst_n = 1;
        interrupt_requests = 10'h080;
        for (i = 0; i < 12 && interrupt_valid !== 1; i = i+1) tick;
        check(interrupt_valid && interrupt_id == 7);
    end
"""
IR = """
    reg rst, signal_in;
    reg [11:0] frame;
    wire [11:0] received;
    wire valid;
    ir_receiver dut(.clk_in(clk), .reset_in(rst), .ir_signal_in(signal_in), .VALID_PIN(valid), DATA_PINS);
    initial begin
        rst = 1;
        signal_in = 0;
        tick;
        rst = 0;
        for (i = 0; i < 80; i = i+1) begin
            signal_in = i%7 == 2;
            tick;
            check(!valid);
        end
        rst = 1;
        signal_in = 0;
        tick;
        rst = 0;
        tick;
        frame = 12'h103;
        signal_in = 1;
        repeat (240/SCALE) tick;
        for (i = 0; i < 12; i = i+1) begin
            signal_in = 0;
            repeat (60/SCALE) tick;
            signal_in = 1;
            repeat ((frame[i] ? 120 : 60)/SCALE) tick;
        end
        signal_in = 0;
        for (i = 0; i < 16 && valid !== 1; i = i+1) tick;
        check(valid && received == EXPECTED);
        tick;
        check(!valid);
    end
"""
CHARACTERS = """
    reg reset;
    wire [31:0] data;
    password_generator dut(clk,reset,data);
    initial begin
        reset = 1;
        tick;
        reset = 0;
        tick;
        check(data == 32'h61616161);
        tick;
        check(data == 32'h45444342);
    end
"""
TAPS = """
    reg rst;
    wire [15:0] a,b;
    cvdp_prbs_gen dut(clk,rst,16'h5315,a);
    cvdp_prbs_gen #(.CHECK_MODE(1)) other(clk,rst,16'h5315,b);
    initial begin
        rst = 1;
        tick;
        rst = 0;
        repeat (64) begin
            tick;
            check((a ^ b) == 16'h5315);
        end
    end
"""
BAUD = """
    reg reset_neg, enable;
    wire baud_pulse;
    baud_rate_generator #(.CLOCK_FREQ(1600), .BAUD_RATE(100)) dut(clk,reset_neg,enable,baud_pulse);
    initial begin
        reset_neg = 0;
        enable = 1;
        tick;
        reset_neg = 1;
        for (i = 1; i <= 48; i = i+1) begin
            tick;
            check(baud_pulse == (i%16 == 0));
        end
        enable = 0;
        tick;
        check(!baud_pulse);
    end
"""
STREAM = """
    reg rst_n, i_valid;
    reg [255:0] in_data;
    wire [15:0] out_data;
    deinter_block dut(.*);
    initial begin
        rst_n = 0;
        i_valid = 0;
        tick;
        rst_n = 1;
        for (j = 0; j < 2; j = j+1) begin
            i_valid = 1;
            for (i = 1; i <= 4; i = i+1) begin
                in_data = {16{i[15:0]}};
                tick;
            end
            i_valid = 0;
            repeat (6) tick;
            for (i = 0; i < 64; i = i+1) begin
                tick;
                check(out_data == 1 + i/16);
            end
        end
    end
"""
SDRAM = """
    reg reset, read, write;
    wire [15:0] sdram_dq, data_out, dq_out;
    assign sdram_dq = read ? 16'h35fa : 16'hzzzz;
    sdram_controller dut(.clk(clk), .reset(reset), .addr(24'd0), .data_in(16'h58c3),
        .data_out(data_out), .read(read), .write(write), .sdram_dq(sdram_dq), .dq_out(dq_out));
    initial begin
        reset = 1;
        read = 0;
        write = 0;
        tick;
        reset = 0;
        repeat (12) tick;
        write = 1;
        repeat (2) tick;
        check(sdram_dq == 16'h58c3 && dq_out == 16'h58c3);
        write = 0;
        tick;
        read = 1;
        repeat (3) tick;
        check(data_out == 16'h35fa);
    end
"""
SERIAL = """
    reg reset_n;
    reg [2:0] sel;
    wire [63:0] data_out;
    wire done;
    reg [63:0] data_in;
    sync_serial_communication_top dut(.*);
    initial for (i = 1; i <= 4; i = i+1) begin
        data_in = 64'h752a0871eff34516;
        reset_n = 0;
        sel = i;
        tick;
        reset_n = 1;
        for (j = 0; j < 160 && done !== 1; j = j+1) tick;
        check(done && data_out == (data_in & (64'hffffffffffffffff >> (64-(4<<i)))));
    end
"""
TIMER = """
    reg reset, axi_write_en;
    reg [3:0] axi_addr;
    reg [31:0] axi_wdata;
    wire interrupt;
    ttc_counter_lite dut(.clk(clk), .reset(reset), .axi_write_en(axi_write_en), .axi_read_en(1'b0),
                         .axi_addr(axi_addr), .axi_wdata(axi_wdata), .interrupt(interrupt));
    initial begin
        reset = 1;
        tick;
        reset = 0;
        axi_write_en = 1;
        axi_addr = 3;
        axi_wdata = 5;
        tick;
        axi_write_en = 0;
        tick;
        check(interrupt);
        axi_addr = 4;
        axi_write_en = 1;
        tick;
        check(!interrupt);
    end
"""
PRICE = """
    reg rst, item_button;
    reg [2:0] item_selected;
    wire [4:0] item_price;
    vending_machine dut(.clk(clk), .rst(rst), .item_button(item_button), .item_selected(item_selected),
                        .coin_input(4'd0), .cancel(1'b0), .item_price(item_price));
    initial for (i = 1; i <= 4; i = i+1) begin
        rst = 1;
        item_button = 0;
        tick;
        rst = 0;
        item_selected = i;
        item_button = 1;
        repeat (2) tick;
        check(item_price == 5*i);
    end
"""
BRIDGE = """
    reg rst_i;
    wire [31:0] hwdata;
    wishbone_to_ahb_bridge dut(.clk_i(clk), .rst_i(rst_i), .cyc_i(1'b1), .stb_i(1'b1), .we_i(1'b1),
        .sel_i(4'b0011), .addr_i(32'd0), .data_i(32'hfa4720bc), .hclk(clk), .hreset_n(rst_i),
        .hrdata(32'd0), .hresp(2'd0), .hready(1'b0), .hwdata(hwdata));
    initial begin
        rst_i = 0;
        tick;
        rst_i = 1;
        repeat (3) tick;
        check(hwdata == 32'h20bc);
    end
"""


def benches():
    tests = {47: FIFO, 58: CLOCKS, 72: GF, 128: BOOTH, 152: BIST, 164: SKID}
    tests.update({17: AXI, 18: AXI, 19: AXI, 21: AXI, 22: AXI, 35: PLRU, 36: PLRU,
                  129: AVERAGE, 165: SORT, 172: CHANGE, 173: CHANGE})
    for lo, hi, bench in [(1, 5, QAM), (7, 11, MSHR), (40, 46, ELEVATOR),
                          (48, 51, AXIS), (52, 56, CLOCKS)]:
        tests.update(dict.fromkeys(range(lo, hi + 1), bench))
    for lo, hi, bench in [(23, 24, BORDER), (26, 33, GRAY), (73, 79, HAMMING),
                          (81, 88, HEBB), (122, 127, ALLOCATOR), (134, 147, PERCEPTRON),
                          (149, 151, MAXIMUM), (153, 154, DIVIDE)]:
        tests.update(dict.fromkeys(range(lo, hi + 1), bench))
    for n in range(60, 64):
        dut = "gcd_3_ip dut(clk,rst,a,b,c,go,value,done);" if n < 62 else "gcd_top dut(clk,rst,a,b,go,value,done);"
        tests[n] = GCD.replace("DUT", dut).replace("LIMIT", "4096" if n < 62 else "256")
    tests[117] = MATRIX.replace("PORTS", ".*").replace("CHECK_RESULT", "check(matrix_c == expected[i]);")
    check_pipe = """check(valid_out == (i >= 3 && (i-3)%4 != 1));
            if (valid_out) check(matrix_c == expected[i-3]);"""
    tests.update(dict.fromkeys(range(118, 122), MATRIX.replace("PORTS", ".*").replace("CHECK_RESULT", check_pipe)))
    tests.update({6: ENCODE, 13: APB.replace("SRAM_CHECK", ""), 14: APB.replace("SRAM_CHECK", """
        pwrite = 1;
        paddr = 2;
        pwdata = 3;
        penable = 0;
        tick;
        penable = 1;
        repeat (2) tick;
        check(sram_we && sram_addr == 0 && sram_wdata == 8'hb3 && sram_rdata == 8'hb3);"""),
                  34: PLRU.replace("pseudo_lru_tree_policy", "pseudo_lru_nmru_policy")
                  .replace("hit = 0;", "hit = 1;").replace("i < 8;", "i < 3;")
                  .replace("check(way_replace == {i[0],i[1]});", "way_select = i;\n            check(way_replace == i);"),
                  37: CA, 38: DOT, 59: PIPE, 89: TARGET, 133: TUPLE, 148: TAPS,
                  162: STREAM, 163: SDRAM, 167: SERIAL, 168: SERIAL, 169: TIMER, 170: PRICE, 171: BRIDGE})
    irq = IRQ.replace("CONTROLLER", """interrupt_controller dut(.clk(clk), .rst_n(rst_n),
        .interrupt_requests(interrupt_requests), .interrupt_service(interrupt_service),
        .cpu_ack(1'b0), .cpu_interrupt(cpu_interrupt), .priority_map_update(1'b0),
        .vector_table_update(1'b0), .interrupt_mask_update(1'b0));""")
    apb_irq = IRQ.replace("CONTROLLER", """interrupt_controller_apb dut(.clk(clk), .rst_n(rst_n),
        .interrupt_requests(interrupt_requests), .interrupt_service(interrupt_service),
        .cpu_ack(1'b0), .cpu_interrupt(cpu_interrupt), .pclk(clk), .presetn(rst_n),
        .psel(1'b0), .penable(1'b0), .pwrite(1'b0), .paddr(8'd0), .pwdata(32'd0));""")
    frame = IR.replace("VALID_PIN", "ir_frame_valid").replace("DATA_PINS", ".ir_frame_out(received)")
    frame = frame.replace("SCALE", "1").replace("EXPECTED", "frame")
    mapped = IR.replace("VALID_PIN", "ir_output_valid").replace("SCALE", "10")
    mapped = mapped.replace("DATA_PINS", ".ir_device_address_out(received[11:7]), .ir_function_code_out(received[6:0])")
    mapped = mapped.replace("EXPECTED", "12'h204")
    tests.update({100: irq, 105: irq, 111: apb_irq, 112: apb_irq, 116: mapped})
    for lo, hi, bench in [(91, 98, TAG), (107, 110, PRIORITY), (113, 115, frame),
                          (130, 132, CHARACTERS), (155, 161, BAUD)]:
        tests.update(dict.fromkeys(range(lo, hi + 1), bench))
    # These variants define mask bits as enables in the pending register.
    for n in (107, 110):
        tests[n] = PRIORITY.replace("interrupt_mask(10'd0)", "interrupt_mask(10'h3ff)")
    return tests


BENCHES = benches()


def simulate(unit):
    tag = unit["origin"]["tag"]
    body = BENCHES[int(tag[1:])]
    source = DATA / unit["file"]
    if digest(source.read_bytes()) != source.stem:
        raise ValueError(tag)
    bench = """module tb;
    integer i, j, checks = 0;
    task check(input ok);
        begin
            if (ok !== 1'b1) $fatal(1, "i=%0d j=%0d check=%0d", i, j, checks);
            checks = checks + 1;
        end
    endtask
""" + CLOCK + body + """
    final $display("checked=%0d", checks);
endmodule
"""
    result = {"tag": tag, "file": unit["file"], "passed": False}
    with tempfile.TemporaryDirectory(dir=ROOT) as work:
        Path(work, "bench.sv").write_text(bench)
        for cmd in [["iverilog", "-g2012", "-s", "tb", "-o", "sim", str(source),
                     *(str(DATA / dep) for dep in unit.get("support", [])), "bench.sv"], ["vvp", "sim"]]:
            p = subprocess.run(["timeout", "--kill-after=2s", "25s", *cmd], cwd=work,
                               text=True, capture_output=True)
            if p.returncode:
                result["diagnostic"] = (p.stdout + p.stderr)[-550:]
                return result
        match = re.fullmatch(r"checked=(\d+)\s*", p.stdout)
        if not match or int(match[1]) == 0:
            raise ValueError((tag, p.stdout))
        result.update(passed=True, checks=int(match[1]))
    return result


if __name__ == "__main__":
    tests = BENCHES
    units = rows(DATA / "manifest.jsonl")
    if {int(u["origin"]["tag"][1:]) for u in units} != tests.keys() or len(units) != len(tests):
        raise ValueError("missing or duplicate simulation units")
    with ThreadPoolExecutor(6) as pool:
        results = list(pool.map(simulate, units))
    write("behavior.jsonl", results)
    failures = [r for r in results if not r["passed"]]
    for r in failures:
        print("> ERR: [simulation]", r["tag"], r["diagnostic"])
    print(f"> INFO: [simulation] cases={len(results)} failed={len(failures)} checks={sum(r.get('checks', 0) for r in results)}")
    raise SystemExit(bool(failures))

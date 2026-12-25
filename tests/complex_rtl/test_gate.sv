module sat_mac (
    input  wire [7:0] a,
    input  wire [7:0] b,
    input  wire [15:0] acc,
    output wire [15:0] result,
    output wire overflow
);
    wire [11:0] lower = a * b[3:0];
    wire [11:0] upper = a * b[7:4];
    wire [15:0] product = {4'b0, lower} + {upper, 4'b0};
    wire [15:0] wrapped = product + acc;

`ifdef INJECT_FAULT
    // Lose the carry only when the exact total is 65536.
    assign overflow = (wrapped < acc) && (wrapped != 0);
`else
    assign overflow = (wrapped < acc);
`endif
    assign result = wrapped | {16{overflow}};
endmodule

module shift32 (
    input  wire [31:0] data,
    input  wire [4:0] amount,
    input  wire [1:0] mode,
    output reg  [31:0] result
);
    // A shared right shifter also performs left shifts by reversing the word.
    reg [31:0] stage;
    integer i;

    always @* begin
        stage = data;
        if (mode == 0)
            for (i = 0; i < 32; i = i + 1)
                stage[i] = data[31-i];
        if (amount[0])
            stage = {mode == 2 ? stage[0] : mode == 3 && stage[31], stage[31:1]};
        if (amount[1])
            stage = {mode == 2 ? stage[1:0] : {2{mode == 3 && stage[31]}}, stage[31:2]};
        if (amount[2])
            stage = {mode == 2 ? stage[3:0] : {4{mode == 3 && stage[31]}}, stage[31:4]};
        if (amount[3])
            stage = {mode == 2 ? stage[7:0] : {8{mode == 3 && stage[31]}}, stage[31:8]};
        if (amount[4])
            stage = {mode == 2 ? stage[15:0] : {16{mode == 3 && stage[31]}}, stage[31:16]};
        result = stage;
        if (mode == 0)
            for (i = 0; i < 32; i = i + 1)
                result[i] = stage[31-i];
`ifdef INJECT_FAULT
        // The final sign-fill bit is missing on a 31-place signed shift.
        if (mode == 3 && amount == 31)
            result[31] = 1'b0;
`endif
    end
endmodule

module rr8 (
    input  wire [7:0] request,
    input  wire [7:0] mask,
    input  wire [2:0] base,
    output wire [7:0] grant,
    output wire [2:0] index,
    output wire valid
);
    wire [7:0] active = request & mask;
    wire [7:0] upper = active & (8'hff << base);
`ifdef INJECT_FAULT
    wire [7:0] pool = (|upper) ? upper : (active & 8'hfe);
`else
    wire [7:0] pool = (|upper) ? upper : active;
`endif
    assign grant = pool & (~pool + 8'd1);
    assign valid = |grant;
    assign index = {|(grant & 8'hf0), |(grant & 8'hcc), |(grant & 8'haa)};
endmodule

module secded13 (
    input  wire [12:0] word_in,
    output wire [7:0] payload,
    output wire single_err,
    output wire double_err
);
    wire [3:0] syndrome;
    assign syndrome[0] = ^(word_in[11:0] & 12'h555);
    assign syndrome[1] = ^(word_in[11:0] & 12'h666);
    assign syndrome[2] = ^(word_in[11:0] & 12'h878);
    assign syndrome[3] = ^(word_in[11:0] & 12'hf80);
    assign single_err = (^word_in[11:0]) ^ word_in[12];
    assign double_err = (|syndrome) & ~single_err;

    wire [7:0] raw = {word_in[11:8], word_in[6:4], word_in[2]};
`ifdef INJECT_FAULT
    wire flip_msb = 1'b0;
`else
    wire flip_msb = (syndrome == 12);
`endif
    wire [7:0] correction = {flip_msb, syndrome == 11, syndrome == 10, syndrome == 9,
                             syndrome == 7, syndrome == 6, syndrome == 5, syndrome == 3};
    assign payload = raw ^ ({8{single_err}} & correction);
endmodule

module crc16_stream (
    input  wire clk,
    input  wire rst,
    input  wire enable,
    input  wire start,
    input  wire [7:0] data,
    output reg  [15:0] crc
);
    // Fold eight feedback steps into one XOR network.
    wire [15:0] seed = start ? 16'hffff : crc;
    wire [7:0] mix = seed[15:8] ^ data;
    wire [7:0] x = mix ^ {4'b0, mix[7:4]};
    wire [15:0] folded = {seed[7:0], 8'b0} ^ {x[3:0], 12'b0}
                         ^ {3'b0, x, 5'b0} ^ {8'b0, x};
    always @(posedge clk) begin
        if (rst)
            crc <= 16'hffff;
`ifdef INJECT_FAULT
        // Incorrectly restart the CRC on a stalled start request.
        else if (enable || start)
`else
        else if (enable)
`endif
            crc <= folded;
    end
endmodule

module elastic_pipe (
    input  wire clk,
    input  wire rst,
    input  wire flush,
    input  wire in_valid,
    input  wire out_ready,
    input  wire [15:0] a,
    input  wire [15:0] b,
    output wire in_ready,
    output wire out_valid,
    output wire [16:0] sum
);
    // Occupancy is encoded by the complement of each valid flag.
    reg empty0, empty1;
    reg [16:0] s0, s1;
    wire load1 = empty1 | out_ready;
    wire load0 = empty0 | load1;
    assign in_ready = load0 & ~flush;
    assign out_valid = ~empty1;
    assign sum = s1;
`ifdef INJECT_FAULT
    wire clear = rst || (flush && load1);
`else
    wire clear = rst || flush;
`endif
    always @(posedge clk) begin
        if (clear) begin
            empty0 <= 1;
            empty1 <= 1;
            s0 <= 0;
            s1 <= 0;
        end else begin
            empty0 <= load0 ? !in_valid : empty0;
            empty1 <= load1 ? empty0 : empty1;
            s0 <= (load0 && in_valid) ? ({1'b0, a} + {1'b0, b}) : s0;
            s1 <= (load1 && !empty0) ? s0 : s1;
        end
    end
endmodule

module dual_ram (
    input  wire clk,
    input  wire rst,
    input  wire [1:0] wa,
    input  wire [1:0] wb,
    input  wire [1:0] rd,
    input  wire [1:0] ma,
    input  wire [1:0] mb,
    input  wire [15:0] da,
    input  wire [15:0] db,
    output wire [15:0] q
);
    reg [15:0] mem [0:3];
    integer i;
    wire [15:0] mask_a = {{8{ma[1]}}, {8{ma[0]}}};
    wire [15:0] mask_b = {{8{mb[1]}}, {8{mb[0]}}};
`ifdef INJECT_FAULT
    // Wrong priority on the upper byte during a write collision.
    wire [15:0] win_b = (wa == wb && ma[1]) ? (mask_b & 16'h00ff) : mask_b;
`else
    wire [15:0] win_b = mask_b;
`endif
    wire [15:0] win_a = (wa == wb) ? (mask_a & ~win_b) : mask_a;
    assign q = rd[1] ? (rd[0] ? mem[3] : mem[2])
                     : (rd[0] ? mem[1] : mem[0]);
    always @(posedge clk) begin
        for (i = 0; i < 4; i = i + 1) begin
            if (rst)
                mem[i] <= 0;
            else
                mem[i] <= (mem[i] & ~(wa == i ? win_a : 16'd0)
                                  & ~(wb == i ? win_b : 16'd0))
                          | (wa == i ? (da & win_a) : 16'd0)
                          | (wb == i ? (db & win_b) : 16'd0);
        end
    end
endmodule

module fifo4 (
    input  wire clk,
    input  wire rst,
    input  wire push,
    input  wire pop,
    input  wire [7:0] din,
    output wire [7:0] dout,
    output wire full,
    output wire empty,
    output wire [2:0] level
);
    reg [7:0] mem [0:3];
    reg [1:0] head, tail;
    reg [2:0] count;
    integer i;

    assign level = count;
    assign full = count == 3'b100;
    assign empty = !(|count);
    assign dout = (|count) ? mem[head] : 8'd0;
    wire take = pop & (|count);
`ifdef INJECT_FAULT
    // Incorrectly discard the new word during a full simultaneous pop/push.
    wire put = push & !full;
`else
    wire put = push & (take | !full);
`endif
    always @(posedge clk) begin
        if (rst) begin
            count <= 0;
            head <= 0;
            tail <= 0;
        end else begin
            head <= head + {1'b0, take};
            tail <= tail + {1'b0, put};
            count <= count + {2'b0, put} - {2'b0, take};
        end
        for (i = 0; i < 4; i = i + 1) begin
            if (rst)
                mem[i] <= 0;
            else if (put && tail == i)
                mem[i] <= din;
        end
    end
endmodule

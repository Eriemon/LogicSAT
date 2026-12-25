module sat_mac (
    input  wire [7:0] a,
    input  wire [7:0] b,
    input  wire [15:0] acc,
    output wire [15:0] result,
    output wire overflow
);
    wire [15:0] product = a * b;
    wire [16:0] total = {1'b0, product} + {1'b0, acc};

    assign overflow = total[16];
    assign result = overflow ? 16'hffff : total[15:0];
endmodule

module shift32 (
    input  wire [31:0] data,
    input  wire [4:0] amount,
    input  wire [1:0] mode,
    output reg  [31:0] result
);
    // 00 logical left, 01 logical right, 10 rotate right, 11 signed right.
    wire [63:0] doubled = {data, data};
    wire [63:0] extended = {{32{data[31]}}, data};

    always @* begin
        case (mode)
            2'd0: result = data << amount;
            2'd1: result = data >> amount;
            2'd2: result = doubled >> amount;
            default: result = extended >> amount;
        endcase
    end
endmodule

module rr8 (
    input  wire [7:0] request,
    input  wire [7:0] mask,
    input  wire [2:0] base,
    output reg  [7:0] grant,
    output reg  [2:0] index,
    output reg  valid
);
    wire [7:0] active = request & mask;
    integer step;
    reg [2:0] slot;

    always @* begin
        grant = 0;
        index = 0;
        valid = 0;
        for (step = 0; step < 8; step = step + 1) begin
            slot = base + step;
            if (!valid && active[slot]) begin
                grant[slot] = 1'b1;
                index = slot;
                valid = 1'b1;
            end
        end
    end
endmodule

module secded13 (
    input  wire [12:0] word_in,
    output reg  [7:0] payload,
    output reg  single_err,
    output reg  double_err
);
    // Hamming positions 1,2,4,8 hold parity. Position 13 is overall parity.
    integer i;
    reg [3:0] syndrome;
    reg [11:0] fixed_word;

    always @* begin
        syndrome = 0;
        for (i = 0; i < 12; i = i + 1)
            if (word_in[i])
                syndrome = syndrome ^ (i + 1);
        single_err = ^word_in;
        double_err = !single_err && (syndrome != 0);
        fixed_word = word_in[11:0];
        if (single_err && syndrome != 0 && syndrome <= 12)
            fixed_word[syndrome - 1] = ~word_in[syndrome - 1];
        payload = {fixed_word[11:8], fixed_word[6:4], fixed_word[2]};
    end
endmodule

module crc16_stream (
    input  wire clk,
    input  wire rst,
    input  wire enable,
    input  wire start,
    input  wire [7:0] data,
    output reg  [15:0] crc
);
    // CRC-16/CCITT-FALSE. The first accepted byte starts at 0xffff.
    integer i;
    reg [15:0] work;
    always @* begin
        work = (start ? 16'hffff : crc) ^ {data, 8'h00};
        for (i = 0; i < 8; i = i + 1) begin
            if (work[15])
                work = {work[14:0], 1'b0} ^ 16'h1021;
            else
                work = {work[14:0], 1'b0};
        end
    end

    always @(posedge clk) begin
        if (rst)
            crc <= 16'hffff;
        else if (enable)
            crc <= work;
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
    reg v0, v1;
    reg [16:0] s0, s1;
    wire advance = out_ready || !v1;
    assign in_ready = !flush && (advance || !v0);
    assign out_valid = v1;
    assign sum = s1;

    always @(posedge clk) begin
        if (rst || flush) begin
            v0 <= 0;
            v1 <= 0;
            s0 <= 0;
            s1 <= 0;
        end else begin
            if (advance) begin
                v1 <= v0;
                if (v0)
                    s1 <= s0;
            end
            if (in_ready) begin
                v0 <= in_valid;
                if (in_valid)
                    s0 <= {1'b0, a} + {1'b0, b};
            end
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
    // Port B wins only those byte lanes written by both ports.
    reg [15:0] mem [0:3];
    integer i;
    assign q = mem[rd];
    always @(posedge clk) begin
        if (rst) begin
            for (i = 0; i < 4; i = i + 1)
                mem[i] <= 0;
        end else begin
            if (ma[0]) mem[wa][7:0] <= da[7:0];
            if (ma[1]) mem[wa][15:8] <= da[15:8];
            if (mb[0]) mem[wb][7:0] <= db[7:0];
            if (mb[1]) mem[wb][15:8] <= db[15:8];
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
    assign full = (count == 4);
    assign empty = (count == 0);
    assign dout = empty ? 8'd0 : mem[head];

    wire take = pop && !empty;
    wire put = push && (!full || take);
    always @(posedge clk) begin
        if (rst) begin
            head <= 0;
            tail <= 0;
            count <= 0;
            for (i = 0; i < 4; i = i + 1)
                mem[i] <= 0;
        end else begin
            if (take)
                head <= head + 2'd1;
            if (put) begin
                mem[tail] <= din;
                tail <= tail + 2'd1;
            end
            case ({put, take})
                2'b10: count <= count + 3'd1;
                2'b01: count <= count - 3'd1;
                default: count <= count;
            endcase
        end
    end
endmodule

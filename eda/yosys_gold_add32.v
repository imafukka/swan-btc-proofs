module gold_add32 (
    input  wire [31:0] a,
    input  wire [31:0] b,
    output wire [31:0] sum
);
    assign sum = a + b;
endmodule

module gold_sub32 (
    input  wire [31:0] a,
    input  wire [31:0] b,
    output wire [31:0] diff
);
    assign diff = a - b;
endmodule

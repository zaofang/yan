//! The product of two square matrices held row by row, filled from the input's seed.
const std = @import("std");

fn readAll(init: std.process.Init) ![]u8 {
    var buffer: [4096]u8 = undefined;
    var in = std.Io.File.stdin().readerStreaming(init.io, &buffer);
    return in.interface.allocRemaining(init.gpa, .unlimited);
}

fn fill(gpa: std.mem.Allocator, n: usize, seed: i64) ![]f64 {
    var x = seed;
    const out = try gpa.alloc(f64, n * n);
    for (out) |*v| {
        x = @rem(x * 1103515245 + 12345, 2147483648);
        v.* = @as(f64, @floatFromInt(@rem(x, 1000))) / 1000.0;
    }
    return out;
}

fn multiply(gpa: std.mem.Allocator, a: []const f64, b: []const f64, n: usize) ![]f64 {
    const c = try gpa.alloc(f64, n * n);
    @memset(c, 0);
    for (0..n) |i| {
        for (0..n) |k| {
            const x = a[i * n + k];
            for (0..n) |j| c[i * n + j] += x * b[k * n + j];
        }
    }
    return c;
}

pub fn main(init: std.process.Init) !void {
    const gpa = init.gpa;
    const text = try readAll(init);
    defer gpa.free(text);
    var words = std.mem.tokenizeAny(u8, text, " \n");
    const n = try std.fmt.parseInt(usize, words.next().?, 10);
    const seed = try std.fmt.parseInt(i64, words.next().?, 10);
    const a = try fill(gpa, n, seed);
    defer gpa.free(a);
    const b = try fill(gpa, n, seed + 1);
    defer gpa.free(b);
    const c = try multiply(gpa, a, b, n);
    defer gpa.free(c);
    var trace: f64 = 0;
    var total: f64 = 0;
    for (0..n) |i| trace += c[i * n + i];
    for (c) |x| total += x;
    var buffer: [256]u8 = undefined;
    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    try file.interface.print("{d:.6} {d:.6}\n", .{ trace, total });
    try file.interface.flush();
}

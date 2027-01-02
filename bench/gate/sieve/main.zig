//! Primes up to `n` by the sieve of Eratosthenes: how many, the last one and a rolling hash of all.
const std = @import("std");

fn readAll(init: std.process.Init) ![]u8 {
    var buffer: [4096]u8 = undefined;
    var in = std.Io.File.stdin().readerStreaming(init.io, &buffer);
    return in.interface.allocRemaining(init.gpa, .unlimited);
}

pub fn main(init: std.process.Init) !void {
    const text = try readAll(init);
    defer init.gpa.free(text);
    const n = try std.fmt.parseInt(usize, std.mem.trim(u8, text, " \n"), 10);
    const composite = try init.gpa.alloc(bool, n + 1);
    defer init.gpa.free(composite);
    @memset(composite, false);
    var i: usize = 2;
    while (i * i <= n) : (i += 1) {
        if (composite[i]) continue;
        var j = i * i;
        while (j <= n) : (j += i) composite[j] = true;
    }
    var count: u64 = 0;
    var last: u64 = 0;
    var hash: u64 = 0;
    for (composite[2..], 2..) |c, p| {
        if (c) continue;
        count += 1;
        last = p;
        hash = (hash * 31 + p) % 1000000007;
    }
    var buffer: [256]u8 = undefined;
    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    try file.interface.print("{d} {d} {d}\n", .{ count, last, hash });
    try file.interface.flush();
}

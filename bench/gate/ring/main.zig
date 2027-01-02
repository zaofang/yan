//! A ring buffer of fixed size that takes bursts of values and gives back the oldest, and keeps their running sum.
const std = @import("std");

fn readAll(init: std.process.Init) ![]u8 {
    var buffer: [4096]u8 = undefined;
    var in = std.Io.File.stdin().readerStreaming(init.io, &buffer);
    return in.interface.allocRemaining(init.gpa, .unlimited);
}

const Ring = struct {
    data: []i64,
    head: usize = 0,
    len: usize = 0,

    fn push(r: *Ring, x: i64) bool {
        const size = r.data.len;
        if (r.len == size) return false;
        var at = r.head + r.len;
        if (at >= size) at -= size;
        r.data[at] = x;
        r.len += 1;
        return true;
    }

    fn pop(r: *Ring) ?i64 {
        if (r.len == 0) return null;
        const x = r.data[r.head];
        r.head += 1;
        if (r.head == r.data.len) r.head = 0;
        r.len -= 1;
        return x;
    }
};

pub fn main(init: std.process.Init) !void {
    const text = try readAll(init);
    defer init.gpa.free(text);
    var words = std.mem.tokenizeAny(u8, text, " \n");
    const size = try std.fmt.parseInt(usize, words.next().?, 10);
    const rounds = try std.fmt.parseInt(usize, words.next().?, 10);
    var x = try std.fmt.parseInt(i64, words.next().?, 10);
    var r: Ring = .{ .data = try init.gpa.alloc(i64, size) };
    defer init.gpa.free(r.data);
    @memset(r.data, 0);
    var dropped: i64 = 0;
    var sum: i64 = 0;
    for (0..rounds) |_| {
        x = @rem(x * 1103515245 + 12345, 2147483648);
        const burst = @rem(@divTrunc(x, 65536), 16);
        var k: i64 = 0;
        while (k < burst) : (k += 1) {
            if (!r.push(x + k)) dropped += 1;
        }
        for (0..7) |_| {
            const v = r.pop() orelse break;
            sum = @rem(sum * 31 + v, 1000000007);
        }
    }
    var buffer: [256]u8 = undefined;
    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    try file.interface.print("left {d} dropped {d} sum {d}\n", .{ r.len, dropped, sum });
    try file.interface.flush();
}

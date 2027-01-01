//! A graph of nodes that name each other by handle: a breadth-first walk from several starts, then the same after a
//! third of the nodes are removed.
const std = @import("std");

fn readAll(init: std.process.Init) ![]u8 {
    var buffer: [4096]u8 = undefined;
    var in = std.Io.File.stdin().readerStreaming(init.io, &buffer);
    return in.interface.allocRemaining(init.gpa, .unlimited);
}

const Handle = struct { slot: u32, age: u32 };

const Node = struct { id: i64, next: std.ArrayList(Handle) = .empty, seen: i64 = -1, depth: i64 = 0 };

/// Nodes in slots that are reused, each with an age that a handle must match.
const Pool = struct {
    gpa: std.mem.Allocator,
    slots: std.ArrayList(struct { age: u32, node: ?Node }) = .empty,

    fn insert(p: *Pool, x: Node) !Handle {
        try p.slots.append(p.gpa, .{ .age = 0, .node = x });
        return .{ .slot = @intCast(p.slots.items.len - 1), .age = 0 };
    }

    fn get(p: *Pool, h: Handle) ?*Node {
        if (h.slot >= p.slots.items.len) return null;
        const s = &p.slots.items[h.slot];
        if (s.age != h.age) return null;
        return if (s.node) |*n| n else null;
    }

    fn remove(p: *Pool, h: Handle) void {
        const n = p.get(h) orelse return;
        n.next.deinit(p.gpa);
        const s = &p.slots.items[h.slot];
        s.node = null;
        s.age += 1;
    }

    fn handles(p: *Pool) !std.ArrayList(Handle) {
        var out: std.ArrayList(Handle) = .empty;
        for (p.slots.items, 0..) |s, i| {
            if (s.node != null) try out.append(p.gpa, .{ .slot = @intCast(i), .age = s.age });
        }
        return out;
    }
};

fn next(x: *i64) i64 {
    x.* = @rem(x.* * 1103515245 + 12345, 2147483648);
    return @divTrunc(x.*, 65536);
}

fn build(gpa: std.mem.Allocator, n: i64, edges: usize, seed: i64) !Pool {
    var x = seed;
    var g: Pool = .{ .gpa = gpa };
    var i: i64 = 0;
    while (i < n) : (i += 1) _ = try g.insert(.{ .id = i });
    for (0..edges) |_| {
        const ah = next(&x) * 32768;
        const a = @rem(ah + next(&x), n);
        const bh = next(&x) * 32768;
        const b = @rem(bh + next(&x), n);
        try g.get(.{ .slot = @intCast(a), .age = 0 }).?.next.append(gpa, .{ .slot = @intCast(b), .age = 0 });
    }
    return g;
}

fn walks(g: *Pool, round: i64, out: *std.Io.Writer) !void {
    var starts = try g.handles();
    defer starts.deinit(g.gpa);
    for (0..4) |i| {
        const start = starts.items[i * 1000];
        const now = round + @as(i64, @intCast(i));
        var queue: std.ArrayList(Handle) = .empty;
        defer queue.deinit(g.gpa);
        try queue.append(g.gpa, start);
        g.get(start).?.seen = now;
        g.get(start).?.depth = 0;
        var head: usize = 0;
        var sum: i64 = 0;
        while (head < queue.items.len) : (head += 1) {
            const n = g.get(queue.items[head]).?;
            sum += n.depth;
            for (n.next.items) |to| {
                const t = g.get(to) orelse continue;
                if (t.seen == now) continue;
                t.seen = now;
                t.depth = n.depth + 1;
                try queue.append(g.gpa, to);
            }
        }
        try out.print("{d} {d} {d}\n", .{ g.get(start).?.id, queue.items.len, sum });
    }
}

pub fn main(init: std.process.Init) !void {
    const text = try readAll(init);
    defer init.gpa.free(text);
    var words = std.mem.tokenizeAny(u8, text, " \n");
    const n = try std.fmt.parseInt(i64, words.next().?, 10);
    const edges = try std.fmt.parseInt(usize, words.next().?, 10);
    const seed = try std.fmt.parseInt(i64, words.next().?, 10);
    var buffer: [1024]u8 = undefined;
    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    const out = &file.interface;
    var g = try build(init.gpa, n, edges, seed);
    try walks(&g, 0, out);
    var all = try g.handles();
    defer all.deinit(init.gpa);
    var left: i64 = 0;
    for (all.items) |h| {
        if (@rem(g.get(h).?.id, 3) == 1) g.remove(h) else left += 1;
    }
    try out.print("left {d}\n", .{left});
    try walks(&g, 4, out);
    try out.flush();
    for (g.slots.items) |*s| {
        if (s.node) |*x| x.next.deinit(init.gpa);
    }
    g.slots.deinit(init.gpa);
}

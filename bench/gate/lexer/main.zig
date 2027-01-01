//! Splits a program's text into tokens that are slices of it, then counts the kinds, sums the numbers, hashes every
//! token and finds the commonest name.
const std = @import("std");

fn readAll(init: std.process.Init) ![]u8 {
    var buffer: [4096]u8 = undefined;
    var in = std.Io.File.stdin().readerStreaming(init.io, &buffer);
    return in.interface.allocRemaining(init.gpa, .unlimited);
}

fn isDigit(c: u8) bool {
    return c >= '0' and c <= '9';
}

fn isWord(c: u8) bool {
    return (c >= 'a' and c <= 'z') or c == '_' or isDigit(c);
}

/// The end of the token that starts at `at`.
fn tokenEnd(src: []const u8, at: usize) usize {
    const c = src[at];
    var end = at + 1;
    if (isDigit(c)) {
        while (end < src.len and isDigit(src[end])) end += 1;
    } else if (isWord(c)) {
        while (end < src.len and isWord(src[end])) end += 1;
    }
    return end;
}

pub fn main(init: std.process.Init) !void {
    const src = try readAll(init);
    defer init.gpa.free(src);
    var names: i64 = 0;
    var numbers: i64 = 0;
    var marks: i64 = 0;
    var total: i64 = 0;
    var hash: i64 = 0;
    var seen: std.StringHashMap(i64) = .init(init.gpa);
    defer seen.deinit();
    var at: usize = 0;
    while (at < src.len) {
        if (src[at] == ' ' or src[at] == '\n') {
            at += 1;
            continue;
        }
        const end = tokenEnd(src, at);
        const token = src[at..end];
        if (isDigit(token[0])) {
            numbers += 1;
            var v: i64 = 0;
            for (token) |c| v = v * 10 + c - '0';
            total += v;
        } else if (isWord(token[0])) {
            names += 1;
            const e = try seen.getOrPutValue(token, 0);
            e.value_ptr.* += 1;
        } else {
            marks += 1;
        }
        for (token) |c| hash = @rem(hash * 31 + c, 1000000007);
        hash = @rem(hash * 31 + 7, 1000000007);
        at = end;
    }
    var best: []const u8 = "";
    var top: i64 = 0;
    var all = seen.iterator();
    while (all.next()) |e| {
        if (e.value_ptr.* > top or (e.value_ptr.* == top and std.mem.lessThan(u8, e.key_ptr.*, best))) {
            top = e.value_ptr.*;
            best = e.key_ptr.*;
        }
    }
    var buffer: [256]u8 = undefined;
    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    const out = &file.interface;
    try out.print("names {d} numbers {d} marks {d}\n", .{ names, numbers, marks });
    try out.print("distinct {d} top {s} {d}\n", .{ seen.count(), best, top });
    try out.print("total {d} hash {d}\n", .{ total, hash });
    try out.flush();
}

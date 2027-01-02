//! A service that answers one JSON request a line: an order is added to its user's account, or an account is read.
const std = @import("std");

fn readAll(init: std.process.Init) ![]u8 {
    var buffer: [4096]u8 = undefined;
    var in = std.Io.File.stdin().readerStreaming(init.io, &buffer);
    return in.interface.allocRemaining(init.gpa, .unlimited);
}

const Item = struct { sku: []const u8, qty: i64, price: f64 };
const Request = struct { id: i64, op: []const u8, user: []const u8, items: []const Item };
const Account = struct { orders: i64 = 0, units: i64 = 0, cents: i64 = 0 };
const Reply = struct { id: i64, ok: bool, user: []const u8, orders: i64, units: i64, cents: i64 };

fn answer(gpa: std.mem.Allocator, r: Request, accounts: *std.StringHashMap(Account)) !Reply {
    if (std.mem.eql(u8, r.op, "add")) {
        var units: i64 = 0;
        var cents: i64 = 0;
        for (r.items) |item| {
            units += item.qty;
            cents += item.qty * @as(i64, @intFromFloat(@round(item.price * 100.0)));
        }
        const e = try accounts.getOrPut(r.user);
        if (!e.found_existing) {
            e.key_ptr.* = try gpa.dupe(u8, r.user);
            e.value_ptr.* = .{};
        }
        e.value_ptr.orders += 1;
        e.value_ptr.units += units;
        e.value_ptr.cents += cents;
    }
    const a = accounts.get(r.user);
    const b = a orelse Account{};
    return .{ .id = r.id, .ok = a != null, .user = r.user, .orders = b.orders, .units = b.units, .cents = b.cents };
}

pub fn main(init: std.process.Init) !void {
    const gpa = init.gpa;
    const text = try readAll(init);
    defer gpa.free(text);
    var buffer: [8192]u8 = undefined;
    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    const out = &file.interface;
    var accounts: std.StringHashMap(Account) = .init(gpa);
    defer {
        var keys = accounts.keyIterator();
        while (keys.next()) |k| gpa.free(k.*);
        accounts.deinit();
    }
    var lines = std.mem.splitScalar(u8, std.mem.trimEnd(u8, text, "\n"), '\n');
    while (lines.next()) |line| {
        if (std.json.parseFromSlice(Request, gpa, line, .{})) |r| {
            defer r.deinit();
            try out.print("{f}\n", .{std.json.fmt(try answer(gpa, r.value, &accounts), .{})});
        } else |_| {
            try out.writeAll("{\"error\":\"bad request\"}\n");
        }
    }
    try out.flush();
}

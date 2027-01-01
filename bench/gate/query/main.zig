//! Two queries over generated tables held as columns: revenue by region and month of the orders in a range of days,
//! through a hash join with the customers, and the items ordered most.
const std = @import("std");

fn readAll(init: std.process.Init) ![]u8 {
    var buffer: [4096]u8 = undefined;
    var in = std.Io.File.stdin().readerStreaming(init.io, &buffer);
    return in.interface.allocRemaining(init.gpa, .unlimited);
}

const Orders = struct { customer: []i64, item: []i64, qty: []i64, price: []f64, day: []i64 };
const Group = struct { region: i64, month: i64, revenue: f64, orders: i64 };
const Item = struct { id: i64, qty: i64 };

fn next(x: *i64) i64 {
    x.* = @rem(x.* * 1103515245 + 12345, 2147483648);
    return @divTrunc(x.*, 65536);
}

fn make(gpa: std.mem.Allocator, n: usize, customers: i64, seed: i64) !Orders {
    var x = seed;
    const o: Orders = .{
        .customer = try gpa.alloc(i64, n),
        .item = try gpa.alloc(i64, n),
        .qty = try gpa.alloc(i64, n),
        .price = try gpa.alloc(f64, n),
        .day = try gpa.alloc(i64, n),
    };
    for (0..n) |i| {
        o.customer[i] = @rem(next(&x), customers) * 7 + 3;
        const high = next(&x) * 32768;
        o.item[i] = @rem(high + next(&x), 40000);
        o.qty[i] = @rem(next(&x), 9) + 1;
        o.price[i] = @as(f64, @floatFromInt(@rem(next(&x), 10000))) / 100.0;
        o.day[i] = @rem(next(&x), 730);
    }
    return o;
}

fn richer(_: void, a: Group, b: Group) bool {
    if (a.revenue != b.revenue) return a.revenue > b.revenue;
    if (a.region != b.region) return a.region < b.region;
    return a.month < b.month;
}

fn more(_: void, a: Item, b: Item) bool {
    if (a.qty != b.qty) return a.qty > b.qty;
    return a.id < b.id;
}

/// The values of a map, in a slice of their own.
fn values(comptime V: type, gpa: std.mem.Allocator, map: std.AutoHashMap(i64, V)) ![]V {
    const out = try gpa.alloc(V, map.count());
    var all = map.valueIterator();
    for (out) |*x| x.* = all.next().?.*;
    return out;
}

fn byRegion(gpa: std.mem.Allocator, o: Orders, customers: i64, out: *std.Io.Writer) !void {
    var region: std.AutoHashMap(i64, i64) = .init(gpa);
    defer region.deinit();
    var c: i64 = 0;
    while (c < customers) : (c += 1) try region.put(c * 7 + 3, @rem(c * 31, 25));
    var groups: std.AutoHashMap(i64, Group) = .init(gpa);
    defer groups.deinit();
    for (o.day, 0..) |day, i| {
        if (day < 90 or day >= 600) continue;
        const r = region.get(o.customer[i]).?;
        const month = @divTrunc(day, 30);
        const g = try groups.getOrPutValue(r * 100 + month, .{ .region = r, .month = month, .revenue = 0, .orders = 0 });
        g.value_ptr.revenue += o.price[i] * @as(f64, @floatFromInt(o.qty[i]));
        g.value_ptr.orders += 1;
    }
    const all = try values(Group, gpa, groups);
    defer gpa.free(all);
    std.mem.sort(Group, all, {}, richer);
    try out.print("groups {d}\n", .{all.len});
    for (all[0..10]) |g| try out.print("{d} {d} {d:.2} {d}\n", .{ g.region, g.month, g.revenue, g.orders });
}

fn byItem(gpa: std.mem.Allocator, o: Orders, out: *std.Io.Writer) !void {
    var totals: std.AutoHashMap(i64, Item) = .init(gpa);
    defer totals.deinit();
    for (o.item, o.qty) |id, qty| {
        const t = try totals.getOrPutValue(id, .{ .id = id, .qty = 0 });
        t.value_ptr.qty += qty;
    }
    const all = try values(Item, gpa, totals);
    defer gpa.free(all);
    std.mem.sort(Item, all, {}, more);
    try out.print("items {d}\n", .{all.len});
    for (all[0..10]) |t| try out.print("{d} {d}\n", .{ t.id, t.qty });
}

pub fn main(init: std.process.Init) !void {
    const gpa = init.gpa;
    const text = try readAll(init);
    defer gpa.free(text);
    var words = std.mem.tokenizeAny(u8, text, " \n");
    const n = try std.fmt.parseInt(usize, words.next().?, 10);
    const customers = try std.fmt.parseInt(i64, words.next().?, 10);
    const seed = try std.fmt.parseInt(i64, words.next().?, 10);
    const o = try make(gpa, n, customers, seed);
    defer inline for (.{ "customer", "item", "qty", "price", "day" }) |f| gpa.free(@field(o, f));
    var buffer: [1024]u8 = undefined;
    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    try byRegion(gpa, o, customers, &file.interface);
    try byItem(gpa, o, &file.interface);
    try file.interface.flush();
}

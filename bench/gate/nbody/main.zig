//! The solar system of the Benchmarks Game: the sun and four planets, advanced by `steps` steps.
const std = @import("std");

fn readAll(init: std.process.Init) ![]u8 {
    var buffer: [4096]u8 = undefined;
    var in = std.Io.File.stdin().readerStreaming(init.io, &buffer);
    return in.interface.allocRemaining(init.gpa, .unlimited);
}

const Body = struct { x: f64, y: f64, z: f64, vx: f64, vy: f64, vz: f64, mass: f64 };

const solar_mass: f64 = 39.47841760435743;
const days: f64 = 365.24;

const system = [_][7]f64{
    .{ 0, 0, 0, 0, 0, 0, 1 },
    .{ 4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01, 1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05, 9.54791938424326609e-04 },
    .{ 8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01, -2.76742510726241891e-03, 4.99852801234917238e-03, 2.30417297573763929e-05, 2.85885980666130812e-04 },
    .{ 1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01, 2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05, 4.36624404335156298e-05 },
    .{ 1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01, 2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05, 5.15138902046611451e-05 },
};

fn offset(bodies: []Body) void {
    var px: f64 = 0;
    var py: f64 = 0;
    var pz: f64 = 0;
    for (bodies) |b| {
        px += b.vx * b.mass;
        py += b.vy * b.mass;
        pz += b.vz * b.mass;
    }
    bodies[0].vx = -px / solar_mass;
    bodies[0].vy = -py / solar_mass;
    bodies[0].vz = -pz / solar_mass;
}

fn advance(bodies: []Body, dt: f64) void {
    for (bodies, 0..) |*a, i| {
        for (bodies[i + 1 ..]) |*b| {
            const dx = a.x - b.x;
            const dy = a.y - b.y;
            const dz = a.z - b.z;
            const d2 = dx * dx + dy * dy + dz * dz;
            const mag = dt / (d2 * @sqrt(d2));
            const mi = a.mass * mag;
            const mj = b.mass * mag;
            a.vx -= dx * mj;
            a.vy -= dy * mj;
            a.vz -= dz * mj;
            b.vx += dx * mi;
            b.vy += dy * mi;
            b.vz += dz * mi;
        }
    }
    for (bodies) |*b| {
        b.x += dt * b.vx;
        b.y += dt * b.vy;
        b.z += dt * b.vz;
    }
}

fn energy(bodies: []const Body) f64 {
    var e: f64 = 0;
    for (bodies, 0..) |b, i| {
        e += 0.5 * b.mass * (b.vx * b.vx + b.vy * b.vy + b.vz * b.vz);
        for (bodies[i + 1 ..]) |c| {
            const dx = b.x - c.x;
            const dy = b.y - c.y;
            const dz = b.z - c.z;
            e -= b.mass * c.mass / @sqrt(dx * dx + dy * dy + dz * dz);
        }
    }
    return e;
}

pub fn main(init: std.process.Init) !void {
    const text = try readAll(init);
    defer init.gpa.free(text);
    const steps = try std.fmt.parseInt(u64, std.mem.trim(u8, text, " \n"), 10);
    const bodies = try init.gpa.alloc(Body, system.len);
    defer init.gpa.free(bodies);
    for (bodies, system) |*b, s|
        b.* = .{ .x = s[0], .y = s[1], .z = s[2], .vx = s[3] * days, .vy = s[4] * days, .vz = s[5] * days, .mass = s[6] * solar_mass };
    offset(bodies);
    var buffer: [256]u8 = undefined;
    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    const out = &file.interface;
    try out.print("{d:.9}\n", .{energy(bodies)});
    for (0..steps) |_| advance(bodies, 0.01);
    try out.print("{d:.9}\n", .{energy(bodies)});
    try out.flush();
}

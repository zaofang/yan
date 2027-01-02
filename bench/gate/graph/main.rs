//! A graph of nodes that name each other by handle: a breadth-first walk from several starts, then the same after a
//! third of the nodes are removed.
use std::io::Read;

#[derive(Clone, Copy)]
struct Handle {
    slot: u32,
    age: u32,
}

/// Values in slots that are reused, each with an age that a handle must match.
struct Pool<T> {
    slots: Vec<(u32, Option<T>)>,
    free: Vec<u32>,
}

impl<T> Pool<T> {
    fn insert(&mut self, x: T) -> Handle {
        if let Some(slot) = self.free.pop() {
            let s = &mut self.slots[slot as usize];
            s.1 = Some(x);
            return Handle { slot, age: s.0 };
        }
        self.slots.push((0, Some(x)));
        Handle { slot: self.slots.len() as u32 - 1, age: 0 }
    }

    fn get(&self, h: Handle) -> Option<&T> {
        self.slots.get(h.slot as usize).filter(|s| s.0 == h.age)?.1.as_ref()
    }

    fn at(&mut self, h: Handle) -> &mut T {
        self.slots.get_mut(h.slot as usize).filter(|s| s.0 == h.age).and_then(|s| s.1.as_mut()).expect("a live handle")
    }

    fn remove(&mut self, h: Handle) -> Option<T> {
        let s = self.slots.get_mut(h.slot as usize).filter(|s| s.0 == h.age)?;
        let x = s.1.take()?;
        s.0 += 1;
        self.free.push(h.slot);
        Some(x)
    }

    fn handles(&self) -> Vec<Handle> {
        let live = self.slots.iter().enumerate().filter(|(_, s)| s.1.is_some());
        live.map(|(i, s)| Handle { slot: i as u32, age: s.0 }).collect()
    }
}

struct Node {
    id: i64,
    next: Vec<Handle>,
    seen: i64,
    depth: i64,
}

fn next(x: &mut i64) -> i64 {
    *x = (*x * 1103515245 + 12345) % 2147483648;
    *x / 65536
}

fn build(n: i64, edges: i64, seed: i64) -> Pool<Node> {
    let mut x = seed;
    let mut g = Pool { slots: Vec::new(), free: Vec::new() };
    let at: Vec<Handle> = (0..n).map(|id| g.insert(Node { id, next: Vec::new(), seen: -1, depth: 0 })).collect();
    for _ in 0..edges {
        let a = (next(&mut x) * 32768 + next(&mut x)) % n;
        let b = (next(&mut x) * 32768 + next(&mut x)) % n;
        g.at(at[a as usize]).next.push(at[b as usize]);
    }
    g
}

/// The number of nodes reached from `start` and the sum of their depths.
fn walk(g: &mut Pool<Node>, start: Handle, round: i64) -> (usize, i64) {
    let mut queue = vec![start];
    g.at(start).seen = round;
    g.at(start).depth = 0;
    let (mut head, mut sum) = (0, 0);
    while head < queue.len() {
        let h = queue[head];
        head += 1;
        let depth = g.at(h).depth;
        sum += depth;
        for k in 0..g.at(h).next.len() {
            let to = g.at(h).next[k];
            if g.get(to).is_some_and(|n| n.seen != round) {
                let n = g.at(to);
                n.seen = round;
                n.depth = depth + 1;
                queue.push(to);
            }
        }
    }
    (queue.len(), sum)
}

fn walks(g: &mut Pool<Node>, round: i64) {
    let starts = g.handles();
    for i in 0..4 {
        let start = starts[i as usize * 1000];
        let (reached, depths) = walk(g, start, round + i);
        println!("{} {reached} {depths}", g.at(start).id);
    }
}

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let words: Vec<i64> = text.split_whitespace().map(|w| w.parse().unwrap()).collect();
    let mut g = build(words[0], words[1], words[2]);
    walks(&mut g, 0);
    let mut left = 0;
    for h in g.handles() {
        if g.at(h).id % 3 == 1 {
            g.remove(h);
        } else {
            left += 1;
        }
    }
    println!("left {left}");
    walks(&mut g, 4);
}

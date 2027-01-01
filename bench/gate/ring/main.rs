//! A ring buffer of fixed size that takes bursts of values and gives back the oldest, and keeps their running sum.
use std::io::Read;

struct Ring {
    data: Vec<i64>,
    head: usize,
    len: usize,
}

impl Ring {
    fn push(&mut self, x: i64) -> bool {
        let size = self.data.len();
        if self.len == size {
            return false;
        }
        let mut at = self.head + self.len;
        if at >= size {
            at -= size;
        }
        self.data[at] = x;
        self.len += 1;
        true
    }

    fn pop(&mut self) -> Option<i64> {
        if self.len == 0 {
            return None;
        }
        let x = self.data[self.head];
        self.head += 1;
        if self.head == self.data.len() {
            self.head = 0;
        }
        self.len -= 1;
        Some(x)
    }
}

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let words: Vec<i64> = text.split_whitespace().map(|w| w.parse().unwrap()).collect();
    let mut r = Ring { data: vec![0; words[0] as usize], head: 0, len: 0 };
    let (mut x, mut dropped, mut sum) = (words[2], 0, 0);
    for _ in 0..words[1] {
        x = (x * 1103515245 + 12345) % 2147483648;
        for k in 0..(x / 65536) % 16 {
            if !r.push(x + k) {
                dropped += 1;
            }
        }
        for _ in 0..7 {
            let Some(v) = r.pop() else { break };
            sum = (sum * 31 + v) % 1000000007;
        }
    }
    println!("left {} dropped {dropped} sum {sum}", r.len);
}

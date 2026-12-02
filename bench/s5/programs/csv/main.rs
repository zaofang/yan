// CSV reader yielding records whose text fields borrow the input.
use std::collections::{BTreeMap, HashMap};
use std::io::Read;

const P: i64 = 1_000_000_007;

struct Record<'a> {
    name: &'a str,
    city: &'a str,
    qty: i64,
    price: i64,
    tag: &'a str,
}

struct Reader<'a> {
    lines: std::str::Lines<'a>,
}

impl<'a> Iterator for Reader<'a> {
    type Item = Record<'a>;
    fn next(&mut self) -> Option<Record<'a>> {
        let line = self.lines.next()?;
        let mut f = line.split(',');
        let _id = f.next()?;
        let name = f.next()?;
        let city = f.next()?;
        let qty = f.next()?.parse().ok()?;
        let price = f.next()?.parse().ok()?;
        let tag = f.next()?;
        Some(Record { name, city, qty, price, tag })
    }
}

fn main() {
    let mut src = String::new();
    std::io::stdin().read_to_string(&mut src).unwrap();
    let mut lines = src.lines();
    lines.next();
    let recs: Vec<Record> = Reader { lines }.collect();
    let mut by_city: HashMap<&str, (i64, i64, i64)> = HashMap::new();
    let mut by_tag: HashMap<&str, i64> = HashMap::new();
    let mut h = 0i64;
    for r in &recs {
        let e = by_city.entry(r.city).or_insert((0, 0, 0));
        e.0 += 1;
        e.1 += r.qty;
        e.2 += r.qty * r.price;
        *by_tag.entry(r.tag).or_insert(0) += r.qty;
        for c in r.name.bytes() {
            h = (h * 31 + c as i64) % P;
        }
    }
    let sorted: BTreeMap<&str, (i64, i64, i64)> = by_city.into_iter().collect();
    for (k, (n, q, rev)) in &sorted {
        println!("{k} {n} {q} {rev}");
    }
    let tags: BTreeMap<&str, i64> = by_tag.into_iter().collect();
    for (k, q) in &tags {
        println!("tag {k} {q}");
    }
    println!("records {} namehash {}", recs.len(), h);
}

//! Two queries over generated tables held as columns: revenue by region and month of the orders in a range of days,
//! through a hash join with the customers, and the items ordered most.
use std::io::Read;

#[cfg(fold)]
#[path = "../fold.rs"]
mod fold;
#[cfg(fold)]
use fold::HashMap;
#[cfg(not(fold))]
use std::collections::HashMap;

#[derive(Default)]
struct Orders {
    customer: Vec<i64>,
    item: Vec<i64>,
    qty: Vec<i64>,
    price: Vec<f64>,
    day: Vec<i64>,
}

struct Group {
    region: i64,
    month: i64,
    revenue: f64,
    orders: i64,
}

fn next(x: &mut i64) -> i64 {
    *x = (*x * 1103515245 + 12345) % 2147483648;
    *x / 65536
}

fn orders(n: i64, customers: i64, seed: i64) -> Orders {
    let mut x = seed;
    let mut o = Orders::default();
    for _ in 0..n {
        o.customer.push((next(&mut x) % customers) * 7 + 3);
        o.item.push((next(&mut x) * 32768 + next(&mut x)) % 40000);
        o.qty.push(next(&mut x) % 9 + 1);
        o.price.push((next(&mut x) % 10000) as f64 / 100.0);
        o.day.push(next(&mut x) % 730);
    }
    o
}

fn by_region(o: &Orders, customers: i64) {
    let mut region: HashMap<i64, i64> = HashMap::default();
    for i in 0..customers {
        region.insert(i * 7 + 3, (i * 31) % 25);
    }
    let mut groups: HashMap<i64, Group> = HashMap::default();
    for i in 0..o.day.len() {
        let day = o.day[i];
        if (90..600).contains(&day) {
            let r = region[&o.customer[i]];
            let month = day / 30;
            let g = groups.entry(r * 100 + month).or_insert(Group { region: r, month, revenue: 0.0, orders: 0 });
            g.revenue += o.price[i] * o.qty[i] as f64;
            g.orders += 1;
        }
    }
    let mut out: Vec<Group> = groups.into_values().collect();
    out.sort_by(|a, b| b.revenue.total_cmp(&a.revenue).then((a.region, a.month).cmp(&(b.region, b.month))));
    println!("groups {}", out.len());
    for g in &out[..10] {
        println!("{} {} {:.2} {}", g.region, g.month, g.revenue, g.orders);
    }
}

fn by_item(o: &Orders) {
    let mut totals: HashMap<i64, i64> = HashMap::default();
    for i in 0..o.item.len() {
        *totals.entry(o.item[i]).or_insert(0) += o.qty[i];
    }
    let mut out: Vec<(i64, i64)> = totals.into_iter().collect();
    out.sort_by_key(|&(id, qty)| (-qty, id));
    println!("items {}", out.len());
    for (id, qty) in &out[..10] {
        println!("{id} {qty}");
    }
}

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let words: Vec<i64> = text.split_whitespace().map(|w| w.parse().unwrap()).collect();
    let o = orders(words[0], words[1], words[2]);
    by_region(&o, words[1]);
    by_item(&o);
}

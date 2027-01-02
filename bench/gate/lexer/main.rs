//! Splits a program's text into tokens that are slices of it, then counts the kinds, sums the numbers, hashes every
//! token and finds the commonest name.
use std::io::Read;

#[cfg(fold)]
#[path = "../fold.rs"]
mod fold;
#[cfg(fold)]
use fold::HashMap;
#[cfg(not(fold))]
use std::collections::HashMap;

fn is_digit(c: u8) -> bool {
    c.is_ascii_digit()
}

fn is_word(c: u8) -> bool {
    c.is_ascii_lowercase() || c == b'_' || is_digit(c)
}

/// The end of the token that starts at `at`.
fn token_end(src: &[u8], at: usize) -> usize {
    let c = src[at];
    let mut end = at + 1;
    if is_digit(c) {
        while end < src.len() && is_digit(src[end]) {
            end += 1;
        }
    } else if is_word(c) {
        while end < src.len() && is_word(src[end]) {
            end += 1;
        }
    }
    end
}

fn number(digits: &[u8]) -> i64 {
    digits.iter().fold(0, |v, &c| v * 10 + i64::from(c) - 48)
}

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let src = text.as_bytes();
    let (mut names, mut numbers, mut marks, mut total, mut hash) = (0i64, 0i64, 0i64, 0i64, 0i64);
    let mut seen: HashMap<&[u8], i64> = HashMap::default();
    let mut at = 0;
    while at < src.len() {
        if src[at] == b' ' || src[at] == b'\n' {
            at += 1;
            continue;
        }
        let end = token_end(src, at);
        let token = &src[at..end];
        if is_digit(token[0]) {
            numbers += 1;
            total += number(token);
        } else if is_word(token[0]) {
            names += 1;
            *seen.entry(token).or_insert(0) += 1;
        } else {
            marks += 1;
        }
        for &c in token {
            hash = (hash * 31 + i64::from(c)) % 1000000007;
        }
        hash = (hash * 31 + 7) % 1000000007;
        at = end;
    }
    let (best, top) = seen.iter().map(|(k, v)| (*k, *v)).min_by_key(|&(k, v)| (-v, k)).unwrap_or((b"", 0));
    println!("names {names} numbers {numbers} marks {marks}");
    println!("distinct {} top {} {top}", seen.len(), str::from_utf8(best).unwrap());
    println!("total {total} hash {hash}");
}

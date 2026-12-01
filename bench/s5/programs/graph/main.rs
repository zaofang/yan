// Graph whose nodes live in one Vec arena and whose edges are `&'a Node` references into it;
// BFS from several sources over the references.
use std::cell::RefCell;
use std::collections::VecDeque;

const P: i64 = 1_000_000_007;
const N: usize = 40_000;
const M: usize = 200_000;
const SOURCES: usize = 4;

struct Node<'a> {
    id: usize,
    adj: RefCell<Vec<&'a Node<'a>>>,
}

fn bfs(nodes: &[Node], src: &Node) -> (i64, i64) {
    let mut dist = vec![-1i64; nodes.len()];
    let mut q: VecDeque<&Node> = VecDeque::new();
    dist[src.id] = 0;
    q.push_back(src);
    while let Some(u) = q.pop_front() {
        for v in u.adj.borrow().iter() {
            if dist[v.id] < 0 {
                dist[v.id] = dist[u.id] + 1;
                q.push_back(v);
            }
        }
    }
    let (mut reached, mut h) = (0i64, 0i64);
    for (i, d) in dist.iter().enumerate() {
        if *d >= 0 {
            reached += 1;
            h = (h * 31 + d * 7 + i as i64) % P;
        }
    }
    (reached, h)
}

fn main() {
    let nodes: Vec<Node> = (0..N).map(|id| Node { id, adj: RefCell::new(Vec::new()) }).collect();
    let mut x: i64 = 777;
    for _ in 0..M {
        x = (x * 1103515245 + 12345) % 2147483648;
        let a = ((x / 16) % N as i64) as usize;
        x = (x * 1103515245 + 12345) % 2147483648;
        let b = ((x / 16) % N as i64) as usize;
        nodes[a].adj.borrow_mut().push(&nodes[b]);
    }
    let mut total = 0i64;
    for s in 0..SOURCES {
        let (reached, h) = bfs(&nodes, &nodes[s * 1000]);
        println!("source {} reached {} hash {}", s * 1000, reached, h);
        total = (total + h) % P;
    }
    println!("total {total}");
}

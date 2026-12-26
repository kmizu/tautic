#[derive(Clone, Copy)]
struct Body {
    x: f64,
    y: f64,
    z: f64,
    vx: f64,
    vy: f64,
    vz: f64,
    mass: f64,
}

const fn body(x: f64, y: f64, z: f64, vx: f64, vy: f64, vz: f64, mass: f64) -> Body {
    Body { x, y, z, vx, vy, vz, mass }
}

/// The sun and the four largest planets.
const START: [Body; 5] = [
    body(0.0, 0.0, 0.0, -0.000387663, -0.003265898, 0.0000240100, 39.47841760435743),
    body(4.841431442, -1.160320044, -0.103622044, 0.606326393, 2.811986845, -0.025218361, 0.037693675),
    body(8.343366718, 4.124798564, -0.403523417, -1.010774346, 1.825662371, 0.008415761, 0.011286326),
    body(12.894369562, -15.111151402, -0.223307579, 1.082791006, 0.868713018, -0.010832637, 0.001723724),
    body(15.379697115, -25.919314610, 0.179258773, 0.979090732, 0.594698999, -0.034755956, 0.002033687),
];

/// The speed of `b` after the other bodies pulled it.
fn pulled<'a>(b: &Body, others: impl Iterator<Item = &'a Body>) -> (f64, f64, f64) {
    others.fold((b.vx, b.vy, b.vz), |(vx, vy, vz), o| {
        let (dx, dy, dz) = (o.x - b.x, o.y - b.y, o.z - b.z);
        let square = dx * dx + dy * dy + dz * dz;
        if square == 0.0 {
            return (vx, vy, vz);
        }
        let force = 0.01 * o.mass / (square * square.sqrt());
        (vx + dx * force, vy + dy * force, vz + dz * force)
    })
}

fn potential(b: &Body, o: &Body) -> f64 {
    let (dx, dy, dz) = (b.x - o.x, b.y - o.y, b.z - o.z);
    b.mass * o.mass / (dx * dx + dy * dy + dz * dz).sqrt()
}

fn kinetic(b: &Body) -> f64 {
    0.5 * b.mass * (b.vx * b.vx + b.vy * b.vy + b.vz * b.vz)
}

struct Node {
    body: Body,
    next: List,
}
type List = Option<Box<Node>>;

fn iter(list: &List) -> impl Iterator<Item = &Node> {
    std::iter::successors(list.as_deref(), |n| n.next.as_deref())
}

fn step(bodies: &List) -> List {
    let mut result = None;
    let mut end = &mut result;
    for Node { body: b, .. } in iter(bodies) {
        let (vx, vy, vz) = pulled(b, iter(bodies).map(|n| &n.body));
        let moved = body(b.x + 0.01 * vx, b.y + 0.01 * vy, b.z + 0.01 * vz, vx, vy, vz, b.mass);
        end = &mut end.insert(Box::new(Node { body: moved, next: None })).next;
    }
    result
}

fn energy(bodies: &List) -> f64 {
    iter(bodies).fold(0.0, |sum, n| {
        iter(&n.next).fold(sum + kinetic(&n.body), |sum, o| sum - potential(&n.body, &o.body))
    })
}

fn size() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

fn main() {
    let mut bodies = START.iter().rev().fold(None, |next, b| Some(Box::new(Node { body: *b, next })));
    for _ in 0..size() {
        bodies = step(&bodies);
    }
    println!("{:.9}", energy(&bodies));
}

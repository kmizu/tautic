struct Counts<'a> {
    word: &'a str,
    n: i64,
    next: Option<Box<Counts<'a>>>,
}

fn main() {
    let text = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let mut rest = text.as_str();
    let mut list: Option<Box<Counts>> = None;
    while let Some((word, more)) = rest.split_once(' ') {
        rest = more;
        let mut p = &mut list;
        while p.as_ref().is_some_and(|c| c.word != word) {
            p = &mut p.as_mut().unwrap().next;
        }
        p.get_or_insert_with(|| Box::new(Counts { word, n: 0, next: None })).n += 1;
    }
    let (mut distinct, mut most) = (0, 0);
    let mut p = &list;
    while let Some(c) = p {
        distinct += 1;
        most = most.max(c.n);
        p = &c.next;
    }
    println!("{distinct} {most}");
}

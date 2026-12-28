//! `tautic-elab --pack DIRECTORY IMAGE` makes an image of the checked library.
//!
//! `tautic-elab [--library IMAGE] [--places] FILE...` checks files and tells the errors and the time. With `--places`, the
//! terms remember where they were written. Neither option may change an answer.

use std::path::Path;
use std::sync::Arc;
use std::time::Instant;
use tautic_elab::{Elab, image};

fn main() {
    let mut files: Vec<String> = std::env::args().skip(1).collect();
    if files.first().is_some_and(|a| a == "--pack") {
        let made = image::make(Path::new(&files[1])).unwrap_or_else(|e| panic!("{e}"));
        std::fs::write(&files[2], &made).expect("the image");
        return println!("{}: {} bytes", files[2], made.len());
    }
    let places = files.iter().position(|a| a == "--places").map(|i| files.remove(i)).is_some();
    let image: Option<Arc<[u8]>> = files.iter().position(|a| a == "--library").map(|i| {
        files.remove(i);
        std::fs::read(files.remove(i)).expect("an image").into()
    });
    let mut failed = false;
    for file in &files {
        failed |= Elab::run(|e| {
            e.places.wanted = places;
            assert!(image.clone().is_none_or(|i| e.use_library(i)), "an image of this version");
            check(e, file)
        });
    }
    std::process::exit(failed as i32);
}

fn check(e: &mut Elab, file: &str) -> bool {
    e.files.paths = vec![".".into(), "stdlib".into()];
    let start = Instant::now();
    let errors = e.check_program(Path::new(file), None).err().unwrap_or_default();
    let time = start.elapsed().as_secs_f64() * 1e3;
    for d in &errors {
        let p = &d.problem;
        let place = match e.sources.get(p.file as usize) {
            Some(source) => {
                let (line, column) = source.place(p.span.start);
                format!("{}:{line}:{column}", source.path)
            }
            None => file.to_owned(),
        };
        println!("{place}: {} {}", p.code, p.message);
        [("expected", &d.expected), ("found", &d.found), ("hint", &p.hint)]
            .into_iter()
            .filter_map(|(what, text)| Some((what, text.as_ref()?)))
            .for_each(|(what, text)| println!("    {what}: {text}"));
    }
    println!("{file}: {} declarations, {} errors, {time:.1} ms", e.env.order.len(), errors.len());
    !errors.is_empty()
}

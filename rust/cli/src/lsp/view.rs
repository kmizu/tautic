//! The goals in one text, for a page that asks for them.

use super::bench::World;
use super::document::Doc;
use crate::packages::Store;
use std::path::{Path, PathBuf};
use tautic_elab::json::Json;

pub struct ProofView(Doc);

impl ProofView {
    pub fn new(file: &str, text: &str, paths: &[PathBuf]) -> ProofView {
        let packages = Store::default().of(Path::new(file));
        let mut doc = Doc::new(file, file.into(), String::new());
        doc.check(text.into(), &World { paths, overrides: Default::default(), packages });
        ProofView(doc)
    }

    pub fn is_of(&self, file: &str, text: &str) -> bool {
        self.0.file == file && self.0.text == text
    }

    pub fn at(&mut self, line: u32, col: u32) -> Option<Json> {
        self.0.proof(line, col)
    }
}

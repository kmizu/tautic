//! Numbers for names and for the contents of strings.
//!
//! Long strings lie in shared buffers with room at both ends, so a string that grows step by step
//! doesn't leave a copy of itself behind at each step.

use crate::term::{Fast, Mix, Name};
use std::hash::Hasher;
use std::ops::Range;

/// The length in bytes from which strings share buffers.
const LONG: usize = 256;

#[derive(Clone)]
enum Text {
    Short(Box<str>),
    Long { buffer: u32, range: Range<usize> },
}

/// The bytes in `used` belong to strings and never change again.
#[derive(Clone)]
struct Buffer {
    bytes: Vec<u8>,
    used: Range<usize>,
}

/// Equal strings have equal numbers.
#[derive(Clone, Default)]
pub struct Names {
    ids: Fast<Box<str>, Name>,
    /// The long strings with each hash.
    long: Fast<u64, Vec<Name>>,
    all: Vec<Text>,
    buffers: Vec<Buffer>,
}

impl Names {
    pub fn id(&mut self, s: &str) -> Name {
        if s.len() >= LONG {
            let hash = hash(s.as_bytes());
            return self.find_long(hash, s.as_bytes()).unwrap_or_else(|| {
                self.buffers.push(Buffer { bytes: s.into(), used: 0..s.len() });
                self.add_long(hash, self.buffers.len() as u32 - 1, 0..s.len())
            });
        }
        if let Some(&n) = self.ids.get(s) {
            return n;
        }
        let n = self.add(Text::Short(s.into()));
        self.ids.insert(s.into(), n);
        n
    }

    /// The number of the string `left` followed by `right`.
    pub fn concat(&mut self, left: Name, right: Name) -> Name {
        let (l, r) = (self.get(left), self.get(right));
        let len = l.len() + r.len();
        if l.is_empty() {
            return right;
        }
        if r.is_empty() {
            return left;
        }
        if len < LONG {
            let both = [l, r].concat();
            return self.id(&both);
        }
        // Next to one of the two, if there is room.
        if let Some(Text::Long { buffer, range }) = self.all.get(right as usize) {
            let (at, b) = (*buffer, &self.buffers[*buffer as usize]);
            if range.start == b.used.start && range.start >= l.len() {
                let (range, added) = (range.start - l.len()..range.end, l.to_owned());
                return self.grown(at, range.clone(), range.start, &added);
            }
        }
        if let Some(Text::Long { buffer, range }) = self.all.get(left as usize) {
            let (at, b) = (*buffer, &self.buffers[*buffer as usize]);
            if range.end == b.used.end && b.bytes.len() - range.end >= r.len() {
                let (range, added) = (range.start..range.end + r.len(), r.to_owned());
                return self.grown(at, range.clone(), range.end - added.len(), &added);
            }
        }
        // The longer one is the one that grows.
        let start = if r.len() >= l.len() { len } else { 0 };
        let mut bytes = vec![0; 2 * len];
        bytes[start..start + l.len()].copy_from_slice(l.as_bytes());
        bytes[start + l.len()..start + len].copy_from_slice(r.as_bytes());
        let range = start..start + len;
        let hash = hash(&bytes[range.clone()]);
        if let Some(n) = self.find_long(hash, &bytes[range.clone()]) {
            return n;
        }
        self.buffers.push(Buffer { bytes, used: range.clone() });
        self.add_long(hash, self.buffers.len() as u32 - 1, range)
    }

    /// The string at `range` of a buffer, once `added` is written into the free room at `at`.
    fn grown(&mut self, buffer: u32, range: Range<usize>, at: usize, added: &str) -> Name {
        let b = &mut self.buffers[buffer as usize];
        b.bytes[at..at + added.len()].copy_from_slice(added.as_bytes());
        let b = &self.buffers[buffer as usize];
        let text = &b.bytes[range.clone()];
        let hash = hash(text);
        if let Some(n) = self.find_long(hash, text) {
            return n; // What was written stays free room.
        }
        let used = &mut self.buffers[buffer as usize].used;
        *used = used.start.min(range.start)..used.end.max(range.end);
        self.add_long(hash, buffer, range)
    }

    /// The number of the bytes `part` of the string `n`, which must begin and end between characters.
    pub fn part(&mut self, n: Name, part: Range<usize>) -> Name {
        let s = &self.get(n)[part.clone()];
        if s.len() >= LONG
            && let Text::Long { buffer, range } = &self.all[n as usize]
        {
            let hash = hash(s.as_bytes());
            let (buffer, start) = (*buffer, range.start);
            return match self.find_long(hash, s.as_bytes()) {
                Some(n) => n,
                None => self.add_long(hash, buffer, start + part.start..start + part.end),
            };
        }
        let s = s.to_owned();
        self.id(&s)
    }

    fn add(&mut self, text: Text) -> Name {
        self.all.push(text);
        self.all.len() as Name - 1
    }

    fn add_long(&mut self, hash: u64, buffer: u32, range: Range<usize>) -> Name {
        let n = self.add(Text::Long { buffer, range });
        self.long.entry(hash).or_default().push(n);
        n
    }

    fn find_long(&self, hash: u64, s: &[u8]) -> Option<Name> {
        self.long.get(&hash)?.iter().copied().find(|&n| self.get(n).as_bytes() == s)
    }

    /// The number of `s`, if it has one.
    pub fn find(&self, s: &str) -> Option<Name> {
        if s.len() >= LONG { self.find_long(hash(s.as_bytes()), s.as_bytes()) } else { self.ids.get(s).copied() }
    }

    pub fn get(&self, n: Name) -> &str {
        match self.all.get(n as usize) {
            None => "?",
            Some(Text::Short(s)) => s,
            Some(Text::Long { buffer, range }) => {
                std::str::from_utf8(&self.buffers[*buffer as usize].bytes[range.clone()]).expect("strings are made of whole strings")
            }
        }
    }

    pub fn len(&self) -> usize {
        self.all.len()
    }

    pub fn is_empty(&self) -> bool {
        self.all.is_empty()
    }
}

fn hash(bytes: &[u8]) -> u64 {
    let mut h = Mix::default();
    h.write(bytes);
    h.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strings_that_grow_or_shrink_keep_their_numbers_and_share_room() {
        let mut names = Names::default();
        let piece = names.id("añ𝄞0");
        let (mut front, mut back) = (names.id(""), names.id(""));
        let mut all = vec![];
        for i in 0..3000 {
            front = names.concat(piece, front);
            back = names.concat(back, piece);
            assert_eq!(front, back);
            assert_eq!(names.get(front).len(), 8 * (i + 1));
            all.push(front);
        }
        let room: usize = names.buffers.iter().map(|b| b.bytes.len()).sum();
        assert!(room < 40 * 8 * 3000, "{room}");
        for (i, &n) in all.iter().enumerate() {
            let text = "añ𝄞0".repeat(i + 1);
            assert_eq!(names.get(n), text);
            assert_eq!((names.find(&text), names.id(&text)), (Some(n), n));
        }
        let buffers = names.buffers.len();
        for from in (0..3000).rev() {
            assert_eq!(names.part(front, 8 * from..8 * 3000), all[2999 - from]);
        }
        let rest = names.part(front, 1..8 * 3000);
        assert_eq!(names.get(rest), &names.get(front)[1..]);
        assert_eq!(names.buffers.len(), buffers);
    }

    #[test]
    fn two_ways_to_go_on_from_one_string_do_not_disturb_each_other() {
        let mut names = Names::default();
        let long = names.id(&"x".repeat(1000));
        let [a, b] = ["a", "b"].map(|s| names.id(s));
        let start = names.concat(a, long);
        let made = [names.concat(a, start), names.concat(b, start), names.concat(start, a), names.concat(start, b)];
        let x = "x".repeat(1000);
        let wanted = [format!("aa{x}"), format!("ba{x}"), format!("a{x}a"), format!("a{x}b")];
        assert_eq!(made.map(|n| names.get(n).to_owned()), wanted);
        assert_eq!(names.get(start), format!("a{x}"));
    }
}

//! Lists that lie one after the other in one array.

use std::marker::PhantomData;

/// A list in a [`Pool`]: where it begins and how long it is.
pub struct Seq<T> {
    start: u32,
    len: u32,
    of: PhantomData<fn() -> T>,
}

impl<T> Clone for Seq<T> {
    fn clone(&self) -> Seq<T> {
        *self
    }
}
impl<T> Copy for Seq<T> {}
impl<T> PartialEq for Seq<T> {
    fn eq(&self, other: &Seq<T>) -> bool {
        (self.start, self.len) == (other.start, other.len)
    }
}
impl<T> Eq for Seq<T> {}
impl<T> Default for Seq<T> {
    fn default() -> Seq<T> {
        Seq { start: 0, len: 0, of: PhantomData }
    }
}
impl<T> std::fmt::Debug for Seq<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{}..{}", self.start, self.start + self.len)
    }
}

impl<T> Seq<T> {
    pub fn len(self) -> usize {
        self.len as usize
    }
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
    /// The positions for [`Pool::at`], which let the owner of the pool change in between.
    pub fn iter(self) -> std::ops::Range<usize> {
        self.start as usize..(self.start + self.len) as usize
    }
    /// The list without its first `n` elements.
    pub fn skip(self, n: usize) -> Seq<T> {
        let n = (n as u32).min(self.len);
        Seq { start: self.start + n, len: self.len - n, of: PhantomData }
    }
}

#[derive(Clone)]
pub struct Pool<T>(Vec<T>);

impl<T> Default for Pool<T> {
    fn default() -> Pool<T> {
        Pool(Vec::new())
    }
}

impl<T> Pool<T> {
    pub fn add(&mut self, items: impl IntoIterator<Item = T>) -> Seq<T> {
        let start = self.0.len() as u32;
        self.0.extend(items);
        Seq { start, len: self.0.len() as u32 - start, of: PhantomData }
    }
    pub fn get(&self, seq: Seq<T>) -> &[T] {
        &self.0[seq.iter()]
    }
    pub fn clear(&mut self) {
        self.0.clear();
    }
}

impl<T: Copy> Pool<T> {
    pub fn at(&self, i: usize) -> T {
        self.0[i]
    }
}

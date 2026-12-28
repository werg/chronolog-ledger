//! What every module here has beside its own code: where it takes its memory from, and the two functions that Chronolog's runner calls.
//!
//! **Each call begins with the memory that the module was compiled with, and an instance whose memory has grown is thrown away** (Chronolog's docs/BATCH_PROGRAMS.md).
//! So a module begins with little, has room in it for an ordinary call, and grows only for a large one. `build.sh` keeps its stack small for the same reason.
use std::alloc::{GlobalAlloc, Layout};
use std::cell::{Cell, UnsafeCell};

/// Makes `answer`, from the bytes of a question to those of the answer, the door of a module.
#[macro_export]
macro_rules! door {
    ($answer:expr) => {
        #[cfg(target_arch = "wasm32")]
        #[global_allocator]
        static __ROOM: $crate::Room = $crate::Room::new();
        #[derive(Default)]
        struct __Held {
            message: Vec<u8>,
            answer: Vec<u8>,
        }
        std::thread_local! {
            static __HELD: std::cell::RefCell<__Held> = std::cell::RefCell::default();
        }
        #[no_mangle]
        pub extern "C" fn alloc(len: u32) -> *mut u8 {
            __HELD.with_borrow_mut(|h| {
                h.message = vec![0; len as usize];
                h.message.as_mut_ptr()
            })
        }
        #[no_mangle]
        pub extern "C" fn call(_: *const u8, _: u32) -> u64 {
            __HELD.with_borrow_mut(|h| {
                let message = std::mem::take(&mut h.message);
                h.answer = $answer(&message);
                (h.answer.as_ptr() as u64) << 32 | h.answer.len() as u64
            })
        }
    };
}

/// What an ordinary call needs. A larger one grows the memory.
const ARENA: usize = 128 << 10;
/// Pieces are as large as a power of two, from 16 bytes on, so that what is given back fits what is asked next, and a list that grows seldom moves.
const SMALLEST: u32 = 4;

#[repr(align(16))]
struct Arena(UnsafeCell<[u8; ARENA]>);
pub struct Room {
    arena: Arena,
    /// From where to where nothing was given out yet.
    free: Cell<(usize, usize)>,
    /// The first piece of each size that was given back. In each stands where the next one is.
    back: [Cell<usize>; 32],
}
// A module has one thread
unsafe impl Sync for Room {}

impl Room {
    #[allow(clippy::new_without_default)]
    pub const fn new() -> Self {
        Self { arena: Arena(UnsafeCell::new([0; ARENA])), free: Cell::new((0, 0)), back: [const { Cell::new(0) }; 32] }
    }
    /// Which power of two holds it.
    fn class(layout: Layout) -> u32 {
        (usize::BITS - (layout.size().max(layout.align()) - 1).leading_zeros()).max(SMALLEST)
    }
    fn fresh(&self, size: usize) -> *mut u8 {
        let (mut at, mut end) = self.free.get();
        if end == 0 {
            at = self.arena.0.get() as usize;
            end = at + ARENA;
        }
        // A piece lies at a multiple of 16 at least, and one that has to lie better at one of its own size
        if size > end - at {
            (at, end) = match grow(size) {
                Some(more) => more,
                None => return std::ptr::null_mut(),
            };
        }
        self.free.set((at + size, end));
        at as *mut u8
    }
}

#[cfg(target_arch = "wasm32")]
fn grow(size: usize) -> Option<(usize, usize)> {
    let pages = size.div_ceil(1 << 16);
    // As much again as there is, so that many small pieces don't ask each time; if that is too much, only what is needed
    [pages.max(core::arch::wasm32::memory_size(0)), pages].into_iter().find_map(|n| match core::arch::wasm32::memory_grow(0, n) {
        usize::MAX => None,
        old => Some((old << 16, (old + n) << 16)),
    })
}
#[cfg(not(target_arch = "wasm32"))]
fn grow(_: usize) -> Option<(usize, usize)> {
    None
}

unsafe impl GlobalAlloc for Room {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let class = Self::class(layout);
        // Nothing here has to lie at more than 16. Whoever wants that gets nothing, and not a wrong place
        if class > 31 || layout.align() > 16 {
            return std::ptr::null_mut();
        }
        let first = self.back[class as usize].get();
        if first == 0 {
            return self.fresh(1 << class);
        }
        self.back[class as usize].set(*(first as *const usize));
        first as *mut u8
    }
    unsafe fn dealloc(&self, piece: *mut u8, layout: Layout) {
        let list = &self.back[Self::class(layout) as usize];
        *(piece as *mut usize) = list.get();
        list.set(piece as usize);
    }
    unsafe fn realloc(&self, piece: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let wanted = Layout::from_size_align_unchecked(size, layout.align());
        if Self::class(wanted) == Self::class(layout) {
            return piece;
        }
        let to = self.alloc(wanted);
        if !to.is_null() {
            std::ptr::copy_nonoverlapping(piece, to, layout.size().min(size));
            self.dealloc(piece, layout);
        }
        to
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gives_a_piece_once_and_again_after_it_came_back() {
        let room = Box::new(Room::new());
        let of = |size| Layout::from_size_align(size, 8).unwrap();
        unsafe {
            let pieces: Vec<_> = [1, 16, 17, 100, 4096].map(|n| (n, room.alloc(of(n)))).into();
            for (i, &(n, p)) in pieces.iter().enumerate() {
                assert_eq!(p as usize % 16, 0);
                std::ptr::write_bytes(p, i as u8 + 1, n);
            }
            for (i, &(n, p)) in pieces.iter().enumerate() {
                assert!((0..n).all(|k| *p.add(k) == i as u8 + 1));
            }
            room.dealloc(pieces[3].1, of(100));
            assert_eq!(room.alloc(of(65)), pieces[3].1);
            assert_ne!(room.alloc(of(65)), pieces[3].1);
        }
    }

    #[test]
    fn a_piece_that_grows_keeps_what_is_in_it() {
        let room = Box::new(Room::new());
        let of = |size| Layout::from_size_align(size, 1).unwrap();
        unsafe {
            let p = room.alloc(of(20));
            std::ptr::write_bytes(p, 7, 20);
            assert_eq!(room.realloc(p, of(20), 32), p);
            let q = room.realloc(p, of(32), 5000);
            assert!(q != p && (0..20).all(|k| *q.add(k) == 7));
            assert_eq!(room.alloc(of(30)), p);
        }
    }

    #[test]
    fn says_so_when_there_is_no_more() {
        let room = Box::new(Room::new());
        let half = Layout::from_size_align(ARENA / 2, 8).unwrap();
        unsafe {
            assert!(!room.alloc(half).is_null() && !room.alloc(half).is_null());
            assert!(room.alloc(half).is_null());
            assert!(room.alloc(Layout::from_size_align(64, 32).unwrap()).is_null());
        }
    }
}

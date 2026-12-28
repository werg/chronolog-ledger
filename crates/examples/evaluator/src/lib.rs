//! Scores a candidate on tasks that nobody else gets to see (Spec 25). It is no contract but a program that Chronolog runs as a process, and whose run is
//! proved with everything hidden but the program, what it may do, how it ended, what it took and the one line it prints.
//!
//! **Whoever runs it chooses the input, so it prints the hash of all that the score rests on,** worked out here: the tasks, the candidate as it was
//! handed in, and the key that opened it. It asks for nothing else: no file, no argument, no clock.
//!
//! Input: the length of the tasks (`u32`), the tasks, the length of the candidate, the candidate, and 32 bytes of a key or none. All numbers are little-endian.
/// The ledger's own, by file and not by crate: whatever else changes there leaves this module's bytes alone, and the proofs of its runs with them.
#[path = "../../../book/src/sha256.rs"]
mod sha256;
use sha256::hash;

/// The most a score can be: every task solved.
const ALL: u64 = 1_000_000;

fn numbers(bytes: &[u8]) -> impl Iterator<Item = i64> + '_ {
    bytes.as_chunks::<4>().0.iter().map(|four| i64::from(i32::from_le_bytes(*four)))
}
/// A part with its length before it, and what comes after.
fn part(from: &[u8]) -> Option<(&[u8], &[u8])> {
    let (len, rest) = from.split_at_checked(4)?;
    rest.split_at_checked(u32::from_le_bytes(len.try_into().ok()?) as usize)
}
fn hex(bytes: &[u8]) -> String {
    let digit = |n: u8| char::from(if n < 10 { b'0' + n } else { b'a' - 10 + n });
    bytes.iter().flat_map(|b| [digit(b >> 4), digit(b & 15)]).collect()
}
/// What `to_string` gives. That one brings all of Rust's formatting along, and a proof pays for each byte of the program.
fn decimal(n: u64) -> String {
    let mut text = if n < 10 { String::new() } else { decimal(n / 10) };
    text.push(char::from(b'0' + (n % 10) as u8));
    text
}

/// Opens or closes a candidate: SHA-256 of the key and a counter as a stream. A key is for one candidate, and what was changed on the way has another hash.
pub fn sealed(key: &[u8; 32], text: &[u8]) -> Vec<u8> {
    text.chunks(32).zip(0u32..).flat_map(|(chunk, n)| {
        let pad = hash(&[&key[..], &n.to_le_bytes()].concat());
        chunk.iter().zip(pad).map(|(a, b)| a ^ b).collect::<Vec<u8>>()
    }).collect()
}

/// The tasks: 32 random bytes, so that nobody finds few and short tasks by their hash; how many numbers each has; and for each those numbers and 1 or 0.
/// The candidate: a weight for each number and one more that is added. It says 1 if that comes to 0 or more. In parts per million of the tasks, rounded down.
fn score(tasks: &[u8], candidate: &[u8]) -> Option<u64> {
    let (width, tasks) = tasks.get(32..)?.split_at_checked(4)?;
    let width = u32::from_le_bytes(width.try_into().ok()?) as usize;
    if width == 0 || width > 64 || candidate.len() != 4 * (width + 1) || tasks.is_empty() || !tasks.len().is_multiple_of(4 * (width + 1)) {
        return None;
    }
    let (weights, added) = candidate.split_at_checked(4 * width)?;
    let added = numbers(added).next()?;
    let (mut all, mut solved) = (0, 0);
    for task in tasks.chunks(4 * (width + 1)) {
        let (given, answer) = task.split_at_checked(4 * width)?;
        // 64 products of two 32-bit numbers can pass what 64 bits hold
        let sum = numbers(given).zip(numbers(weights)).fold(i128::from(added), |sum, (x, w)| sum + i128::from(x * w));
        all += 1;
        solved += u64::from(i64::from(sum >= 0) == numbers(answer).next()?);
    }
    (solved * ALL).checked_div(all)
}

/// The line it prints, or nothing if the input has no such form.
pub fn evaluate(input: &[u8]) -> Option<String> {
    let (tasks, rest) = part(input)?;
    let (candidate, key) = part(rest)?;
    let (opened, commitment) = match key {
        [] => (candidate.to_vec(), String::from("null")),
        key => {
            let key: &[u8; 32] = key.try_into().ok()?;
            (sealed(key, candidate), ["\"", &hex(&hash(key)), "\""].concat())
        }
    };
    let ppm = score(tasks, &opened)?;
    Some([
        "{\"candidateRefHex\":\"", &hex(&hash(candidate)), "\",\"keyCommitmentHex\":", &commitment, ",\"scorePpm\":", &decimal(ppm),
        ",\"suiteRootHex\":\"", &hex(&hash(tasks)), "\"}",
    ].concat())
}

#[cfg(target_arch = "wasm32")]
mod process {
    #[repr(C)]
    struct Vector {
        at: *const u8,
        len: usize,
    }
    #[link(wasm_import_module = "wasi_snapshot_preview1")]
    extern "C" {
        fn fd_read(fd: u32, vectors: *const Vector, count: u32, read: *mut u32) -> u32;
        fn fd_write(fd: u32, vectors: *const Vector, count: u32, written: *mut u32) -> u32;
        fn proc_exit(code: u32) -> !;
    }
    #[no_mangle]
    pub extern "C" fn _start() {
        let (mut input, mut buffer) = (Vec::new(), [0u8; 4096]);
        loop {
            let mut n = 0u32;
            let into = Vector { at: buffer.as_mut_ptr(), len: buffer.len() };
            // SAFETY: `into` is the buffer, and `n` outlives the call
            if unsafe { fd_read(0, &into, 1, &mut n) } != 0 { unsafe { proc_exit(2) } }
            if n == 0 { break }
            input.extend_from_slice(buffer.get(..n as usize).unwrap_or_default());
        }
        let Some(line) = super::evaluate(&input) else { unsafe { proc_exit(1) } };
        let mut left = line.as_bytes();
        while !left.is_empty() {
            let mut n = 0u32;
            let from = Vector { at: left.as_ptr(), len: left.len() };
            // SAFETY: `from` is what is left of the line, and `n` outlives the call
            if unsafe { fd_write(1, &from, 1, &mut n) } != 0 || n == 0 { unsafe { proc_exit(2) } }
            left = left.get(n as usize..).unwrap_or_default();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bytes(of: &[i32]) -> Vec<u8> { of.iter().flat_map(|n| n.to_le_bytes()).collect() }
    fn input(tasks: &[u8], candidate: &[u8], key: &[u8]) -> Vec<u8> {
        [&(tasks.len() as u32).to_le_bytes()[..], tasks, &(candidate.len() as u32).to_le_bytes(), candidate, key].concat()
    }
    /// Is the first number at least the second? The last task has the wrong answer for whoever goes by that.
    fn tasks() -> Vec<u8> { [vec![7u8; 32], bytes(&[2]), bytes(&[3, 1, 1, 1, 3, 0, 5, 5, 1, 2, 1, 0])].concat() }

    #[test]
    fn counts_the_tasks_that_were_solved_and_says_what_it_went_by() {
        let good = bytes(&[1, -1, 0]);
        let line = evaluate(&input(&tasks(), &good, &[])).unwrap();
        assert_eq!(line, format!("{{\"candidateRefHex\":\"{}\",\"keyCommitmentHex\":null,\"scorePpm\":750000,\"suiteRootHex\":\"{}\"}}", hex(&hash(&good)), hex(&hash(&tasks()))));
        // One that always says no: only two of the four are so
        assert!(evaluate(&input(&tasks(), &bytes(&[0, 0, -1]), &[])).unwrap().contains(":500000,"));
    }
    #[test]
    fn opens_a_candidate_with_its_key_and_names_the_candidate_as_it_was_handed_in() {
        let (key, good) = ([9u8; 32], bytes(&[1, -1, 0]));
        let closed = sealed(&key, &good);
        let line = evaluate(&input(&tasks(), &closed, &key)).unwrap();
        for part in [format!("\"candidateRefHex\":\"{}\"", hex(&hash(&closed))), format!("\"keyCommitmentHex\":\"{}\"", hex(&hash(&key))), ":750000,".into()] {
            assert!(line.contains(&part), "{line}");
        }
        assert_ne!(closed, good);
        assert_eq!(sealed(&key, &closed), good);
    }
    #[test]
    fn the_largest_numbers_do_not_go_round() {
        let tasks = [vec![0u8; 32], bytes(&[64]), bytes(&[[i32::MIN; 64].as_slice(), &[1]].concat())].concat();
        assert!(evaluate(&input(&tasks, &bytes(&[i32::MIN; 65]), &[])).unwrap().contains(":1000000,"));
    }
    #[test]
    fn says_nothing_of_an_input_of_another_form() {
        let (tasks, good) = (tasks(), bytes(&[1, -1, 0]));
        let whole = input(&tasks, &good, &[]);
        for bad in [&whole[..whole.len() - 1], &[], &input(&tasks, &good, &[1; 31])[..], &input(&tasks[..36], &good, &[]), &input(&tasks, &good[..8], &[]), &input(&tasks[..tasks.len() - 4], &good, &[])] {
            assert_eq!(evaluate(bad), None);
        }
    }
}

//! One CRL request per input line and one response per output line, both lowercase hex: the native
//! side of conformance/native-parity.test.ts. An empty line is a request the host never placed.
use std::io::{self, BufRead, Write};

fn decode(line: &str) -> Vec<u8> {
    (0..line.len() / 2)
        .map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).expect("hex"))
        .collect()
}

fn main() -> io::Result<()> {
    let mut out = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let line = line?;
        let request = (!line.is_empty()).then(|| decode(&line));
        for byte in crl_core::respond(request.as_deref()) {
            write!(out, "{byte:02x}")?;
        }
        writeln!(out)?;
    }
    Ok(())
}

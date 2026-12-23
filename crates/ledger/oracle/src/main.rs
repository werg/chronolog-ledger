//! `ledger-oracle <command>`: one request a line on standard input, in hex; one answer a line.
use std::io::{self, BufRead, Write};

fn main() -> io::Result<()> {
    let command = std::env::args().nth(1).unwrap_or_default();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line?;
        if line.is_empty() {
            continue;
        }
        match ledger_oracle::answer(&command, line.as_bytes()) {
            Some(answer) => writeln!(out, "{answer}")?,
            None => {
                writeln!(out, "{{\"error\":\"oracle:request\"}}")?;
                out.flush()?;
                std::process::exit(1);
            }
        }
    }
    out.flush()
}

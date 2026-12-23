//! `ledger-oracle <command>`: one request a line on standard input, in hex; one answer a line. With `messages` the lines are what a host
//! sends to one instance of the program, and the answers are the program's, in hex.
use std::io::{self, BufRead, Write};

fn main() -> io::Result<()> {
    let command = std::env::args().nth(1).unwrap_or_default();
    let mut program = ledger::program::Program::default();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line?;
        if line.is_empty() {
            continue;
        }
        let answer = match command.as_str() {
            "messages" => ledger_oracle::unhex(line.as_bytes()).map(|message| ledger::ids::hex(&program.call(&message))),
            _ => ledger_oracle::answer(&command, line.as_bytes()),
        };
        match answer {
            // Whoever talks to a program waits for each answer
            Some(answer) => {
                writeln!(out, "{answer}")?;
                out.flush()?;
            }
            None => {
                writeln!(out, "{{\"error\":\"oracle:request\"}}")?;
                out.flush()?;
                std::process::exit(1);
            }
        }
    }
    out.flush()
}

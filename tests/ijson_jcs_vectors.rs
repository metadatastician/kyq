// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
//! The ijson-jcs differential vectors, run through kyq's `ijson-jcs`
//! personality (the binary invoked under that name).
//!
//! The vectors are vendored byte for byte from hyperpolymath/ijson-jcs
//! (`conformance/ijson-jcs/`, revision in `PIN`). Their sha256 manifest is
//! checked first, so a vector cannot be edited to match a regression. The
//! negative controls show the harness can fail: a tampered vector breaks the
//! manifest, and plain `kyq` (which is not the personality) does not pass.
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const EXPECTED_VECTORS: usize = 24;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("conformance/ijson-jcs")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Names of manifest entries whose bytes differ from the recorded sha256,
/// plus files present on disk but absent from the manifest.
fn manifest_problems(dir: &Path) -> Vec<String> {
    let manifest = fs::read_to_string(dir.join("vectors.sha256")).unwrap();
    let mut listed = Vec::new();
    let mut problems = Vec::new();
    for line in manifest.lines() {
        let (digest, name) = line.split_once("  ").expect("sha256sum line");
        listed.push(name.to_owned());
        match fs::read(dir.join(name)) {
            Ok(bytes) if hex(&Sha256::digest(&bytes)) == digest => {}
            Ok(_) => problems.push(format!("changed: {name}")),
            Err(_) => problems.push(format!("missing: {name}")),
        }
    }
    for entry in fs::read_dir(dir.join("vectors")).unwrap() {
        let entry = entry.unwrap();
        for file in fs::read_dir(entry.path()).unwrap() {
            let name = format!(
                "vectors/{}/{}",
                entry.file_name().to_string_lossy(),
                file.unwrap().file_name().to_string_lossy()
            );
            if !listed.contains(&name) {
                problems.push(format!("unlisted: {name}"));
            }
        }
    }
    problems
}

/// A copy of the kyq binary under `name`, in a fresh directory.
fn binary_named(dir: &Path, name: &str) -> PathBuf {
    let target = dir.join(name);
    fs::copy(env!("CARGO_BIN_EXE_kyq"), &target).unwrap();
    target
}

/// Spawn, retrying while a just-copied executable is still held open for
/// writing by a concurrent test thread (ETXTBSY on Linux).
fn spawn(command: &mut Command) -> std::process::Child {
    for _ in 0..50 {
        match command.spawn() {
            Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => {
                std::thread::sleep(std::time::Duration::from_millis(40));
            }
            other => return other.unwrap(),
        }
    }
    command.spawn().unwrap()
}

fn read_opt(dir: &Path, name: &str) -> Option<Vec<u8>> {
    fs::read(dir.join(name)).ok()
}

/// Run every vector against `binary`; return one line per mismatch.
fn run_vectors(binary: &Path, vectors: &Path) -> Vec<String> {
    let mut failures = Vec::new();
    let mut cases: Vec<_> = fs::read_dir(vectors)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    cases.sort();
    for case in cases {
        let id = case.file_name().unwrap().to_string_lossy().into_owned();
        let cmd = String::from_utf8(fs::read(case.join("cmd")).unwrap()).unwrap();
        let words: Vec<&str> = cmd.split_whitespace().collect();
        let name = read_opt(&case, "filename")
            .map(|b| String::from_utf8(b).unwrap().trim().to_owned())
            .unwrap_or_else(|| "case.json".to_owned());
        let stdin = fs::read(case.join("stdin")).unwrap();
        let work = scratch(&id);
        let stdin_mode = matches!(words[0], "canon" | "jsonld");
        let mut command = Command::new(binary);
        command
            .current_dir(&work)
            .args(&words)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if stdin_mode {
            // no file argument
        } else {
            fs::write(work.join(&name), &stdin).unwrap();
            command.arg(&name);
        }
        let mut child = spawn(&mut command);
        let mut pipe = child.stdin.take().unwrap();
        if stdin_mode {
            let _ = pipe.write_all(&stdin);
        }
        drop(pipe);
        let out = child.wait_with_output().unwrap();
        let want_exit: i32 = String::from_utf8(fs::read(case.join("expect.exit")).unwrap())
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        if out.status.code() != Some(want_exit) {
            failures.push(format!(
                "{id}: exit {:?} want {want_exit}",
                out.status.code()
            ));
        }
        if let Some(want) = read_opt(&case, "expect.stdout")
            && out.stdout != want
        {
            failures.push(format!("{id}: stdout differs"));
        }
        if let Some(prefix) = read_opt(&case, "expect.stdout_prefix") {
            let prefix = prefix.strip_suffix(b"\n").unwrap_or(&prefix);
            if !out.stdout.starts_with(prefix) {
                failures.push(format!("{id}: stdout prefix differs"));
            }
        }
        if let Some(needle) = read_opt(&case, "expect.stderr_contains") {
            let needle = String::from_utf8(needle).unwrap();
            if !String::from_utf8_lossy(&out.stderr).contains(needle.trim_end()) {
                failures.push(format!("{id}: stderr lacks {:?}", needle.trim_end()));
            }
        }
        if let Some(want) = read_opt(&case, "expect.file")
            && fs::read(work.join(&name)).ok().as_deref() != Some(&want[..])
        {
            failures.push(format!("{id}: file after the run differs"));
        }
        let _ = fs::remove_dir_all(&work);
    }
    failures
}

fn scratch(tag: &str) -> PathBuf {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("kyq-ijcs-{}-{n}-{tag}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn manifest_holds_and_the_drop_is_complete() {
    assert_eq!(manifest_problems(&root()), Vec::<String>::new());
    let count = fs::read_dir(root().join("vectors")).unwrap().count();
    assert_eq!(count, EXPECTED_VECTORS, "vector count is a ratchet");
}

#[test]
fn the_pin_matches_the_dependency() {
    let pin = fs::read_to_string(root().join("PIN")).unwrap();
    let revision = pin
        .lines()
        .find_map(|l| l.strip_prefix("revision="))
        .unwrap();
    let cargo =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml")).unwrap();
    assert!(
        cargo.contains(&format!("rev = \"{revision}\"")),
        "PIN revision {revision} is not the ijson-jcs rev in Cargo.toml"
    );
}

#[test]
fn all_vectors_pass_through_the_personality() {
    let dir = scratch("ok");
    let binary = binary_named(
        &dir,
        if cfg!(windows) {
            "ijson-jcs.exe"
        } else {
            "ijson-jcs"
        },
    );
    let failures = run_vectors(&binary, &root().join("vectors"));
    let _ = fs::remove_dir_all(&dir);
    assert!(
        failures.is_empty(),
        "{} failed:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn control_tampered_vector_breaks_the_manifest() {
    let dir = scratch("tamper");
    for entry in walk(&root()) {
        let to = dir.join(entry.strip_prefix(root()).unwrap());
        fs::create_dir_all(to.parent().unwrap()).unwrap();
        fs::copy(&entry, &to).unwrap();
    }
    assert!(manifest_problems(&dir).is_empty());
    fs::write(dir.join("vectors/02-canon-numbers/expect.stdout"), b"[]").unwrap();
    fs::create_dir_all(dir.join("vectors/99-extra")).unwrap();
    fs::write(dir.join("vectors/99-extra/cmd"), b"canon").unwrap();
    let problems = manifest_problems(&dir);
    let _ = fs::remove_dir_all(&dir);
    assert!(
        problems.iter().any(|p| p.starts_with("changed:")),
        "{problems:?}"
    );
    assert!(
        problems.iter().any(|p| p.starts_with("unlisted:")),
        "{problems:?}"
    );
}

fn walk(dir: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            files.extend(walk(&path));
        } else {
            files.push(path);
        }
    }
    files
}

#[test]
fn control_plain_kyq_is_not_the_personality() {
    let dir = scratch("plain");
    let binary = binary_named(
        &dir,
        if cfg!(windows) {
            "kyq-copy.exe"
        } else {
            "kyq-copy"
        },
    );
    let failures = run_vectors(&binary, &root().join("vectors"));
    let _ = fs::remove_dir_all(&dir);
    assert!(
        failures.len() >= 10,
        "the harness must fail for a binary that is not the personality: {failures:?}"
    );
}

fn run_named(name: &str, args: &[&str], input: &[u8]) -> (Option<i32>, String, String) {
    let dir = scratch(name);
    let binary = binary_named(&dir, name);
    let mut command = Command::new(&binary);
    command
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = spawn(&mut command);
    let mut pipe = child.stdin.take().unwrap();
    let _ = pipe.write_all(input);
    drop(pipe);
    let out = child.wait_with_output().unwrap();
    let _ = fs::remove_dir_all(&dir);
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn r3_stays_in_force_for_plain_kyq_only() {
    let plain = if cfg!(windows) {
        "kyq-copy.exe"
    } else {
        "kyq-copy"
    };
    let persona = if cfg!(windows) {
        "ijson-jcs.exe"
    } else {
        "ijson-jcs"
    };
    let (code, _, err) = run_named(plain, &["canon", "--from", "json", "-"], b"[1e20]");
    assert_eq!(code, Some(2));
    assert!(err.contains("UNSAFE_FLOAT_INTEGER"), "{err}");
    let (code, out, _) = run_named(persona, &["canon"], b"[1e20]");
    assert_eq!(code, Some(0));
    assert_eq!(out, "[100000000000000000000]");
}

#[test]
fn personality_rejects_usage_errors_with_status_2() {
    let persona = if cfg!(windows) {
        "ijson-jcs.exe"
    } else {
        "ijson-jcs"
    };
    for args in [
        &["bogus"][..],
        &["check"],
        &["canon", "x"],
        &["--profile", "nope", "check", "x"],
        &["--profile", "library", "canon"],
    ] {
        let (code, _, err) = run_named(persona, args, b"");
        assert_eq!(code, Some(2), "{args:?}: {err}");
    }
}

# Glam Samples

This directory contains small `.g` programs and fragments.

Use cases:

- exercise parser and assembler behavior,
- demonstrate language forms as they stabilize,
- compact examples for docs and agent smoke checks.

## Layout

- `syntax/` small files focused on the initial `.g` source surface.
- `config/` configurations; `dev.g` is default for container.
  - common utility functions via `conf.env`
  - `unit_tests.g` is reserved for Rust CLI tests; do not use it for manual preferences
- `hello/` self-contained source-to-output examples that produce `Hello, World!`.
  - `hello/libs/` contains their relative-import fixtures.
- `apply/` hello examples that run with `--apply` alone, until it becomes the
  default (the Cells plan's `cells-freeze.templates.apply.thunk.switch`); the
  ladder holds them to the greeting under `--apply`.
- `assembly/` other assembly and multi-input fixtures.
  - early samples may produce raw binary text.
- `executable/` end-to-end projects that generate runnable files.
  - `hello_x86_64_linux/` compiles a direct-assembly effect program into ELF.
- `contracts/` pre-implementation executable contracts that are intentionally
  excluded from ordinary `.g` sample parsing.
- `invalid/` for testing of diagnostics and runtime failures.
- `sharing/` families for the ladder's sharing check (`glam/sharing.txt`):
  each runs with a function applied 1, 2, 4 and 8 times, its cost per use
  held to what linking costs.

Glam forbids parent-relative paths (`"../"`) in imports, and samples shall not reference remote repos. Thus, sample folders are self-contained. The preference is to keep samples small and focused. To avoid repetition, common utility functions can be written once then provided via configuration (defining `conf.env`). 

## Configuration

Set `GLAM_CONF` in scope to configure for different tests as needed. For example, we could test some assemblies under multiple configurations.

```sh
GLAM_CONF=samples/config/minimal.g cargo test
```

## Expectations

Invalid samples use a sibling `.expect` file. Each non-empty, non-comment line
has this format:

```text
severity|line|message substring|message substring...
```

For example:

```text
error|1|language|declaration
```

This means an error is expected on line 1, and the diagnostic message must
contain both `language` and `declaration`. The messages are worded for
use and may be improved at will, the `.expect` substrings changing with
them (`diagnostic-wording-ours`).

## Running Current Samples

The assembler in Bend runs the samples the hello ladder has reached
(`docs/plans/HelloLadder_2026-11-09.md`, listed in `glam/ladder.txt`),
built to `results/build/glam` by the gate's ladder section:

```sh
python3 -I scripts/ladder.py              # build, then run every listed sample
results/build/glam -f samples/hello/hello_text.g
```

The Rust bootstrap's CLI could inspect a source file with:

```sh
cargo run -- --parse samples/syntax/minimal.g
```

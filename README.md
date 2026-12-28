# contract-lean-slang

A Lean 4 library that builds a Slang shader AST and prints it as source text, with a check that the text compiles to SPIR-V.

## What it is for

It lets a compute kernel be written and checked in Lean and emitted as a shader, rather than
hand-ported from a separate spec. Reference fixtures are asserted when the library builds, so a
change to the printer fails the build, and an end-to-end check compiles the emitted text in
process. RFD66606-2032 owns the design.

## Build

```sh
vendor/fetch.sh
lake build
```

The fetch downloads the Linux x86-64 Slang SDK the compile check links, so `lake build` links
the check on that platform only. Another Lake package depends on it
with:

```lean
require LeanSlang from git "https://github.com/V-Sekai-fire/contract-lean-slang.git"
```

## Float literals

`litFloat` prints six decimal places, so `1e-12` becomes `0.000000`; it stays as it is for the text already pinned.
`litFloatExact` and `litDoubleExact` print the shortest decimal that parses back to the same binary32 or binary64.
Use them for a small constant or one with many digits. `LeanSlang/TestExact.lean` holds their fixtures, and
`LeanSlang/TestFp.lean` those of the `half` and `double` scalars.

## Licence

MIT; see `LICENSE`.

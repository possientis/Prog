# Mathematics in Lean exercises

Personal examples and exercises from Mathematics in Lean, edited in Vim.
This directory is an independent Lake project; its Lean source files live in
its inner `MIL/` directory. Copy section exercise files gradually as needed.

## Initial setup on another machine

Install Lean and Lake 4.34.0 and ensure both are on PATH. From this directory:

```sh
cd ~/Prog/lean/MIL
lean --version
lake --version
lake exe cache get
lake build
```

The project configuration and manifest pin the book's dependency versions.
The generated `.lake/` directory is not committed: the cache command fetches
dependencies and cached compiled artifacts, and the build command builds
local modules such as `MIL.Common`. No manual Mathlib clone is required.

## Checking files

From the project root:

```sh
lake env lean MIL.lean
lake build
```

`lake env lean FILE.lean` checks one file using the project's import paths.
It does not rebuild imported local modules; use `lake build` when those change.

Optional Bash shorthand in `~/.bash_aliases`:

```sh
alias mil='lake env lean'
```

After loading that alias, `mil MIL.lean` is equivalent to the single-file
check above. The alias is a shell setting, not installed by this project.

In Vim, save and check the current file with `:w | !lake env lean %`, keeping
Vim's working directory at this project root. If Vim's shell loads the alias,
`:w | !mil %` works too.

# Original project

[`v1/`](v1/) is the tree of commit
`672c0ca421dc5a98c5342c516e2ab7e52139713d` as it stood before the restart.
All 287 tracked paths, modes and contents were preserved. The archive
move is its own commit, `e7c7a6290e3a9fa7634b0d2882fa3a29f5cff750`.
The original local build outputs, caches, generated data and empty
directories moved with the tree. They remain local and untracked.

The new project has no dependency on this directory. The old project
instructions and workflows live beneath `v1/`. Historic notes may assume
the old root layout. The Git repository and its history remain at the
current project root.

To check the snapshot from the project root, run

```sh
git rev-parse HEAD:archive/v1
```

Its Git tree ID is `fd9e7cbbbe5e23a489b52e97bbaae35612173b32`.
To unpack a standalone copy of the tracked source into a fresh directory
from the current revision, use

```sh
destination="$(mktemp -d)"
git archive HEAD:archive/v1 | tar -x -C "$destination"
printf '%s\n' "$destination"
```

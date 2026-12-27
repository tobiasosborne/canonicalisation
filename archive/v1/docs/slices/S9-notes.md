# S9 · Implementation and validation record

See the [revision plan](S9.md) for the scope and acceptance criteria.

## Baseline

The starting commit is `45a94f0ef111271d3bb60b2ae67d5ec831d835a9`. Its GCC build
passes `make test`, including 12,006 decoder and 4,002 checker replay inputs. The corpus
generator reproduces the checked-in SHA-256 manifest for 34,091 T1, 11,331 T2 and 1,900
T3 cases at seed 20261013. Baseline binaries were kept in a separate build directory for
comparisons.

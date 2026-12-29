# SIMD trust boundary

## Instruction bodies

For every input, each row's instruction body must return the same result as
the corresponding function in `plain`. This includes the little-endian
mapping between the array and the register. All operands and results are
values. The build's target feature enables the sole unsafe call for each
body. The Aeneas translation sees the plain operations.

| Operation | Target | Feature | Differential test | Instructions | Manual | Last hardware run |
| --- | --- | --- | --- | --- | --- | --- |
| `add` | `x86_64` | `sse2` | `add_matches_plain` | PADDB | [Intel SDM Vol. 2B, PADDB][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `sub` | `x86_64` | `sse2` | `sub_matches_plain` | PSUBB | [Intel SDM Vol. 2B, PSUBB][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `subs` | `x86_64` | `sse2` | `subs_matches_plain` | PSUBUSB | [Intel SDM Vol. 2B, PSUBUSB][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `and` | `x86_64` | `sse2` | `and_matches_plain` | PAND | [Intel SDM Vol. 2B, PAND][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `eq` | `x86_64` | `sse2` | `eq_matches_plain` | PCMPEQB | [Intel SDM Vol. 2B, PCMPEQB][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `lt` | `x86_64` | `sse2` | `lt_matches_plain` | PXOR on both operands, PCMPGTB with swapped operands | [Intel SDM Vol. 2B, PXOR and PCMPGTB][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `add` | `aarch64` | `neon` | `add_matches_plain` | ADD | [Arm ISA Guide, ADD][arm] | pending |
| `sub` | `aarch64` | `neon` | `sub_matches_plain` | SUB | [Arm ISA Guide, SUB][arm] | pending |
| `subs` | `aarch64` | `neon` | `subs_matches_plain` | UQSUB | [Arm ISA Guide, UQSUB][arm] | pending |
| `and` | `aarch64` | `neon` | `and_matches_plain` | AND | [Arm ISA Guide, AND][arm] | pending |
| `eq` | `aarch64` | `neon` | `eq_matches_plain` | CMEQ | [Arm ISA Guide, CMEQ][arm] | pending |
| `lt` | `aarch64` | `neon` | `lt_matches_plain` | CMHI with swapped operands | [Arm ISA Guide, CMHI][arm] | pending |
| `shuffle` | `x86_64` | `ssse3` | `shuffle_matches_plain` | PAND, PSHUFB | [Intel SDM Vol. 2B p. 4-413][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `mask` | `x86_64` | `sse2` | `mask_matches_plain` | PMOVMSKB | [Intel SDM Vol. 2B p. 4-338][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `or` | `x86_64` | `sse2` | `or_matches_plain` | POR | [Intel SDM Vol. 2B pp. 4-398–4-401][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `shl32` | `x86_64` | `sse2` | `shl32_matches_plain` | PSLLD | [Intel SDM Vol. 2B pp. 4-436–4-443][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `shr32` | `x86_64` | `sse2` | `shr32_matches_plain` | PSRLD | [Intel SDM Vol. 2B pp. 4-460–4-466][intel] | 2026-12-29, Ryzen 9 9900X, Rust 1.101.0: level 0; release x86-64-v3 and native |
| `shuffle` | `aarch64` | `neon` | `shuffle_matches_plain` | AND, TBL | [Arm ISA Guide D6.225][arm] | 2026-11-18, Apple M2 Max, Rust 1.99.0, baseline Arm; level 0 pending |
| `mask` | `aarch64` | `neon` | `mask_matches_plain` | USHR, USHL, ADDV on each half | [Arm ISA Guide D6.273, D6.271, D6.6][arm] | 2026-11-18, Apple M2 Max, Rust 1.99.0, baseline Arm; level 0 pending |
| `or` | `aarch64` | `neon` | `or_matches_plain` | ORR | [Arm ISA Guide, ORR (vector, register)][arm] | pending |
| `shl32` | `aarch64` | `neon` | `shl32_matches_plain` | USHL by a duplicated count | [Arm ISA Guide D6.271][arm] | pending |
| `shr32` | `aarch64` | `neon` | `shr32_matches_plain` | USHL by a duplicated negative count | [Arm ISA Guide D6.271][arm] | pending |

The tests run the public operation compiled for the target and compare it
with the plain operation. Each target needs two runs. At optimization level 0
each body runs the instructions its row names, and `plain` is compiled apart
from it to scalar code. The release run shows what a release build does,
whatever instructions the compiler picks: it may replace the named ones, as it
does for `lt` on x86-64, or compile `plain` to the same instruction. A row
that says only `pending` has had neither run. The disassembly at level 0 was
checked for every x86-64 row; on Arm it is still to be checked.

On x86-64, run both commands, then the second again with
`-C target-cpu=native`:

```sh
RUSTFLAGS="-C target-cpu=x86-64-v3" CARGO_PROFILE_TEST_OPT_LEVEL=0 cargo test -p fictionet-simd --test instructions
RUSTFLAGS="-C target-cpu=x86-64-v3" cargo test --release -p fictionet-simd --test instructions
```

On Apple silicon or another Arm machine, use the default target flags:

```sh
CARGO_PROFILE_TEST_OPT_LEVEL=0 cargo test -p fictionet-simd --test instructions
cargo test --release -p fictionet-simd --test instructions
```

The x86-64 runs leave out the two ignored tests, which try every 32-bit word in
the shifts: at level 0 they did not finish in five minutes.

## Path choices

| Constant | Selection | Translation |
| --- | --- | --- |
| `FAST` | The sixteen-lane shuffle and mask are instruction-backed on little-endian x86-64 or AArch64. | True, so Aeneas sees the base64url block path and JSON string scan with plain lane operations. Their proofs consider both values. |

[intel]: https://www.intel.com/content/dam/www/public/us/en/documents/manuals/64-ia-32-architectures-software-developer-vol-2b-manual.pdf
[arm]: https://documentation-service.arm.com/static/6245c734b059dc5ff9a8bdab

# SIMD trust boundary

## Instruction bodies

For every input, each row's instruction body must return the same result as
the corresponding function in `plain`. This includes the little-endian
mapping between the array and the register. All operands and results are
values. The build's target feature enables the sole unsafe call for each
body. The Aeneas translation sees the plain operations.

| Operation | Target | Feature | Differential test | Instructions | Manual | Last hardware run |
| --- | --- | --- | --- | --- | --- | --- |
| `shuffle` | `x86_64` | `ssse3` | `shuffle_matches_plain` | PAND, PSHUFB | [Intel SDM Vol. 2B p. 4-413][intel] | 2026-11-18, Ryzen 9 9900X, x86-64-v3 and native |
| `mask` | `x86_64` | `sse2` | `mask_matches_plain` | PMOVMSKB | [Intel SDM Vol. 2B p. 4-338][intel] | 2026-11-18, Ryzen 9 9900X, x86-64-v3 and native |
| `or` | `x86_64` | `sse2` | `or_matches_plain` | POR | [Intel SDM Vol. 2B pp. 4-398–4-401][intel] | 2026-11-18, Ryzen 9 9900X, x86-64-v3 and native |
| `shl32` | `x86_64` | `sse2` | `shl32_matches_plain` | PSLLD | [Intel SDM Vol. 2B pp. 4-436–4-443][intel] | 2026-11-18, Ryzen 9 9900X, x86-64-v3 and native |
| `shr32` | `x86_64` | `sse2` | `shr32_matches_plain` | PSRLD | [Intel SDM Vol. 2B pp. 4-460–4-466][intel] | 2026-11-18, Ryzen 9 9900X, x86-64-v3 and native |
| `shuffle` | `aarch64` | `neon` | `shuffle_matches_plain` | AND, TBL | [Arm ISA Guide D6.225][arm] | 2026-11-18, Apple M2 Max, Rust 1.99.0, baseline Arm |
| `mask` | `aarch64` | `neon` | `mask_matches_plain` | USHR, USHL, ADDV on each half | [Arm ISA Guide D6.273, D6.271, D6.6][arm] | 2026-11-18, Apple M2 Max, Rust 1.99.0, baseline Arm |
| `or` | `aarch64` | `neon` | `or_matches_plain` | ORR | [Arm ISA Guide, ORR (vector, register)][arm] | pending |
| `shl32` | `aarch64` | `neon` | `shl32_matches_plain` | USHL by a duplicated count | [Arm ISA Guide D6.271][arm] | pending |
| `shr32` | `aarch64` | `neon` | `shr32_matches_plain` | USHL by a duplicated negative count | [Arm ISA Guide D6.271][arm] | pending |

The tests run the public operation compiled for the target and compare it
with the plain operation. For the SDK release level, run
`RUSTFLAGS="-C target-cpu=x86-64-v3" cargo test --release -p fictionet-simd --test instructions`.
Use `-C target-cpu=native` for a second Ryzen run and the default target
flags on Apple silicon.

## Path choices

| Constant | Selection | Translation |
| --- | --- | --- |
| `FAST` | The sixteen-lane shuffle and mask are instruction-backed on little-endian x86-64 or AArch64. | True, so Aeneas sees the base64url block path and JSON string scan with plain lane operations. Their proofs consider both values. |

[intel]: https://www.intel.com/content/dam/www/public/us/en/documents/manuals/64-ia-32-architectures-software-developer-vol-2b-manual.pdf
[arm]: https://documentation-service.arm.com/static/6245c734b059dc5ff9a8bdab

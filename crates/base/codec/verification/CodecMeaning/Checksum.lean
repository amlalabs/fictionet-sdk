module

public import CodecMeaning.Checksum.Folding
public import CodecMeaning.Checksum.Blocks
public import CodecMeaning.Checksum.Short
public import CodecMeaning.Checksum.Internet

/-! # `checksum::Internet`: the Internet checksum of RFC 1071

`Internet` takes bytes one at a time (`byte`) or a run at a time (`run`), in
any cuts, and `value` gives the Internet checksum of every byte it took:
the 16-bit one's complement of the one's-complement sum of their big-endian
16-bit words, an odd last byte padded with a zero low byte
(`Wire.internetChecksum`).

The state holds the one's-complement sum of the whole words so far (`sum`,
every carry folded back in) and the high byte of a word still waiting for
its low byte (`odd`). `run` and `internet` share one kernel, `sum_le`: eight
bytes at a time as one little-endian 64-bit word, the words added wrapping
at 2^64 and their high halves added apart, which gives the exact sum of the
low and high halves (`wrap_sub`); or, as aarch64 takes it, four bytes at a
time widened into a 64-bit sum (`sum_le_widened_spec`). Little-endian words
sum to the big-endian sum with its two bytes swapped (RFC 1071 section
2(B), `leSum_be`), and 2^16 and 2^32 are each 1 more than a multiple of
2^16 - 1, so the halves fold as the 16-bit words do. `total_blocks` runs
the kernel on blocks of 2^30 bytes, so no sum overflows for any length.
Runs shorter than 128 bytes take `sum_short` instead: Linux's chains of adds
with carry over 64, 40, 32, 16 and 8 bytes (`add_carry_spec`,
`block_run_spec`). -/

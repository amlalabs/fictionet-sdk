import EntropySpec

/-! Computed ChaCha20 examples, checked separately from the specification. -/

namespace EntropySpec.Examples

/-- The default stream from the zero seed is the RFC 8439 keystream: its
first bytes are test vector 1. (Each checked byte recomputes its block in
the kernel, so the checks below take a few bytes each.) -/
example : (fill Generator.chacha20 (Stream.new zeroSeed) 4).1.map (·.val) = vector1.take 4 := by
  decide +kernel

/-- Bytes 62 to 65 cross from block 0 (test vector 1) into block 1 (test
vector 2). -/
example : (fill Generator.chacha20 ((Stream.new zeroSeed).skip 62) 4).1.map (·.val) =
    vector1.drop 62 ++ vector2.take 2 := by
  decide +kernel

/-- A fork's child is seeded with the parent's first 32 bytes, and the parent
then gives bytes 32 onward. -/
example : ((fork Generator.chacha20 (Stream.new zeroSeed)).1.seed.bytes.take 2).map (·.val) =
    vector1.take 2 := by
  decide +kernel
example : (fill Generator.chacha20 (fork Generator.chacha20 (Stream.new zeroSeed)).2 2).1.map (·.val) =
    (vector1.drop 32).take 2 := by
  decide +kernel

/-- `random_u64` on the zero seed reads 76 b8 e0 ad a0 f1 3d 90 little-endian. -/
example : (randomU64 Generator.chacha20 (Stream.new zeroSeed)).1 = 0x903df1a0ade0b876 := by
  decide +kernel

/-- RFC 5452 9.2: the first query ID from the zero seed is bytes 76 b8,
little-endian. -/
example : (queryId Generator.chacha20 (Stream.new zeroSeed)).map Prod.fst = some 0xb876 := by
  simp only [queryId, drawBytes, bind, StateT.bind, Option.bind, pure, StateT.pure, Option.map]
  decide +kernel

/-- A query ID made by incrementing a counter is not the spec's ID: the
second ID from the zero seed is bytes e0 ad, not 0xb876 + 1. -/
example : (fill Generator.chacha20 ((Stream.new zeroSeed).skip 2) 2).1.map (·.val) ≠ [0x77, 0xb8] := by
  decide +kernel

/-- The cascade on an empty message under the zero key is the first 32 bytes
of RFC 8439 A.1 test vector 1's block for counter 0 (the length prefix is
eight zero bytes, the number 0), so `prf` runs the generator as specified. -/
example : ((prf Generator.chacha20 zeroSeed []).bytes.take 2).map (·.val) = vector1.take 2 := by
  decide +kernel

/-- RFC 6056 3.3.4: entry `i` of Algorithm 4's table is keystream bytes
`2 i` and `2 i + 1`: from the zero seed, entry 1 is e0 ad little-endian. -/
example : alg4Table Generator.chacha20 zeroSeed 0 2 = [0xb876, 0xade0] := by
  decide +kernel

/-- RFC 8446 4.1.3: negotiating TLS 1.2, the last 8 bytes of the server
random are 44 4F 57 4E 47 52 44 01 ("DOWNGRD" and 01); the first bytes are
the drawn ones. -/
example : (serverRandom Generator.chacha20 (some downgrade12)
    (Stream.new zeroSeed)).map (fun r => (r.1.drop 24).map (·.val)) =
      some [0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01] := by
  simp only [serverRandom, drawBytes, bind, StateT.bind, Option.bind, pure, StateT.pure, Option.map,
    downgrade12]
  decide +kernel
example : (serverRandom Generator.chacha20 (some downgrade12)
    (Stream.new zeroSeed)).map (fun r => (r.1.take 2).map (·.val)) = some (vector1.take 2) := by
  simp only [serverRandom, drawBytes, bind, StateT.bind, Option.bind, pure, StateT.pure, Option.map]
  decide +kernel

end EntropySpec.Examples


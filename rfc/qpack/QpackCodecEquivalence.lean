import QpackProtoSpec

/-!
# The QPACK codec definitions before they used the shared specs

QPACK's Huffman code and its prefixed integers used to be stated in full in
`QpackProtoSpec`. They now come from the shared specs:

* the code table, the bits of a code, the packing of bits into octets, the
  encoder and the acceptance relation from the Huffman spec
  (`Fictionet.Spec.Huffman`);
* the continuation-octet encoder (`PrefixInt.contEncode`) and the
  continuation-octet reader (`PrefixInt.readCont`) from the prefix-int spec.

The definitions they had before are kept here, unchanged, under
`Qpack.Before`, together with the reference decoder built on them, and each is
proved equal or equivalent to the current one. Nothing else in the QPACK and
HTTP/3 specs imports this file; the layer agreement cites it for the
agreements it stated before.

The acceptance relation needed a real proof, not a renaming. The old
`HuffmanDecodes d s` was encoder equality (`huffmanEncode s = d`); the shared
`HuffmanDecodesTo d s` is the existence of valid padding after the codes of
`s` (at most seven bits, a prefix of EOS). `huffmanDecodes_iff` proves them
equivalent over the octets themselves.

`packBits` is equal on its stated domain, whole octets of bits. On a partial
last octet the old one emitted a short final octet and the shared one drops
the partial octet; only whole octets were ever passed to it.

What stays QPACK's own (RFC 9204 Sections 4.1.1, 4.1.2, 4.3 to 4.5 and 7.4):
the per-use limits with the 62-bit floor (`IntUse`, `Limits`), the masks of the
instruction patterns above each prefix (`intEncode`, with
`intEncode_rfcEncode` as the conversion), the N-bit prefix string literal
(`strEncode`, `readStr`), the instruction and representation framing, and the
mapping of each failure to a QPACK error (`Fail`). QPACK also keeps its own
reference Huffman decoder (`huffmanDecode`), whose work `QpackWork` charges;
`huffmanDecode_iff` shows it decides the shared relation.

The equivalences live beside the user rather than beside the shared
definitions, because they mention QPACK's own definitions and the shared specs
cannot import the QPACK spec.
-/

namespace Qpack.Before

open Qpack

/-- `huffmanCode` as it was. -/
def huffmanCode : List (Nat × Nat) := [
  (0x1ff8, 13), (0x7fffd8, 23), (0xfffffe2, 28), (0xfffffe3, 28), (0xfffffe4, 28), (0xfffffe5, 28),
  (0xfffffe6, 28), (0xfffffe7, 28), (0xfffffe8, 28), (0xffffea, 24), (0x3ffffffc, 30), (0xfffffe9, 28),
  (0xfffffea, 28), (0x3ffffffd, 30), (0xfffffeb, 28), (0xfffffec, 28), (0xfffffed, 28), (0xfffffee, 28),
  (0xfffffef, 28), (0xffffff0, 28), (0xffffff1, 28), (0xffffff2, 28), (0x3ffffffe, 30), (0xffffff3, 28),
  (0xffffff4, 28), (0xffffff5, 28), (0xffffff6, 28), (0xffffff7, 28), (0xffffff8, 28), (0xffffff9, 28),
  (0xffffffa, 28), (0xffffffb, 28), (0x14, 6), (0x3f8, 10), (0x3f9, 10), (0xffa, 12),
  (0x1ff9, 13), (0x15, 6), (0xf8, 8), (0x7fa, 11), (0x3fa, 10), (0x3fb, 10),
  (0xf9, 8), (0x7fb, 11), (0xfa, 8), (0x16, 6), (0x17, 6), (0x18, 6),
  (0x0, 5), (0x1, 5), (0x2, 5), (0x19, 6), (0x1a, 6), (0x1b, 6),
  (0x1c, 6), (0x1d, 6), (0x1e, 6), (0x1f, 6), (0x5c, 7), (0xfb, 8),
  (0x7ffc, 15), (0x20, 6), (0xffb, 12), (0x3fc, 10), (0x1ffa, 13), (0x21, 6),
  (0x5d, 7), (0x5e, 7), (0x5f, 7), (0x60, 7), (0x61, 7), (0x62, 7),
  (0x63, 7), (0x64, 7), (0x65, 7), (0x66, 7), (0x67, 7), (0x68, 7),
  (0x69, 7), (0x6a, 7), (0x6b, 7), (0x6c, 7), (0x6d, 7), (0x6e, 7),
  (0x6f, 7), (0x70, 7), (0x71, 7), (0x72, 7), (0xfc, 8), (0x73, 7),
  (0xfd, 8), (0x1ffb, 13), (0x7fff0, 19), (0x1ffc, 13), (0x3ffc, 14), (0x22, 6),
  (0x7ffd, 15), (0x3, 5), (0x23, 6), (0x4, 5), (0x24, 6), (0x5, 5),
  (0x25, 6), (0x26, 6), (0x27, 6), (0x6, 5), (0x74, 7), (0x75, 7),
  (0x28, 6), (0x29, 6), (0x2a, 6), (0x7, 5), (0x2b, 6), (0x76, 7),
  (0x2c, 6), (0x8, 5), (0x9, 5), (0x2d, 6), (0x77, 7), (0x78, 7),
  (0x79, 7), (0x7a, 7), (0x7b, 7), (0x7ffe, 15), (0x7fc, 11), (0x3ffd, 14),
  (0x1ffd, 13), (0xffffffc, 28), (0xfffe6, 20), (0x3fffd2, 22), (0xfffe7, 20), (0xfffe8, 20),
  (0x3fffd3, 22), (0x3fffd4, 22), (0x3fffd5, 22), (0x7fffd9, 23), (0x3fffd6, 22), (0x7fffda, 23),
  (0x7fffdb, 23), (0x7fffdc, 23), (0x7fffdd, 23), (0x7fffde, 23), (0xffffeb, 24), (0x7fffdf, 23),
  (0xffffec, 24), (0xffffed, 24), (0x3fffd7, 22), (0x7fffe0, 23), (0xffffee, 24), (0x7fffe1, 23),
  (0x7fffe2, 23), (0x7fffe3, 23), (0x7fffe4, 23), (0x1fffdc, 21), (0x3fffd8, 22), (0x7fffe5, 23),
  (0x3fffd9, 22), (0x7fffe6, 23), (0x7fffe7, 23), (0xffffef, 24), (0x3fffda, 22), (0x1fffdd, 21),
  (0xfffe9, 20), (0x3fffdb, 22), (0x3fffdc, 22), (0x7fffe8, 23), (0x7fffe9, 23), (0x1fffde, 21),
  (0x7fffea, 23), (0x3fffdd, 22), (0x3fffde, 22), (0xfffff0, 24), (0x1fffdf, 21), (0x3fffdf, 22),
  (0x7fffeb, 23), (0x7fffec, 23), (0x1fffe0, 21), (0x1fffe1, 21), (0x3fffe0, 22), (0x1fffe2, 21),
  (0x7fffed, 23), (0x3fffe1, 22), (0x7fffee, 23), (0x7fffef, 23), (0xfffea, 20), (0x3fffe2, 22),
  (0x3fffe3, 22), (0x3fffe4, 22), (0x7ffff0, 23), (0x3fffe5, 22), (0x3fffe6, 22), (0x7ffff1, 23),
  (0x3ffffe0, 26), (0x3ffffe1, 26), (0xfffeb, 20), (0x7fff1, 19), (0x3fffe7, 22), (0x7ffff2, 23),
  (0x3fffe8, 22), (0x1ffffec, 25), (0x3ffffe2, 26), (0x3ffffe3, 26), (0x3ffffe4, 26), (0x7ffffde, 27),
  (0x7ffffdf, 27), (0x3ffffe5, 26), (0xfffff1, 24), (0x1ffffed, 25), (0x7fff2, 19), (0x1fffe3, 21),
  (0x3ffffe6, 26), (0x7ffffe0, 27), (0x7ffffe1, 27), (0x3ffffe7, 26), (0x7ffffe2, 27), (0xfffff2, 24),
  (0x1fffe4, 21), (0x1fffe5, 21), (0x3ffffe8, 26), (0x3ffffe9, 26), (0xffffffd, 28), (0x7ffffe3, 27),
  (0x7ffffe4, 27), (0x7ffffe5, 27), (0xfffec, 20), (0xfffff3, 24), (0xfffed, 20), (0x1fffe6, 21),
  (0x3fffe9, 22), (0x1fffe7, 21), (0x1fffe8, 21), (0x7ffff3, 23), (0x3fffea, 22), (0x3fffeb, 22),
  (0x1ffffee, 25), (0x1ffffef, 25), (0xfffff4, 24), (0xfffff5, 24), (0x3ffffea, 26), (0x7ffff4, 23),
  (0x3ffffeb, 26), (0x7ffffe6, 27), (0x3ffffec, 26), (0x3ffffed, 26), (0x7ffffe7, 27), (0x7ffffe8, 27),
  (0x7ffffe9, 27), (0x7ffffea, 27), (0x7ffffeb, 27), (0xffffffe, 28), (0x7ffffec, 27), (0x7ffffed, 27),
  (0x7ffffee, 27), (0x7ffffef, 27), (0x7fffff0, 27), (0x3ffffee, 26), (0x3fffffff, 30)]

/-- `codeBits` as it was. -/
def codeBits (code len : Nat) : List Bool :=
  (List.range len).map (fun i => (code / 2 ^ (len - 1 - i)) % 2 == 1)

/-- `symbolBits` as it was. -/
def symbolBits (b : UInt8) : List Bool :=
  match huffmanCode[b.toNat]? with
  | some (c, l) => codeBits c l
  | none => []

/-- `eosBits` as it was. -/
def eosBits : List Bool := codeBits 0x3fffffff 30

/-- `bitsToByte` as it was. -/
def bitsToByte (bs : List Bool) : UInt8 :=
  (bs.foldl (fun (acc : Nat) (b : Bool) => 2 * acc + (if b = true then 1 else 0)) 0).toUInt8

/-- `packBits` as it was. -/
def packBits (bs : List Bool) : Bytes := go bs.length bs
where
  go : Nat → List Bool → Bytes
    | 0, _ => []
    | _ + 1, [] => []
    | f + 1, bs => bitsToByte (bs.take 8) :: go f (bs.drop 8)

/-- `huffmanEncode` as it was. -/
def huffmanEncode (s : Bytes) : Bytes :=
  let bits := s.flatMap symbolBits
  let pad := (8 - bits.length % 8) % 8
  packBits (bits ++ eosBits.take pad)

/-- `HuffmanDecodes` as it was: encoder equality. -/
def HuffmanDecodes (d s : Bytes) : Prop := huffmanEncode s = d

/-- `bytesBits` as it was. -/
def bytesBits (d : Bytes) : List Bool := d.flatMap (fun b => codeBits b.toNat 8)

/-- `matchSymbol` as it was, over the old table and code bits. -/
def matchSymbol (bits : List Bool) : Option (UInt8 × List Bool) :=
  (List.range 256).findSome? fun s =>
    match huffmanCode[s]? with
    | some (c, l) =>
      let cb := codeBits c l
      if cb.isPrefixOf bits then some (s.toUInt8, bits.drop l) else none
    | none => none

/-- `readSymbols` as it was, over the old `matchSymbol`. -/
def readSymbols : Nat → List Bool → Bytes
  | 0, _ => []
  | f + 1, bits =>
    match matchSymbol bits with
    | some (b, rest) => b :: readSymbols f rest
    | none => []

/-- `huffmanDecode` as it was, over the old helpers. -/
def huffmanDecode (d : Bytes) : Option Bytes :=
  let bits := bytesBits d
  let s := readSymbols bits.length bits
  if huffmanEncode s = d then some s else none

/-- `base128` as it was. -/
def base128 (v : Nat) : List Nat := go (v + 1) v
where
  go : Nat → Nat → List Nat
    | 0, _ => []
    | f + 1, v => if v < 128 then [v] else v % 128 :: go f (v / 128)

/-- `contBytes` as it was. -/
def contBytes : List Nat → Bytes
  | [] => []
  | [d] => [d.toUInt8]
  | d :: rest => (d + 128).toUInt8 :: contBytes rest

/-- `intEncode` as it was. -/
def intEncode (n hi v : Nat) : Bytes :=
  if v < 2 ^ n - 1 then [(hi + v).toUInt8]
  else (hi + (2 ^ n - 1)).toUInt8 :: contBytes (base128 (v - (2 ^ n - 1)))

/-- `readIntCont` as it was. -/
def readIntCont (lim : Limits) (u : IntUse) (acc m count : Nat) : Bytes → Except Fail (Nat × Bytes)
  | [] => .error .truncated
  | b :: bs =>
    let count := count + 1
    let acc := acc + (b.toNat % 128) * 2 ^ m
    if count > lim.maxOctets u ∨ acc > lim.maxValue u then .error .overLimit
    else if b.toNat ≥ 128 then readIntCont lim u acc (m + 7) count bs
    else .ok (acc, bs)

end Qpack.Before

namespace Qpack.CodecEquivalence

open Qpack

/-! ## The Huffman code -/

theorem huffmanCode_eq : Before.huffmanCode = huffmanCode := rfl

theorem codeBits_eq (code len : Nat) : Before.codeBits code len = codeBits code len := by
  apply List.ext_getElem
  · simp [Before.codeBits, codeBits, Fictionet.Spec.Huffman.length_bitsOf]
  · intro i hi hj
    simp only [Before.codeBits, codeBits, Fictionet.Spec.Huffman.bitsOf, List.getElem_map,
      List.length_range, List.getElem_reverse, List.getElem_range, Nat.testBit_eq_decide_div_mod_eq]
    apply Bool.eq_iff_iff.mpr
    simp

theorem symbolBits_eq (b : UInt8) : Before.symbolBits b = symbolBits b := by
  have index : b.toNat < Fictionet.Spec.Huffman.codeTable.length := by
    rw [Fictionet.Spec.Huffman.codeTable_length]
    have bound := b.toNat_lt
    omega
  simp only [Before.symbolBits, huffmanCode_eq, huffmanCode, symbolBits,
    Fictionet.Spec.Huffman.symBits, Fictionet.Spec.Huffman.code, Fictionet.Spec.Huffman.octetSym,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem index, Option.getD_some]
  exact codeBits_eq _ _

theorem eosBits_eq : Before.eosBits = eosBits := by
  rw [Before.eosBits, codeBits_eq]
  rfl

theorem bitsToByte_eq (bs : List Bool) :
    Before.bitsToByte bs = UInt8.ofNat (Fictionet.Spec.Huffman.bitsVal bs) := rfl

theorem packBits_go_eq (fuel : Nat) (bits : List Bool) (enough : bits.length ≤ fuel)
    (aligned : bits.length % 8 = 0) : Before.packBits.go fuel bits = packBits bits := by
  induction fuel generalizing bits with
  | zero =>
      have empty : bits = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst empty
      rfl
  | succ fuel ih =>
      rcases bits with _ | ⟨b0, tail⟩
      · rfl
      rcases tail with _ | ⟨b1, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b2, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b3, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b4, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b5, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b6, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b7, tail⟩
      · simp at aligned
      change Before.bitsToByte [b0,b1,b2,b3,b4,b5,b6,b7] :: Before.packBits.go fuel tail =
        UInt8.ofNat (Fictionet.Spec.Huffman.bitsVal [b0,b1,b2,b3,b4,b5,b6,b7]) :: packBits tail
      congr 1
      exact ih tail (by simp only [List.length_cons] at enough; omega)
        (by simp only [List.length_cons] at aligned; omega)

/-- On whole octets of bits, the domain it was stated for, the old packing is
the shared one. -/
theorem packBits_eq (bits : List Bool) (aligned : bits.length % 8 = 0) :
    Before.packBits bits = packBits bits :=
  packBits_go_eq bits.length bits (Nat.le_refl _) aligned

/-- On a partial last octet they differ: the old packing emitted it, the
shared one drops it. -/
theorem packBits_differs_unaligned : Before.packBits [true] ≠ packBits [true] := by
  decide

theorem huffmanEncode_eq (s : Bytes) : Before.huffmanEncode s = huffmanEncode s := by
  have symbols : s.flatMap Before.symbolBits = Fictionet.Spec.Huffman.huffBits s := by
    simp only [Fictionet.Spec.Huffman.huffBits, Fictionet.Spec.Huffman.symsBits, List.flatMap_map]
    congr 1
    funext byte
    exact symbolBits_eq byte
  have eos : Before.eosBits = Fictionet.Spec.Huffman.symBits Fictionet.Spec.Huffman.eos := eosBits_eq
  unfold Before.huffmanEncode huffmanEncode Fictionet.Spec.Huffman.encodeHuffman
  rw [symbols, eos]
  apply packBits_eq
  have eosLength : (Fictionet.Spec.Huffman.symBits Fictionet.Spec.Huffman.eos).length = 30 := by
    decide
  simp only [List.length_append, List.length_take, eosLength]
  have padding := Nat.mod_lt (8 - (Fictionet.Spec.Huffman.huffBits s).length % 8)
    (by decide : 0 < 8)
  omega

/-- RFC 7541 Section 5.2, over the octets: the old acceptance relation
(`huffmanEncode s = d`, encoder equality) and the shared one (the codes of
`s`, then at most seven bits of padding that are a prefix of EOS) accept the
same data with the same decoded string. -/
theorem huffmanDecodes_iff (d s : Bytes) : Before.HuffmanDecodes d s ↔ HuffmanDecodes d s := by
  unfold Before.HuffmanDecodes
  rw [huffmanEncode_eq]
  exact (Fictionet.Spec.Huffman.huffmanDecodesTo_iff_encodeHuffman d s).symm

theorem bytesBits_eq (d : Bytes) : Before.bytesBits d = bytesBits d := by
  simp only [Before.bytesBits, bytesBits, Fictionet.Spec.Huffman.octetsBits, codeBits_eq]
  rfl

theorem matchSymbol_eq (bits : List Bool) : Before.matchSymbol bits = matchSymbol bits := by
  have codes : Before.codeBits = codeBits := funext fun c => funext fun l => codeBits_eq c l
  simp only [Before.matchSymbol, matchSymbol, huffmanCode_eq, codes]
  rfl

theorem readSymbols_eq : ∀ (fuel : Nat) (bits : List Bool),
    Before.readSymbols fuel bits = readSymbols fuel bits
  | 0, _ => rfl
  | fuel + 1, bits => by
    rw [Before.readSymbols, matchSymbol_eq, matchSymbol]
    show _ = Fictionet.Spec.Huffman.readOctets (fuel + 1) bits
    rw [Fictionet.Spec.Huffman.readOctets]
    cases Fictionet.Spec.Huffman.matchOctet bits with
    | none => rfl
    | some p =>
      obtain ⟨b, rest⟩ := p
      exact congrArg (b :: ·) (readSymbols_eq fuel rest)

theorem huffmanDecode_eq (d : Bytes) : Before.huffmanDecode d = huffmanDecode d := by
  simp only [Before.huffmanDecode, bytesBits_eq, readSymbols_eq, huffmanEncode_eq]
  rfl

/-! ## Prefixed integers -/

private theorem base128_go_ne_nil : ∀ {f : Nat} (v : Nat), 0 < f → Before.base128.go f v ≠ []
  | f + 1, v, _ => by
    unfold Before.base128.go
    split <;> simp

/-- The old base-128 digits, written as continuation octets, are the
prefix-int continuation encoder's octets. -/
theorem contBytes_base128_go : ∀ (f w : Nat), w < f →
    Before.contBytes (Before.base128.go f w) = PrefixInt.contEncode w
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, w, h => by
    unfold Before.base128.go
    by_cases small : w < 128
    · rw [ite_eq_left small, PrefixInt.contEncode_of_lt small]
      rfl
    · rw [ite_eq_right small, PrefixInt.contEncode_of_ge (by omega)]
      have nonempty := base128_go_ne_nil (f := f) (w / 128) (by omega)
      obtain ⟨d, ds, hd⟩ : ∃ d ds, Before.base128.go f (w / 128) = d :: ds := by
        cases hc : Before.base128.go f (w / 128) with
        | nil => exact absurd hc nonempty
        | cons d ds => exact ⟨d, ds, rfl⟩
      have ih := contBytes_base128_go f (w / 128) (by omega)
      rw [hd] at ih ⊢
      change (w % 128 + 128).toUInt8 :: Before.contBytes (d :: ds) = _
      rw [ih]

theorem contBytes_base128 (x : Nat) :
    Before.contBytes (Before.base128 x) = PrefixInt.contEncode x :=
  contBytes_base128_go (x + 1) x (Nat.lt_succ_self x)

theorem intEncode_eq (n hi v : Nat) : Before.intEncode n hi v = intEncode n hi v := by
  unfold Before.intEncode intEncode
  rw [contBytes_base128]

theorem readIntCont_eq (lim : Limits) (u : IntUse) : ∀ (acc m count : Nat) (bytes : Bytes),
    Before.readIntCont lim u acc m count bytes = readIntCont lim u acc m count bytes
  | _, _, _, [] => rfl
  | acc, m, count, b :: bs => by
    rw [readIntCont_cons]
    simp only [Before.readIntCont]
    rw [readIntCont_eq lim u (acc + b.toNat % 128 * 2 ^ m) (m + 7) (count + 1) bs]

#print axioms huffmanCode_eq
#print axioms codeBits_eq
#print axioms symbolBits_eq
#print axioms eosBits_eq
#print axioms bitsToByte_eq
#print axioms packBits_eq
#print axioms packBits_differs_unaligned
#print axioms huffmanEncode_eq
#print axioms huffmanDecodes_iff
#print axioms bytesBits_eq
#print axioms matchSymbol_eq
#print axioms readSymbols_eq
#print axioms huffmanDecode_eq
#print axioms contBytes_base128
#print axioms intEncode_eq
#print axioms readIntCont_eq

end Qpack.CodecEquivalence

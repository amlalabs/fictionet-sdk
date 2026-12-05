module

public import JsonProofs.Lemmas.Base64SimdBlocks
public import JsonProofs.Lemmas.Base64SimdWordArithmetic
public import JsonProofs.Record.Base64.Model
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace JsonProtoSpec.Base64.Simd

open SimdSpec

private theorem word_ext (left right : BitVec 32)
    (h : ∀ i, i < 4 → left.toLEBytes[i]! = right.toLEBytes[i]!) : left = right := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hb : bit % 8 < 8 := by omega
  have leftBit := BitVec.testBit_getElem!_toLEBytes left (bit / 8) (bit % 8) hb
  have rightBit := BitVec.testBit_getElem!_toLEBytes right (bit / 8) (bit % 8) hb
  change left.toLEBytes[bit / 8]!.getLsbD (bit % 8) = _ at leftBit
  change right.toLEBytes[bit / 8]!.getLsbD (bit % 8) = _ at rightBit
  rw [BitVec.getElem!_eq_testBit_toNat, BitVec.testBit_toNat,
    show 8 * (bit / 8) + bit % 8 = bit by omega] at leftBit rightBit
  rw [← leftBit, ← rightBit, h (bit / 8) (by omega)]

private theorem word_mapped {n : Nat} (value : Lanes n) (f : BitVec 32 → BitVec 32)
    (group : Nat) (room : 4 * group + 3 < n) :
    Lanes.word (Lanes.mapWords value f) group = f (Lanes.word value group) := by
  apply word_ext
  intro i hi
  rw [word_byte _ _ _ hi (by omega)]
  simp only [Lanes.mapWords, Vector.getElem_ofFn]
  rw [show (4 * group + i) / 4 = group by omega, show (4 * group + i) % 4 = i by omega]

private theorem word_and {n : Nat} (left right : Lanes n) (group : Nat) (room : 4 * group + 3 < n) :
    Lanes.word (Lanes.and left right) group = Lanes.word left group &&& Lanes.word right group := by
  apply word_ext
  intro i hi
  have inside : 4 * group + i < n := by omega
  rw [word_byte _ _ _ hi inside, word_byte_and, word_byte _ _ _ hi inside,
    word_byte _ _ _ hi inside]
  simp only [Lanes.and, Vector.getElem_ofFn, Fin.getElem_fin]

private theorem word_or {n : Nat} (left right : Lanes n) (group : Nat) (room : 4 * group + 3 < n) :
    Lanes.word (Lanes.or left right) group = Lanes.word left group ||| Lanes.word right group := by
  apply word_ext
  intro i hi
  have inside : 4 * group + i < n := by omega
  rw [word_byte _ _ _ hi inside, word_byte_or, word_byte _ _ _ hi inside,
    word_byte _ _ _ hi inside]
  simp only [Lanes.or, Vector.getElem_ofFn, Fin.getElem_fin]

private theorem word_repeated (word : BitVec 32) (group : Nat) (room : 4 * group + 3 < 16) :
    Lanes.word (repeatedWord word) group = word := by
  apply word_ext
  intro i hi
  rw [word_byte _ _ _ hi (by omega)]
  simp only [repeatedWord, Vector.getElem_ofFn]
  rw [show (4 * group + i) % 4 = i by omega]

/-- The encoder's vector circuit applies its packed-word circuit in each group. -/
theorem encodeSextets_word (block : Lanes 16) (group : Nat) (room : 4 * group + 3 < 16) :
    Lanes.word (encodeSextets block) group =
      encodeWord (Lanes.word (Lanes.shuffle block encodeGather) group) := by
  simp only [encodeSextets, encodeWord, Lanes.shl32, Lanes.shr32,
    word_and _ _ _ room, word_or _ _ _ room, word_mapped _ _ _ room, word_repeated _ _ room]
  rfl

private theorem decode_pair_word_eq (word : BitVec 32) :
    (let lead := (word <<< 6) &&& 0x0fc00fc0#32
     let trail := (word >>> 8) &&& 0x00ff003f#32
     let pairs := lead ||| trail
     (((pairs <<< 12) &&& 0x00fff000#32) ||| (pairs >>> 16))) = decodeWord word := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  interval_cases bit <;> simp [decodeWord]

/-- The pre-gather decoder circuit applies its packed-word circuit in each group. -/
theorem decodePacked_word (sextets : Lanes 16) (group : Nat) (room : 4 * group + 3 < 16) :
    Lanes.word (decodePacked sextets) group = decodeWord (Lanes.word sextets group) := by
  simp only [decodePacked, Lanes.shl32, Lanes.shr32,
    word_and _ _ _ room, word_or _ _ _ room, word_mapped _ _ _ room, word_repeated _ _ room]
  exact decode_pair_word_eq _

private theorem gather_lane (block index : Lanes 16) (i : Nat) (hi : i < 16) :
    (Lanes.shuffle block index).getD i 0 =
      block.getD (index.getD i 0 &&& 15#8).toNat 0 := by
  rw [getD_lane _ _ hi, shuffle_lane block index i hi, getD_lane index i hi]
  rfl

private theorem encode_gather_positions (group : Fin 4) :
    (encodeGather.getD (4 * group.val) 0 &&& 15#8).toNat = 3 * group.val + 2 ∧
    (encodeGather.getD (4 * group.val + 1) 0 &&& 15#8).toNat = 3 * group.val + 1 ∧
    (encodeGather.getD (4 * group.val + 2) 0 &&& 15#8).toNat = 3 * group.val ∧
    (encodeGather.getD (4 * group.val + 3) 0 &&& 15#8).toNat = 15 := by
  revert group
  decide

private theorem decode_gather_positions (group : Fin 4) :
    (decodeGather.getD (3 * group.val) 0 &&& 15#8).toNat = 4 * group.val + 2 ∧
    (decodeGather.getD (3 * group.val + 1) 0 &&& 15#8).toNat = 4 * group.val + 1 ∧
    (decodeGather.getD (3 * group.val + 2) 0 &&& 15#8).toNat = 4 * group.val := by
  revert group
  decide

private theorem word_byte_getD {n : Nat} (value : Lanes n) (group i : Nat) (hi : i < 4)
    (room : 4 * group + i < n) :
    (Lanes.word value group).toLEBytes[i]! = value.getD (4 * group + i) 0 := by
  rw [word_byte value group i hi room, getD_lane value _ room]

private theorem symbols_getD (sextets : Lanes 16) (i : Nat) (hi : i < 16)
    (valid : (sextets.getD i 0).toNat < 64) :
    ((symbols sextets).getD i 0).toNat = symbol (sextets.getD i 0).toNat := by
  rw [getD_lane sextets i hi] at valid
  rw [getD_lane (symbols sextets) i hi, symbols_lane sextets i hi, getD_lane sextets i hi,
    ← b64Symbol_eq]
  exact symbolLane_refines _ valid

/-- Each four-symbol group of the block circuit encodes its own three input bytes. -/
theorem encode_group_refines (block : Lanes 16) (group : Nat) (inside : group < 4) :
    let a := (block.getD (3 * group) 0).toNat
    let b := (block.getD (3 * group + 1) 0).toNat
    let c := (block.getD (3 * group + 2) 0).toNat
    let text := symbols (encodeSextets block)
    (text.getD (4 * group) 0).toNat = symbol (a / 4) ∧
    (text.getD (4 * group + 1) 0).toNat = symbol (a % 4 * 16 + b / 16) ∧
    (text.getD (4 * group + 2) 0).toNat = symbol (b % 16 * 4 + c / 64) ∧
    (text.getD (4 * group + 3) 0).toNat = symbol (c % 64) := by
  let a := (block.getD (3 * group) 0).toNat
  let b := (block.getD (3 * group + 1) 0).toNat
  let c := (block.getD (3 * group + 2) 0).toNat
  let pad := (block.getD 15 0).toNat
  let inputWord := Lanes.word (Lanes.shuffle block encodeGather) group
  obtain ⟨e0, e1, e2, e3⟩ := encode_gather_positions ⟨group, inside⟩
  have layout : inputWord.toNat = c + b * 256 + a * 65536 + pad * 16777216 := by
    simp only [inputWord, word_toNat, gather_lane _ _ _ (by omega : 4 * group < 16),
      gather_lane _ _ _ (by omega : 4 * group + 1 < 16),
      gather_lane _ _ _ (by omega : 4 * group + 2 < 16),
      gather_lane _ _ _ (by omega : 4 * group + 3 < 16), e0, e1, e2, e3, a, b, c, pad]
  have ha : a < 256 := (block.getD (3 * group) 0).isLt
  have hb : b < 256 := (block.getD (3 * group + 1) 0).isLt
  have hc : c < 256 := (block.getD (3 * group + 2) 0).isLt
  have fields := encodeWord_bytes inputWord a b c pad ha hb hc layout
  have hw : Lanes.word (encodeSextets block) group = encodeWord inputWord :=
    encodeSextets_word block group (by omega)
  rw [← hw, word_byte_getD _ _ 0 (by decide) (by omega),
    word_byte_getD _ _ 1 (by decide) (by omega), word_byte_getD _ _ 2 (by decide) (by omega),
    word_byte_getD _ _ 3 (by decide) (by omega)] at fields
  obtain ⟨f0, f1, f2, f3⟩ := fields
  simp only [Nat.add_zero] at f0
  change ((symbols (encodeSextets block)).getD (4 * group) 0).toNat = symbol (a / 4) ∧
    ((symbols (encodeSextets block)).getD (4 * group + 1) 0).toNat = symbol (a % 4 * 16 + b / 16) ∧
    ((symbols (encodeSextets block)).getD (4 * group + 2) 0).toNat = symbol (b % 16 * 4 + c / 64) ∧
    ((symbols (encodeSextets block)).getD (4 * group + 3) 0).toNat = symbol (c % 64)
  rw [symbols_getD _ _ (by omega) (by rw [f0]; omega), f0,
    symbols_getD _ _ (by omega) (by rw [f1]; omega), f1,
    symbols_getD _ _ (by omega) (by rw [f2]; omega), f2,
    symbols_getD _ _ (by omega) (by rw [f3]; omega), f3]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Each three-byte group produced by the block is the scalar sextet packing. -/
theorem decode_group_refines (sextets : Lanes 16) (group : Nat) (inside : group < 4)
    (fits : ∀ i (hi : i < 16), sextets[i].toNat < 64) :
    let p := (sextets.getD (4 * group) 0).toNat
    let q := (sextets.getD (4 * group + 1) 0).toNat
    let r := (sextets.getD (4 * group + 2) 0).toNat
    let s := (sextets.getD (4 * group + 3) 0).toNat
    let raw := decodeGathered sextets
    (raw.getD (3 * group) 0).toNat = p * 4 + q / 16 ∧
    (raw.getD (3 * group + 1) 0).toNat = q % 16 * 16 + r / 4 ∧
    (raw.getD (3 * group + 2) 0).toNat = r % 4 * 64 + s := by
  have bound (i : Nat) (hi : i < 16) : (sextets.getD i 0).toNat < 64 := by
    rw [getD_lane sextets i hi]
    exact fits i hi
  have fields := decodeWord_bytes (Lanes.word sextets group)
    (sextets.getD (4 * group) 0).toNat (sextets.getD (4 * group + 1) 0).toNat
    (sextets.getD (4 * group + 2) 0).toNat (sextets.getD (4 * group + 3) 0).toNat
    (bound _ (by omega)) (bound _ (by omega)) (bound _ (by omega)) (bound _ (by omega))
    (word_toNat sextets group)
  rw [← decodePacked_word sextets group (by omega), word_byte_getD _ _ 2 (by decide) (by omega),
    word_byte_getD _ _ 1 (by decide) (by omega), word_byte_getD _ _ 0 (by decide) (by omega)] at fields
  obtain ⟨d0, d1, d2⟩ := decode_gather_positions ⟨group, inside⟩
  simpa only [decodeGathered, gather_lane _ _ _ (by omega : 3 * group < 16),
    gather_lane _ _ _ (by omega : 3 * group + 1 < 16),
    gather_lane _ _ _ (by omega : 3 * group + 2 < 16), d0, d1, d2, Nat.add_zero] using fields

end JsonProtoSpec.Base64.Simd

import FictionetEngineMptcp.Groups.capability_key_identity
import FictionetEngineMptcp.Groups.capability_Scalar_Insts_Fictionet_engine_mptcpCapabilitySha256
import MptcpProtoSpec.Encode
import MptcpRustProofs.Witness

universe u

namespace MptcpRustProofs.Capability

open Aeneas Aeneas.Std Result fictionet_engine_mptcp MptcpSpec

private def word (x : U32) : UInt32 := ⟨x.bv⟩

private def doubleWord (x : U64) : UInt64 := ⟨x.bv⟩

private theorem add_word (x y : U32) :
    word (core.num.U32.wrapping_add x y) = word x + word y := rfl

private theorem xor_word (x y : U32) : word (x ^^^ y) = word x ^^^ word y := rfl

private theorem and_word (x y : U32) : word (x &&& y) = word x &&& word y := rfl

private theorem not_word (x : U32) : word (~~~ x) = ~~~ word x := rfl

private theorem rotr_word (x n : U32) (positive : 0 < n.val) (hn : n.val < 32) :
    word (core.num.U32.rotate_right x n) = Sha256.rotr (word x) (word n) := by
  apply UInt32.toBitVec_inj.mp
  simp only [word, core.num.U32.rotate_right, UScalar.rotate_right, Sha256.rotr,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft,
    UInt32.toBitVec_sub]
  unfold BitVec.rotateRight
  have h2 : (32#32 - n.bv).toNat = 32 - n.val := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · exact BitVec.le_def.mpr (by simpa using Nat.le_of_lt hn)
  simp [BitVec.rotateRightAux, h2, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show 32 - n.val < 32 by omega)]

private theorem shr_word (x n : U32) (hn : n.val < 32) :
    (x >>> n) = ok ⟨(word x >>> word n).toBitVec⟩ := by
  change UScalar.shiftRight x n.val = _
  simp [UScalar.shiftRight, UScalarTy.numBits, hn, word, UInt32.toBitVec_shiftRight,
    Nat.mod_eq_of_lt hn]

private def view (s : capability.State) : Sha256.State :=
  ⟨word s.a, word s.b, word s.c, word s.d, word s.e, word s.f, word s.g, word s.h⟩

private theorem initial_view : view capability.INITIAL = Sha256.H0 := by
  rw [capability.INITIAL]
  rfl

theorem round_spec (s : capability.State) (k w : U32) :
    capability.State.round s k w ⦃ next => view next = Sha256.round (view s) (word k) (word w) ⦄ := by
  simp only [capability.State.round, lift, bind_ok, WP.spec_ok, view, Sha256.round,
    add_word, xor_word, and_word, not_word]
  simp (disch := decide) only [rotr_word]
  rfl

private abbrev Words := Std.Array U32 64#usize

private theorem read_word (w : Words) (i : Usize) (hi : i.val < 64) :
    Std.Array.index_usize w i = ok (w.val.getD i.val 0#u32) := by
  have bound : i.val < w.val.length := by simpa
  simp [Std.Array.index_usize, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]

private theorem write_word (w : Words) (i : Usize) (hi : i.val < 64) (x : U32) :
    Std.Array.update w i x = ok (w.set i x) := by
  have bound : i.val < w.val.length := by simpa
  simp [Std.Array.update, List.getElem?_eq_getElem bound]
  rfl

private def nextWord (get : Nat → UInt32) (i : Nat) : UInt32 :=
  let x := get (i - 15)
  let y := get (i - 2)
  let s0 := Sha256.rotr x 7 ^^^ Sha256.rotr x 18 ^^^ (x >>> 3)
  let s1 := Sha256.rotr y 17 ^^^ Sha256.rotr y 19 ^^^ (y >>> 10)
  get (i - 16) + s0 + get (i - 7) + s1

private theorem word_toUInt32 (x : UInt32) : word ⟨x.toBitVec⟩ = x := by cases x; rfl

theorem extend_word_spec (w : Words) (i : Usize) (lo : 16 ≤ i.val) (hi : i.val < 64) :
    capability.extend_word w i ⦃ v =>
      word v = nextWord (fun j => word (w.val.getD j 0#u32)) i.val ⦄ := by
  unfold capability.extend_word
  step as ⟨a, ha⟩
  rw [read_word _ _ (by omega), bind_ok]
  step as ⟨b, hb⟩
  rw [read_word _ _ (by omega), bind_ok]
  simp (disch := decide) only [lift, bind_ok, shr_word]
  step as ⟨c, hc⟩
  rw [read_word _ _ (by omega), bind_ok]
  step as ⟨d, hd⟩
  rw [read_word _ _ (by omega), bind_ok]
  simp (disch := decide) only [WP.spec_ok, nextWord, add_word, xor_word,
    word_toUInt32, rotr_word, ha, hb, hc, hd]
  rfl

private def partialSchedule (block : Bytes) (n : Nat) : _root_.Array UInt32 :=
  (List.range n).foldl (fun w t => w.push (nextWord (fun j => w.getD j 0) (t + 16)))
    ((List.range 16).map fun i => u32 ((block.drop (4 * i)).take 4)).toArray

private theorem schedule_eq (block : Bytes) :
    Sha256.schedule block = partialSchedule block 48 := rfl

private theorem partialSchedule_size (block : Bytes) (n : Nat) :
    (partialSchedule block n).size = 16 + n := by
  induction n with
  | zero => simp [partialSchedule]
  | succ n ih =>
    simp only [partialSchedule, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Array.size_push] at ih ⊢
    omega

private theorem partialSchedule_succ (block : Bytes) (n : Nat) :
    partialSchedule block (n + 1) =
      let w := partialSchedule block n
      w.push (nextWord (fun j => w.getD j 0) (n + 16)) := by
  simp [partialSchedule, List.range_succ, List.foldl_append]

private def Prefix (words : Words) (w : _root_.Array UInt32) (n : Nat) : Prop :=
  ∀ j, j < n → word (words.val.getD j 0#u32) = w.getD j 0

private theorem extend_prefix (w : Words) (i : Usize) (lo : 16 ≤ i.val) (hi : i.val < 64)
    (block : Bytes) (agrees : Prefix w (partialSchedule block (i.val - 16)) i.val)
    (x : U32) (hx : word x = nextWord (fun j => word (w.val.getD j 0#u32)) i.val) :
    Prefix (w.set i x) (partialSchedule block (i.val + 1 - 16)) (i.val + 1) := by
  have size : (partialSchedule block (i.val - 16)).size = i.val := by
    rw [partialSchedule_size]; omega
  have next : word x =
      nextWord (fun j => (partialSchedule block (i.val - 16)).getD j 0) i.val := by
    rw [hx, nextWord, nextWord]
    simp only [agrees _ (by omega : i.val - 15 < i.val),
      agrees _ (by omega : i.val - 2 < i.val),
      agrees _ (by omega : i.val - 16 < i.val),
      agrees _ (by omega : i.val - 7 < i.val)]
  intro j hj
  rw [show i.val + 1 - 16 = i.val - 16 + 1 by omega, partialSchedule_succ]
  simp only [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set,
    _root_.Array.getD_eq_getD_getElem?, _root_.Array.getElem?_push, size]
  by_cases same : i.val = j
  · subst j
    simpa [hi, show i.val - 16 + 16 = i.val by omega] using next
  · have old : j < i.val := by omega
    simpa [same, Ne.symm same, List.getD_eq_getElem?_getD, _root_.Array.getD_eq_getD_getElem?]
      using agrees j old

private theorem extend_loop_spec (block : Bytes) (w : Words) (i : Usize)
    (lo : 16 ≤ i.val) (hi : i.val ≤ 64)
    (agrees : Prefix w (partialSchedule block (i.val - 16)) i.val) :
    capability.extend_loop w i ⦃ r => Prefix r (Sha256.schedule block) 64 ⦄ := by
  generalize distance : 64 - i.val = remaining
  induction remaining using Nat.strong_induction_on generalizing w i with
  | _ remaining ih =>
    rw [capability.extend_loop]
    split
    · rename_i test
      have lt : i.val < 64 := (UScalar.lt_equiv _ _).mp test
      step with extend_word_spec w i lo lt as ⟨x, hx⟩
      rw [write_word _ _ lt, bind_ok]
      step as ⟨next, hn⟩
      exact ih _ (by omega) _ _ (by omega) (by omega)
        (by simpa only [hn] using extend_prefix w i lo lt block agrees x hx) rfl
    · rename_i test
      have last : i.val = 64 := by
        have := (UScalar.lt_equiv i 64#usize).not.mp test
        simp at this
        omega
      simpa [WP.spec_ok, last, schedule_eq] using agrees

private theorem round_constants : capability.ROUND.val.map word = Sha256.K.toList := by
  rw [capability.ROUND]
  decide +kernel

private theorem round_constant (i : Nat) (hi : i < 64) :
    word (capability.ROUND.val.getD i 0#u32) = Sha256.K.getD i 0 := by
  have len : i < capability.ROUND.val.length := by simpa
  simp only [List.getD_eq_getElem?_getD, _root_.Array.getD_eq_getD_getElem?]
  rw [← _root_.Array.getElem?_toList, ← round_constants]
  simp [List.getElem?_eq_getElem len]

private def roundAt (w : _root_.Array UInt32) (s : Sha256.State) (i : Nat) : Sha256.State :=
  Sha256.round s (Sha256.K.getD i 0) (w.getD i 0)

private theorem rounds_loop_spec (words : Words) (w : _root_.Array UInt32)
    (agrees : Prefix words w 64) (initial : Sha256.State) (s : capability.State)
    (i : Usize) (hi : i.val ≤ 64)
    (rel : view s = (List.range i.val).foldl (roundAt w) initial) :
    capability.State.rounds_loop s words i ⦃ r =>
      view r = (List.range 64).foldl (roundAt w) initial ⦄ := by
  generalize distance : 64 - i.val = remaining
  induction remaining using Nat.strong_induction_on generalizing s i with
  | _ remaining ih =>
    rw [capability.State.rounds_loop]
    split
    · rename_i test
      have lt : i.val < 64 := (UScalar.lt_equiv _ _).mp test
      rw [read_word _ _ lt, bind_ok, read_word _ _ lt, bind_ok]
      step with round_spec as ⟨r, hr⟩
      step as ⟨next, hn⟩
      refine ih _ (by omega) _ _ (by omega) ?_ rfl
      rw [hn, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← rel, hr]
      simp only [roundAt, round_constant i.val lt, agrees i.val lt]
    · rename_i test
      have last : i.val = 64 := by
        have := (UScalar.lt_equiv i 64#usize).not.mp test
        simp at this
        omega
      simpa [WP.spec_ok, last] using rel

private theorem be32_length (x : UInt32) : (be32 x).length = 4 := by simp [be32]

private theorem word_ofNat (x : U32) : word x = UInt32.ofNat x.val := by
  apply UInt32.toBitVec_inj.mp
  exact (U32.BitVec_ofNat_val x).symm

/-! ## The block and the trait's contract -/

private abbrev Block := Std.Array U8 64#usize

/-- A block's octets, as the spec writes bytes. -/
def octets (b : Block) : Bytes := b.val.map fun x => ⟨x.bv⟩

/-- The eight words of a hash value, H0 first. -/
def stateWords (s : Sha256.State) : List UInt32 := [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

/-- An instance of the crate's `Sha256` trait meets SHA-256 (RFC 6234 §6.2)
on one-block messages: for every 64-octet block it returns, without failing,
the hash value that compressing the block into H(0) gives. -/
def MeetsSha256 {H : Type u} (inst : capability.Sha256 H) : Prop :=
  ∀ b : Block, inst.first_block b ⦃ s =>
    s.val.map word = stateWords (Sha256.compress Sha256.H0 (octets b)) ⦄

/-! ## The scalar instance meets the contract -/

private theorem read_octet (b : Block) (i : Usize) (hi : i.val < 64) :
    Std.Array.index_usize b i = ok (b.val.getD i.val 0#u8) := by
  have bound : i.val < b.val.length := by simpa
  simp [Std.Array.index_usize, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]

private theorem octets_window (b : Block) (j : Nat) (hj : j < 16) :
    ((octets b).drop (4 * j)).take 4 =
      [⟨(b.val.getD (4 * j) 0#u8).bv⟩, ⟨(b.val.getD (4 * j + 1) 0#u8).bv⟩,
        ⟨(b.val.getD (4 * j + 2) 0#u8).bv⟩, ⟨(b.val.getD (4 * j + 3) 0#u8).bv⟩] := by
  have len : b.val.length = 64 := by simp
  apply List.ext_getElem
  · simp [octets, len]
    omega
  · intro i h1 h2
    have hi : i < 4 := by simpa using h2
    simp only [octets, List.getElem_take, List.getElem_drop, List.getElem_map]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 * j < b.val.length by omega),
        List.getElem?_eq_getElem (show 4 * j + 1 < b.val.length by omega),
        List.getElem?_eq_getElem (show 4 * j + 2 < b.val.length by omega),
        List.getElem?_eq_getElem (show 4 * j + 3 < b.val.length by omega)]

private theorem u32_four (a b c d : U8) :
    u32 [⟨a.bv⟩, ⟨b.bv⟩, ⟨c.bv⟩, ⟨d.bv⟩] =
      UInt32.ofNat (((a.val * 256 + b.val) * 256 + c.val) * 256 + d.val) := by
  change UInt32.ofNat (Wire.beNat [a, b, c, d]) = _
  simp [Wire.beNat]

/-- The first `n` schedule words are the block's octets read four at a time. -/
private def Read (b : Block) (words : Words) (n : Nat) : Prop :=
  ∀ j, j < n → word (words.val.getD j 0#u32) = u32 (((octets b).drop (4 * j)).take 4)

private theorem read_next (b : Block) (words : Words) (i : Usize) (hi : i.val < 16)
    (read : Read b words i.val) (x : U32)
    (hx : x.val = (((b.val.getD (4 * i.val) 0#u8).val * 256 + (b.val.getD (4 * i.val + 1) 0#u8).val) *
      256 + (b.val.getD (4 * i.val + 2) 0#u8).val) * 256 + (b.val.getD (4 * i.val + 3) 0#u8).val) :
    Read b (words.set i x) (i.val + 1) := by
  intro j hj
  have bound : i.val < words.val.length := by simp; omega
  simp only [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases same : i.val = j
  · subst j
    simp only [bound, ↓reduceIte, Option.getD_some]
    rw [octets_window b i.val hi, u32_four, word_ofNat, hx]
  · have old := read j (by omega)
    simp only [List.getD_eq_getElem?_getD] at old
    simpa [same] using old

private theorem message_words_loop_spec (b : Block) (words : Words) (i : Usize)
    (hi : i.val ≤ 16) (read : Read b words i.val) :
    capability.message_words_loop b words i ⦃ r => Read b r 16 ⦄ := by
  generalize distance : 16 - i.val = remaining
  induction remaining using Nat.strong_induction_on generalizing words i with
  | _ remaining ih =>
    rw [capability.message_words_loop]
    split
    · rename_i test
      have lt : i.val < 16 := (UScalar.lt_equiv _ _).mp test
      step as ⟨p0, hp0⟩
      simp only [lift, bind_ok]
      rw [read_octet _ _ (by omega), bind_ok]
      have o0 := Wire.val_lt (b.val.getD p0.val 0#u8)
      have e0 := core.convert.num.FromU32U8.from_val_eq (b.val.getD p0.val 0#u8)
      step as ⟨m0, hm0⟩
      step as ⟨at1, hat1⟩
      rw [read_octet _ _ (by omega), bind_ok]
      have o1 := Wire.val_lt (b.val.getD at1.val 0#u8)
      have e1 := core.convert.num.FromU32U8.from_val_eq (b.val.getD at1.val 0#u8)
      step as ⟨s1, hs1⟩
      step as ⟨m1, hm1⟩
      step as ⟨at2, hat2⟩
      rw [read_octet _ _ (by omega), bind_ok]
      have o2 := Wire.val_lt (b.val.getD at2.val 0#u8)
      have e2 := core.convert.num.FromU32U8.from_val_eq (b.val.getD at2.val 0#u8)
      step as ⟨s2, hs2⟩
      step as ⟨m2, hm2⟩
      step as ⟨at3, hat3⟩
      rw [read_octet _ _ (by omega), bind_ok]
      have o3 := Wire.val_lt (b.val.getD at3.val 0#u8)
      have e3 := core.convert.num.FromU32U8.from_val_eq (b.val.getD at3.val 0#u8)
      step as ⟨x, hx⟩
      rw [write_word _ _ (by omega), bind_ok]
      step as ⟨next, hn⟩
      refine ih _ (by omega) _ _ (by omega) ?_ rfl
      rw [hn]
      apply read_next b words i lt read x
      have a1 : at1.val = 4 * i.val + 1 := by omega
      have a2 : at2.val = 4 * i.val + 2 := by omega
      have a3 : at3.val = 4 * i.val + 3 := by omega
      have a0 : p0.val = 4 * i.val := by omega
      rw [hx, hm2, hs2, hm1, hs1, hm0, e0, e1, e2, e3, a0, a1, a2, a3]
    · rename_i test
      have last : i.val = 16 := by
        have := (UScalar.lt_equiv i 16#usize).not.mp test
        simp at this
        omega
      simpa [WP.spec_ok, last] using read

private theorem read_prefix (b : Block) (w : Words) (h : Read b w 16) :
    Prefix w (partialSchedule (octets b) 0) 16 := by
  intro j hj
  rw [h j hj]
  simp [partialSchedule, hj, _root_.Array.getD_eq_getD_getElem?]

/-- The proved instance: the crate's portable SHA-256 meets the contract. -/
theorem scalar_meets_sha256 :
    MeetsSha256 capability.Scalar.Insts.Fictionet_engine_mptcpCapabilitySha256 := by
  intro b
  change capability.Scalar.Insts.Fictionet_engine_mptcpCapabilitySha256.first_block b ⦃ _ ⦄
  unfold capability.Scalar.Insts.Fictionet_engine_mptcpCapabilitySha256.first_block
    capability.message_words
  step with message_words_loop_spec b _ 0#usize (by decide) (by intro j hj; simp at hj)
    as ⟨w, hw⟩
  change (do
    let words1 ← capability.extend_loop w 16#usize
    _) ⦃ _ ⦄
  step with extend_loop_spec (octets b) w 16#usize (by decide) (by decide) (read_prefix b w hw)
    as ⟨expanded, he⟩
  step with rounds_loop_spec expanded (Sha256.schedule (octets b)) he Sha256.H0
    capability.INITIAL 0#usize (by decide) initial_view as ⟨hashed, hh⟩
  simp only [lift, bind_ok, WP.spec_ok]
  have target : stateWords (Sha256.compress Sha256.H0 (octets b)) =
      [(view capability.INITIAL).a + (view hashed).a, (view capability.INITIAL).b + (view hashed).b,
        (view capability.INITIAL).c + (view hashed).c, (view capability.INITIAL).d + (view hashed).d,
        (view capability.INITIAL).e + (view hashed).e, (view capability.INITIAL).f + (view hashed).f,
        (view capability.INITIAL).g + (view hashed).g,
        (view capability.INITIAL).h + (view hashed).h] := by
    rw [initial_view, hh]
    rfl
  rw [target]
  rfl

#print axioms scalar_meets_sha256

/-! ## The padded key -/

private def block (key : U64) : Bytes := Sha256.pad (be64 (doubleWord key))

private theorem block_size (key : U64) : (block key).length = 64 := by
  unfold block Sha256.pad
  simp [be64]

private theorem write_octet (b : Block) (i : Usize) (hi : i.val < 64) (x : U8) :
    Std.Array.update b i x = ok (b.set i x) := by
  have bound : i.val < b.val.length := by simpa
  simp [Std.Array.update, List.getElem?_eq_getElem bound]
  rfl

/-- A shift right of a key by fewer than 64 bits. -/
private theorem shr_value (key : U64) (s : U32) (hs : s.val < 64) :
    ∃ y : U64, (key >>> s) = ok y ∧ y.val = key.val / 2 ^ s.val := by
  refine ⟨⟨key.bv >>> s.val⟩, ?_, ?_⟩
  · change UScalar.shiftRight key s.val = _
    simp [UScalar.shiftRight, UScalarTy.numBits, hs]
  · simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem low_octet (key : U64) :
    UScalar.cast .U8 key = Wire.byte (key.val / 2 ^ 0) := by
  apply UScalar.eq_of_val_eq
  rw [Wire.byte_val]
  simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth,
    pow_zero, Nat.div_one]

/-- The padded key, as the spec writes it: the key's eight octets, 0x80,
54 zeros and the length octet 64. -/
private theorem block_octets (key : U64) :
    block key = (Wire.beBytes 8 key.val ++ [128#u8] ++ List.replicate 54 0#u8 ++ [64#u8]).map
      fun x => ⟨x.bv⟩ := by
  unfold block Sha256.pad
  have len : (be64 (doubleWord key)).length = 8 := by simp [be64]
  rw [len]
  simp only [be64, beBytes, List.map_append]
  rfl

set_option maxHeartbeats 4000000 in
private theorem padded_key_spec (key : U64) :
    capability.padded_key key ⦃ b => octets b = block key ⦄ := by
  obtain ⟨y56, e56, v56⟩ := shr_value key 56#u32 (by scalar_tac)
  obtain ⟨y48, e48, v48⟩ := shr_value key 48#u32 (by scalar_tac)
  obtain ⟨y40, e40, v40⟩ := shr_value key 40#u32 (by scalar_tac)
  obtain ⟨y32, e32, v32⟩ := shr_value key 32#u32 (by scalar_tac)
  obtain ⟨y24, e24, v24⟩ := shr_value key 24#u32 (by scalar_tac)
  obtain ⟨y16, e16, v16⟩ := shr_value key 16#u32 (by scalar_tac)
  obtain ⟨y8, e8, v8⟩ := shr_value key 8#u32 (by scalar_tac)
  replace v56 : y56.val = key.val / 2 ^ 56 := v56
  replace v48 : y48.val = key.val / 2 ^ 48 := v48
  replace v40 : y40.val = key.val / 2 ^ 40 := v40
  replace v32 : y32.val = key.val / 2 ^ 32 := v32
  replace v24 : y24.val = key.val / 2 ^ 24 := v24
  replace v16 : y16.val = key.val / 2 ^ 16 := v16
  replace v8 : y8.val = key.val / 2 ^ 8 := v8
  simp only [capability.padded_key, e56, e48, e40, e32, e24, e16, e8, lift, bind_ok, low_octet]
  rw [write_octet _ _ (by scalar_tac), bind_ok, write_octet _ _ (by scalar_tac), bind_ok,
    write_octet _ _ (by scalar_tac), bind_ok, write_octet _ _ (by scalar_tac), bind_ok,
    write_octet _ _ (by scalar_tac), bind_ok, write_octet _ _ (by scalar_tac), bind_ok,
    write_octet _ _ (by scalar_tac), bind_ok, write_octet _ _ (by scalar_tac), bind_ok,
    write_octet _ _ (by scalar_tac), bind_ok, write_octet _ _ (by scalar_tac), WP.spec_ok]
  rw [block_octets]
  simp only [octets, Std.Array.set_val_eq, Std.Array.repeat]
  congr 1
  simp [Wire.beBytes, List.replicate_succ, v56, v48, v40, v32, v24, v16, v8]

private def digestBytes (s : Sha256.State) : Bytes :=
  be32 s.a ++ be32 s.b ++ be32 s.c ++ be32 s.d ++
    be32 s.e ++ be32 s.f ++ be32 s.g ++ be32 s.h

private theorem hash_words (key : U64) :
    sha256 (be64 (doubleWord key)) = digestBytes (Sha256.compress Sha256.H0 (block key)) := by
  have single : Sha256.blocks (block key).length (block key) = [block key] := by
    have size := block_size key
    have nonempty : (block key).isEmpty = false := by
      cases h : block key <;> simp_all
    rw [size]
    simp only [Sha256.blocks, nonempty, Bool.false_eq_true, ↓reduceIte,
      List.take_of_length_le (by omega : (block key).length ≤ 64),
      List.drop_eq_nil_of_le (by omega : (block key).length ≤ 64), List.isEmpty_nil]
  simp only [sha256, ← show block key = Sha256.pad (be64 (doubleWord key)) from rfl,
    single, List.foldl_cons, List.foldl_nil, digestBytes]

private theorem digest_first (s : Sha256.State) :
    u32 ((digestBytes s).take 4) = s.a := by
  let rest := be32 s.b ++ be32 s.c ++ be32 s.d ++ be32 s.e ++ be32 s.f ++ be32 s.g ++ be32 s.h
  have take : (be32 s.a ++ rest).take 4 = be32 s.a := List.take_left' (be32_length s.a)
  exact (congrArg u32 take).trans (u32_be32 s.a)

private theorem digest_last (s : Sha256.State) :
    (digestBytes s).drop 24 = be32 s.g ++ be32 s.h := by
  let first := be32 s.a ++ be32 s.b ++ be32 s.c ++ be32 s.d ++ be32 s.e ++ be32 s.f
  let last := be32 s.g ++ be32 s.h
  have len : first.length = 24 := by simp [first]
  have drop : (first ++ last).drop 24 = last := List.drop_left' len
  simpa only [digestBytes, first, last, List.append_assoc] using drop

private theorem token_first (key : U64) :
    token (doubleWord key) = (Sha256.compress Sha256.H0 (block key)).a := by
  rw [token, hash_words, digest_first]

private theorem idsn_last (key : U64) :
    idsn (doubleWord key) =
      let s := Sha256.compress Sha256.H0 (block key)
      u64 (be32 s.g ++ be32 s.h) := by
  rw [idsn, hash_words, digest_last]

private def combine (hi lo : U32) : U64 :=
  (⟨(core.convert.num.FromU64U32.from hi).bv <<< 32⟩ : U64) |||
    core.convert.num.FromU64U32.from lo

private theorem combine_spec (hi lo : U32) :
    doubleWord (combine hi lo) = u64 (be32 (word hi) ++ be32 (word lo)) := by
  apply UInt64.toNat_inj.mp
  have hhi : hi.val < 2 ^ 32 := hi.bv.isLt
  have hlo : lo.val < 2 ^ 32 := lo.bv.isLt
  have fitShift : hi.val <<< 32 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have fitSum : hi.val * 2 ^ 32 + lo.val < 2 ^ 64 := by omega
  have append : beNat (be32 (word hi) ++ be32 (word lo)) =
      hi.val * 2 ^ 32 + lo.val := by
    simp only [beNat, List.map_append, Wire.beNat_append, List.length_map, be32_length]
    change beNat (be32 (word hi)) * 256 ^ 4 + beNat (be32 (word lo)) = _
    simp only [be32, beNat_beBytes]
    change hi.val % (2 ^ 32) * (2 ^ 32) + lo.val % (2 ^ 32) = _
    rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hlo]
  have value : (combine hi lo).val = hi.val * 2 ^ 32 + lo.val := by
    change ((core.convert.num.FromU64U32.from hi).val <<< 32) % (2 ^ 64) |||
      (core.convert.num.FromU64U32.from lo).val = _
    rw [core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU64U32.from_val_eq,
      Nat.mod_eq_of_lt fitShift, ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]
  change (combine hi lo).val = (UInt64.ofNat _).toNat
  rw [UInt64.toNat_ofNat', append]
  exact value.trans (Nat.mod_eq_of_lt fitSum).symm

private theorem read_state (s : Std.Array U32 8#usize) (i : Usize) (hi : i.val < 8) :
    Std.Array.index_usize s i = ok (s.val.getD i.val 0#u32) := by
  have bound : i.val < s.val.length := by simpa
  simp [Std.Array.index_usize, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound]

/-- The translated MP_CAPABLE helper returns normally for every key and every
SHA-256 instance that meets the contract. The token is the SHA-256 prefix and
the IDSN the suffix of the network-order key. -/
theorem key_identity_spec {H : Type u} (inst : capability.Sha256 H) (meets : MeetsSha256 inst)
    (key : U64) :
    capability.key_identity inst key ⦃ result =>
      word result.token = token (doubleWord key) ∧
      doubleWord result.idsn = idsn (doubleWord key) ⦄ := by
  unfold capability.key_identity
  step with padded_key_spec key as ⟨b, hb⟩
  step with meets b as ⟨hashed, hs⟩
  rw [hb] at hs
  have pick : ∀ i, word (hashed.val.getD i 0#u32) =
      (stateWords (Sha256.compress Sha256.H0 (block key))).getD i (word 0#u32) := by
    intro i
    rw [← hs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      Option.getD_map]
  rw [read_state _ _ (by scalar_tac), bind_ok, read_state _ _ (by scalar_tac), bind_ok]
  simp only [lift, bind_ok]
  let hi := hashed.val.getD (6#usize).val 0#u32
  let lo := hashed.val.getD (7#usize).val 0#u32
  have shifted : (core.convert.num.FromU64U32.from hi <<< 32#u32) =
      ok (⟨(core.convert.num.FromU64U32.from hi).bv <<< 32⟩ : U64) := rfl
  rw [shifted, bind_ok, read_state _ _ (by scalar_tac), bind_ok, WP.spec_ok]
  change word (hashed.val.getD (0#usize).val 0#u32) = _ ∧ doubleWord (combine hi lo) = _
  rw [token_first, idsn_last, combine_spec]
  unfold hi lo
  rw [pick, pick, pick]
  exact ⟨rfl, rfl⟩

#print axioms key_identity_spec

/-- The same statement for the proved scalar instance. -/
theorem scalar_key_identity_spec (key : U64) :
    capability.key_identity capability.Scalar.Insts.Fictionet_engine_mptcpCapabilitySha256 key
      ⦃ result =>
        word result.token = token (doubleWord key) ∧
        doubleWord result.idsn = idsn (doubleWord key) ⦄ :=
  key_identity_spec _ scalar_meets_sha256 key

private noncomputable def receiveIdentity (wire : List U8) :
    Result (Option capability.KeyIdentity) := do
  let decoded ← Witness.decodeOption wire
  match decoded with
  | some (.Ok (.Last (.Capable { keys := .Sender key, .. }))) =>
    let identity ←
      capability.key_identity capability.Scalar.Insts.Fictionet_engine_mptcpCapabilitySha256 key
    ok (some identity)
  | _ => ok none

/-- The translated parser supplies the wire key from a v1 MP_CAPABLE
SYN/ACK to the translated token and IDSN derivation. -/
theorem capable_syn_ack_identity :
    receiveIdentity Witness.capableSynAck ⦃ out => ∃ identity, out = some identity ∧
      word identity.token = token 0x0123456789abcdef ∧
      doubleWord identity.idsn = idsn 0x0123456789abcdef ⦄ := by
  simp only [receiveIdentity, Witness.decode_capable_syn_ack, bind_ok]
  step with scalar_key_identity_spec as ⟨identity, tokenOk, idsnOk⟩
  exact ⟨identity, rfl, tokenOk, idsnOk⟩

#print axioms capable_syn_ack_identity

end MptcpRustProofs.Capability

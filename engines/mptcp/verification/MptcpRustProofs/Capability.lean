import FictionetEngineMptcp.Groups.capability_key_identity
import MptcpProtoSpec.Encode
import MptcpRustProofs.Witness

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

private theorem beBytes_eight (n : Nat) :
    beBytes 8 n = beBytes 4 (n / 2 ^ 32) ++ beBytes 4 n := by
  simp only [beBytes, ← List.map_append]
  congr 1
  simp [Wire.beBytes, Nat.div_div_eq_div_mul]

private theorem be32_length (x : UInt32) : (be32 x).length = 4 := by simp [be32]

private theorem word_ofNat (x : U32) : word x = UInt32.ofNat x.val := by
  apply UInt32.toBitVec_inj.mp
  exact (U32.BitVec_ofNat_val x).symm

private theorem high_word (key : U64) :
    (key >>> 32#u32) = ok ⟨key.bv >>> 32⟩ := rfl

private theorem high_cast (key : U64) :
    word (UScalar.cast .U32 (⟨key.bv >>> 32⟩ : U64)) =
      UInt32.ofNat (key.val / 2 ^ 32) := by
  rw [word_ofNat]
  simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    UInt32.ofNat_mod_size]

private theorem low_cast (key : U64) :
    word (UScalar.cast .U32 key) = UInt32.ofNat key.val := by
  rw [word_ofNat]
  simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth,
    UInt32.ofNat_mod_size]

private def block (key : U64) : Bytes := Sha256.pad (be64 (doubleWord key))

private theorem block_layout (key : U64) :
    block key = beBytes 4 (key.val / 2 ^ 32) ++
      beBytes 4 key.val ++ [0x80] ++ List.replicate 54 0 ++ [64] := by
  unfold block Sha256.pad
  have len : (be64 (doubleWord key)).length = 8 := by simp [be64]
  rw [len]
  change beBytes 8 key.val ++ _ = _
  rw [beBytes_eight]
  rfl

private theorem block_size (key : U64) : (block key).length = 64 := by
  rw [block_layout]
  simp

set_option maxHeartbeats 1600000 in
private theorem pad_words (key : U64) :
    capability.padded_key key ⦃ w => Prefix w (partialSchedule (block key) 0) 16 ⦄ := by
  simp only [capability.padded_key, high_word, lift, bind_ok]
  rw [write_word _ _ (by decide), bind_ok, write_word _ _ (by decide), bind_ok,
    write_word _ _ (by decide), bind_ok, write_word _ _ (by decide), WP.spec_ok]
  intro j hj
  rw [block_layout]
  have all : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
      j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [partialSchedule, List.range_zero, List.foldl_nil,
    Std.Array.set_val_eq, Std.Array.repeat]
  · change word (UScalar.cast .U32 (⟨key.bv >>> 32⟩ : U64)) =
      u32 (beBytes 4 (key.val / 2 ^ 32))
    rw [high_cast, u32, beNat_beBytes]
    exact UInt32.ofNat_mod_size.symm
  · change word (UScalar.cast .U32 key) = u32 (beBytes 4 key.val)
    rw [low_cast, u32, beNat_beBytes]
    exact UInt32.ofNat_mod_size.symm
  all_goals
    simp [Std.Array.from_val, List.getD_eq_getElem?_getD, word, u32, beNat, beBytes,
      Wire.beBytes, Wire.beNat]
    decide +kernel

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

/-- The translated MP_CAPABLE helper returns normally for every key. The
token is the SHA-256 prefix and IDSN the suffix of the network-order key. -/
theorem key_identity_spec (key : U64) :
    capability.key_identity key ⦃ result =>
      word result.token = token (doubleWord key) ∧
      doubleWord result.idsn = idsn (doubleWord key) ⦄ := by
  unfold capability.key_identity
  step with pad_words key as ⟨w, hw⟩
  change (do
    let words ← capability.extend_loop w 16#usize
    _) ⦃ _ ⦄
  step with extend_loop_spec (block key) w 16#usize (by decide) (by decide) hw as ⟨expanded, he⟩
  step with rounds_loop_spec expanded (Sha256.schedule (block key)) he Sha256.H0
    capability.INITIAL 0#usize (by decide) initial_view as ⟨hashed, hh⟩
  simp only [lift, bind_ok]
  let hi := core.num.U32.wrapping_add capability.INITIAL.g hashed.g
  let lo := core.num.U32.wrapping_add capability.INITIAL.h hashed.h
  have shifted : (core.convert.num.FromU64U32.from hi <<< 32#u32) =
      ok (⟨(core.convert.num.FromU64U32.from hi).bv <<< 32⟩ : U64) := rfl
  rw [shifted, bind_ok, WP.spec_ok]
  change word (core.num.U32.wrapping_add capability.INITIAL.a hashed.a) = _ ∧
    doubleWord (combine hi lo) = _
  rw [token_first, idsn_last, combine_spec]
  unfold hi lo
  rw [add_word, add_word, add_word]
  change (view capability.INITIAL).a + (view hashed).a =
    (Sha256.compress Sha256.H0 (block key)).a ∧
    u64 (be32 ((view capability.INITIAL).g + (view hashed).g) ++
      be32 ((view capability.INITIAL).h + (view hashed).h)) = _
  rw [initial_view, hh]
  exact ⟨rfl, rfl⟩

#print axioms key_identity_spec

private noncomputable def receiveIdentity (wire : List U8) :
    Result (Option capability.KeyIdentity) := do
  let decoded ← Witness.decodeOption wire
  match decoded with
  | some (.Ok (.Last (.Capable { keys := .Sender key, .. }))) =>
    let identity ← capability.key_identity key
    ok (some identity)
  | _ => ok none

/-- The translated parser supplies the wire key from a v1 MP_CAPABLE
SYN/ACK to the translated token and IDSN derivation. -/
theorem capable_syn_ack_identity :
    receiveIdentity Witness.capableSynAck ⦃ out => ∃ identity, out = some identity ∧
      word identity.token = token 0x0123456789abcdef ∧
      doubleWord identity.idsn = idsn 0x0123456789abcdef ⦄ := by
  simp only [receiveIdentity, Witness.decode_capable_syn_ack, bind_ok]
  step with key_identity_spec as ⟨identity, tokenOk, idsnOk⟩
  exact ⟨identity, rfl, tokenOk, idsnOk⟩

#print axioms capable_syn_ack_identity

end MptcpRustProofs.Capability

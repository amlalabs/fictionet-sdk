module

public import HuffmanProofs.Effect.Table
import all FictionetProtoHuffman.Groups.huffman_decode_into_loop
import all FictionetProtoHuffman.Groups.huffman_decoded_len_loop
import all FictionetProtoHuffman.Groups.huffman_put_nibble

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman

namespace HuffmanProofs.Effect

/-- Outcome of `put_nibble` when the nibble hits `FAIL`. -/
structure PutNibbleEos (st nib : U8)
    (r : core.result.Result U8 huffman.Refusal × Slice U8 × Usize) : Prop where
  isFail : rowNat st.val nib.val = 65535
  errEq : r.1 = .Err (.Coding .Code)

/-- Outcome of `put_nibble` when a symbol is completed but the output slice is full. -/
structure PutNibbleRoom (st nib : U8) (room : Slice U8) (put : Usize)
    (r : core.result.Result U8 huffman.Refusal × Slice U8 × Usize) : Prop where
  notFail : rowNat st.val nib.val ≠ 65535
  emits : rowNat st.val nib.val % 256 < 15
  full : room.length ≤ put.val
  errEq : r.1 = .Err .Room

/-- Outcome of `put_nibble` when a symbol is completed and written at `put`. -/
structure PutNibbleEmit (st nib : U8) (room : Slice U8) (put : Usize) (nextState sym : U8)
    (r : core.result.Result U8 huffman.Refusal × Slice U8 × Usize) : Prop where
  notFail : rowNat st.val nib.val ≠ 65535
  emits : rowNat st.val nib.val % 256 < 15
  hasRoom : put.val < room.length
  resEq : r.1 = .Ok nextState
  stateVal : nextState.val = rowNat st.val nib.val % 256
  symVal : sym.val = rowNat st.val nib.val / 256 % 256
  roomEq : r.2.1 = room.set put sym
  putVal : r.2.2.val = put.val + 1

/-- Outcome of `put_nibble` when no symbol is completed. -/
structure PutNibbleStay (st nib : U8) (room : Slice U8) (put : Usize) (nextState : U8)
    (r : core.result.Result U8 huffman.Refusal × Slice U8 × Usize) : Prop where
  notFail : rowNat st.val nib.val ≠ 65535
  noEmit : ¬ rowNat st.val nib.val % 256 < 15
  resEq : r.1 = .Ok nextState
  stateVal : nextState.val = rowNat st.val nib.val % 256
  roomEq : r.2.1 = room
  putEq : r.2.2 = put

/-- Outcome of `put_nibble`. -/
inductive PutNibbleStep (st nib : U8) (room : Slice U8) (put : Usize)
    (r : core.result.Result U8 huffman.Refusal × Slice U8 × Usize) : Prop where
  | eos (h : PutNibbleEos st nib r)
  | room (h : PutNibbleRoom st nib room put r)
  | emit (nextState sym : U8) (h : PutNibbleEmit st nib room put nextState sym r)
  | stay (nextState : U8) (h : PutNibbleStay st nib room put nextState r)

theorem put_nibble_effect (st nib : U8) (hn : nib.val < 16) (room : Slice U8) (put : Usize) :
    ∃ r, huffman.put_nibble st nib room put = ok r ∧ PutNibbleStep st nib room put r := by
  unfold huffman.put_nibble
  obtain ⟨reached, hrow, hrv⟩ := row_effect st nib hn
  simp only [hrow, bind_ok]
  by_cases hr : rowNat st.val nib.val = 65535
  · have hfail : reached = huffman.FAIL := by
      rw [fail_eq]
      exact UScalar.val_eq_imp _ _ (by rw [hrv, hr]; rfl)
    simp only [hfail, ↓reduceIte]
    exact ⟨_, rfl, .eos { isFail := hr, errEq := rfl }⟩
  have hne : reached ≠ huffman.FAIL := by
    rw [fail_eq]
    intro h
    apply hr
    rw [← hrv, h]
    rfl
  simp only [hne, ↓reduceIte]
  obtain ⟨e, he, hev⟩ := emits_effect reached
  simp only [he, bind_ok]
  have hst' : (UScalar.cast .U8 reached).val = rowNat st.val nib.val % 256 := by
    rw [cast_u8_of_u16, hrv]
  by_cases hs1 : rowNat st.val nib.val % 256 < 15
  · have hne0 : (e != 0#usize) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      rw [h, hrv] at hev
      simp [hs1] at hev
    simp only [hne0, ↓reduceIte]
    obtain ⟨i2, hi2, hi2v, _⟩ := ok_of_spec (U16.ShiftRight_IScalar_spec reached 8#i32 (by decide)
      (by decide))
    have h8 : (8#i32).toNat = 8 := rfl
    rw [h8, Nat.shiftRight_eq_div_pow] at hi2v
    by_cases hfull : put ≥ Slice.len room
    · have hfv : room.length ≤ put.val := by
        have := (UScalar.le_equiv _ _).mp hfull
        simpa using this
      simp only [hfull, ↓reduceIte]
      exact ⟨_, rfl, .room {
        notFail := hr
        emits := hs1
        full := hfv
        errEq := rfl
      }⟩
    · have hfv : put.val < room.length := by
        have h := fun h => hfull ((UScalar.le_equiv _ _).mpr h)
        simp at h
        omega
      simp only [hfull, ↓reduceIte, hi2, bind_ok, lift]
      obtain ⟨s, hsu, hsv⟩ := ok_of_spec (Slice.update_spec room put (UScalar.cast .U8 i2)
        (by simpa using hfv))
      obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := put) (y := 1#usize)
        (by have h := room.property; have hrl : room.length = room.val.length := rfl
            have h1 : (1#usize).val = 1 := rfl; omega))
      simp only [hsu, hp1, bind_ok]
      exact ⟨_, rfl, .emit (UScalar.cast .U8 reached) (UScalar.cast .U8 i2) {
        notFail := hr
        emits := hs1
        hasRoom := hfv
        resEq := rfl
        stateVal := hst'
        symVal := by rw [cast_u8_of_u16, hi2v, hrv]
        roomEq := hsv
        putVal := by rw [hp1v]; rfl
      }⟩
  · have he0 : (e != 0#usize) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.val_eq_imp
      rw [hev, hrv]
      simp [hs1]
    simp only [he0, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    exact ⟨_, rfl, .stay (UScalar.cast .U8 reached) {
      notFail := hr
      noEmit := hs1
      resEq := rfl
      stateVal := hst'
      roomEq := rfl
      putEq := rfl
    }⟩

/-- Step contract for `decode_into_loop` parameterized by invariant `Inv` and postcondition `Post`. -/
structure DecodeIntoContract (coded : Slice U8)
    (Inv : Nat → U8 → Slice U8 → Usize → Prop)
    (Post : core.result.Result Usize huffman.Refusal × Slice U8 → Prop) : Prop where
  doneOk : ∀ (st : U8) (room : Slice U8) (put : Usize),
    Inv coded.length st room put → isPadded st.val → Post (.Ok put, room)
  doneErr : ∀ (st : U8) (room : Slice U8) (put : Usize),
    Inv coded.length st room put → ¬ isPadded st.val → Post (.Err (.Coding (padErrVal st.val)), room)
  highErr : ∀ (at_ : Nat) (hlt : at_ < coded.length) (st nib1 : U8) (room : Slice U8) (put : Usize)
      (e1 : huffman.Refusal) (room1 : Slice U8) (put1 : Usize),
    Inv at_ st room put → nib1.val = coded.val[at_].val / 16 →
    PutNibbleStep st nib1 room put (.Err e1, room1, put1) →
    Post (.Err e1, room1)
  lowErr : ∀ (at_ : Nat) (hlt : at_ < coded.length) (st nib1 mid nib2 : U8)
      (room room1 : Slice U8) (put put1 : Usize)
      (e2 : huffman.Refusal) (room2 : Slice U8) (put2 : Usize),
    Inv at_ st room put →
    nib1.val = coded.val[at_].val / 16 →
    nib2.val = coded.val[at_].val % 16 →
    PutNibbleStep st nib1 room put (.Ok mid, room1, put1) →
    PutNibbleStep mid nib2 room1 put1 (.Err e2, room2, put2) →
    Post (.Err e2, room2)
  bothOk : ∀ (at_ : Nat) (hlt : at_ < coded.length) (st nib1 mid nib2 next : U8)
      (room room1 room2 : Slice U8) (put put1 put2 : Usize),
    Inv at_ st room put →
    nib1.val = coded.val[at_].val / 16 →
    nib2.val = coded.val[at_].val % 16 →
    PutNibbleStep st nib1 room put (.Ok mid, room1, put1) →
    PutNibbleStep mid nib2 room1 put1 (.Ok next, room2, put2) →
    Inv (at_ + 1) next room2 put2

theorem decode_into_loop_effect (coded : Slice U8)
    (Inv : Nat → U8 → Slice U8 → Usize → Prop)
    (Post : core.result.Result Usize huffman.Refusal × Slice U8 → Prop)
    (hc : DecodeIntoContract coded Inv Post) :
    ∀ (k : Nat) (at_ put : Usize) (st : U8) (room : Slice U8),
      coded.length - at_.val ≤ k → at_.val ≤ coded.length →
      Inv at_.val st room put →
      ∃ r, huffman.decode_into_loop coded room st put at_ = ok r ∧ Post r := by
  intro k
  induction k with
  | zero =>
    intro at_ put st room hk hat hinv
    have hcl : coded.length = coded.val.length := rfl
    have hend : at_.val = coded.length := by omega
    rw [huffman.decode_into_loop]
    have hlt : ¬ at_ < Slice.len coded := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      simp at this
      omega
    simp only [hlt, ↓reduceIte, padding_effect, bind_ok]
    rw [hend] at hinv
    by_cases hp : isPadded st.val
    · simp only [hp, ↓reduceIte]
      exact ⟨_, rfl, hc.doneOk st room put hinv hp⟩
    · simp only [hp, ↓reduceIte]
      exact ⟨_, rfl, hc.doneErr st room put hinv hp⟩
  | succ k ih =>
    intro at_ put st room hk hat hinv
    have hcl : coded.length = coded.val.length := rfl
    rw [huffman.decode_into_loop]
    by_cases hlt' : at_.val < coded.length
    swap
    · have hend : at_.val = coded.length := by omega
      have hlt : ¬ at_ < Slice.len coded := by
        intro h
        have := (UScalar.lt_equiv _ _).mp h
        simp at this
        omega
      simp only [hlt, ↓reduceIte, padding_effect, bind_ok]
      rw [hend] at hinv
      by_cases hp : isPadded st.val
      · simp only [hp, ↓reduceIte]
        exact ⟨_, rfl, hc.doneOk st room put hinv hp⟩
      · simp only [hp, ↓reduceIte]
        exact ⟨_, rfl, hc.doneErr st room put hinv hp⟩
    have hlt : at_ < Slice.len coded := (UScalar.lt_equiv _ _).mpr (by simpa using hlt')
    simp only [hlt, ↓reduceIte]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec coded at_ (by simpa using hlt'))
    have hbl := u8_lt b
    obtain ⟨n1, hn1, hn1v, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b 4#i32 (by decide)
      (by decide))
    have h4 : (4#i32).toNat = 4 := rfl
    rw [h4, Nat.shiftRight_eq_div_pow] at hn1v
    have hn1v' : n1.val = coded.val[at_.val].val / 16 := by rw [hn1v, hbv]; rfl
    have hlo : (b &&& 15#u8).val = coded.val[at_.val].val % 16 := by
      rw [UScalar.val_and, hbv]
      exact Nat.and_two_pow_sub_one_eq_mod _ 4
    obtain ⟨⟨res1, room1, half⟩, hp1, hs1⟩ := put_nibble_effect st n1 (by rw [hn1v']; have := u8_lt coded.val[at_.val]; omega) room put
    simp only [hb, hn1, hp1, lift, bind_ok]
    rcases res1 with mid | e1
    · obtain ⟨⟨res2, room2, whole⟩, hp2, hs2⟩ :=
        put_nibble_effect mid (b &&& 15#u8) (by rw [hlo]; omega) room1 half
      change ∃ r, (Aeneas.Std.bind (huffman.put_nibble mid (b &&& 15#u8) room1 half) _) = ok r ∧ _
      rw [hp2, bind_ok]
      rcases res2 with next | e2
      · obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize)
          (by have h := coded.property; have h1 : (1#usize).val = 1 := rfl; omega))
        have hat1v' : at1.val = at_.val + 1 := by rw [hat1v]; rfl
        change ∃ r, (Aeneas.Std.bind (at_ + 1#usize) _) = ok r ∧ _
        rw [hat1, bind_ok]
        have hinv' := hc.bothOk at_.val hlt' st n1 mid (b &&& 15#u8) next room room1 room2 put half whole
          hinv hn1v' hlo hs1 hs2
        exact ih at1 whole next room2 (by omega) (by omega) (hat1v'.symm ▸ hinv')
      · exact ⟨_, rfl, hc.lowErr at_.val hlt' st n1 mid (b &&& 15#u8) room room1 put half e2 room2 whole
          hinv hn1v' hlo hs1 hs2⟩
    · exact ⟨_, rfl, hc.highErr at_.val hlt' st n1 room put e1 room1 half hinv hn1v' hs1⟩

theorem decode_into_effect (coded room : Slice U8)
    (Inv : Nat → U8 → Slice U8 → Usize → Prop)
    (Post : core.result.Result Usize huffman.Refusal × Slice U8 → Prop)
    (hc : DecodeIntoContract coded Inv Post)
    (h0 : Inv 0 0#u8 room 0#usize) :
    ∃ r, huffman.decode_into coded room = ok r ∧ Post r := by
  unfold huffman.decode_into
  exact decode_into_loop_effect coded Inv Post hc coded.length 0#usize 0#usize 0#u8 room
    le_rfl (by simp) h0

/-- Step contract for `decoded_len_loop`. -/
structure DecodedLenContract (coded : Slice U8)
    (Inv : Nat → U8 → Usize → Prop)
    (Post : core.result.Result Usize huffman.Error → Prop) : Prop where
  doneOk : ∀ (st : U8) (count : Usize),
    Inv coded.length st count → isPadded st.val → Post (.Ok count)
  doneErr : ∀ (st : U8) (count : Usize),
    Inv coded.length st count → ¬ isPadded st.val → Post (.Err (padErrVal st.val))
  highFail : ∀ (at_ : Nat) (hlt : at_ < coded.length) (st : U8) (count : Usize),
    Inv at_ st count → rowNat st.val (coded.val[at_].val / 16) = 65535 →
    Post (.Err .Code)
  lowFail : ∀ (at_ : Nat) (hlt : at_ < coded.length) (st : U8) (count : Usize),
    Inv at_ st count →
    rowNat st.val (coded.val[at_].val / 16) ≠ 65535 →
    rowNat (rowNat st.val (coded.val[at_].val / 16) % 256) (coded.val[at_].val % 16) = 65535 →
    Post (.Err .Code)
  stepBound : ∀ (at_ : Nat) (_hlt : at_ < coded.length) (st : U8) (count : Usize),
    Inv at_ st count →
    count.val + 2 ≤ Usize.max
  bothOk : ∀ (at_ : Nat) (hlt : at_ < coded.length) (st next : U8) (count count1 : Usize),
    Inv at_ st count →
    rowNat st.val (coded.val[at_].val / 16) ≠ 65535 →
    rowNat (rowNat st.val (coded.val[at_].val / 16) % 256) (coded.val[at_].val % 16) ≠ 65535 →
    next.val = rowNat (rowNat st.val (coded.val[at_].val / 16) % 256) (coded.val[at_].val % 16) % 256 →
    count1.val = count.val +
      (if rowNat st.val (coded.val[at_].val / 16) % 256 < 15 then 1 else 0) +
      (if rowNat (rowNat st.val (coded.val[at_].val / 16) % 256) (coded.val[at_].val % 16) % 256 < 15 then 1 else 0) →
    Inv (at_ + 1) next count1

theorem decoded_len_loop_effect (coded : Slice U8)
    (Inv : Nat → U8 → Usize → Prop)
    (Post : core.result.Result Usize huffman.Error → Prop)
    (hc : DecodedLenContract coded Inv Post) :
    ∀ (k : Nat) (at_ count : Usize) (st : U8),
      coded.length - at_.val ≤ k → at_.val ≤ coded.length →
      Inv at_.val st count →
      ∃ r, huffman.decoded_len_loop coded st count at_ = ok r ∧ Post r := by
  intro k
  induction k with
  | zero =>
    intro at_ count st hk hat hinv
    have hcl : coded.length = coded.val.length := rfl
    have hend : at_.val = coded.length := by omega
    rw [huffman.decoded_len_loop]
    have hlt : ¬ at_ < Slice.len coded := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      simp at this
      omega
    simp only [hlt, ↓reduceIte, padding_effect, bind_ok]
    rw [hend] at hinv
    by_cases hp : isPadded st.val
    · simp only [hp, ↓reduceIte]
      exact ⟨_, rfl, hc.doneOk st count hinv hp⟩
    · simp only [hp, ↓reduceIte]
      exact ⟨_, rfl, hc.doneErr st count hinv hp⟩
  | succ k ih =>
    intro at_ count st hk hat hinv
    have hcl : coded.length = coded.val.length := rfl
    rw [huffman.decoded_len_loop]
    by_cases hlt' : at_.val < coded.length
    swap
    · have hend : at_.val = coded.length := by omega
      have hlt : ¬ at_ < Slice.len coded := by
        intro h
        have := (UScalar.lt_equiv _ _).mp h
        simp at this
        omega
      simp only [hlt, ↓reduceIte, padding_effect, bind_ok]
      rw [hend] at hinv
      by_cases hp : isPadded st.val
      · simp only [hp, ↓reduceIte]
        exact ⟨_, rfl, hc.doneOk st count hinv hp⟩
      · simp only [hp, ↓reduceIte]
        exact ⟨_, rfl, hc.doneErr st count hinv hp⟩
    have hlt : at_ < Slice.len coded := (UScalar.lt_equiv _ _).mpr (by simpa using hlt')
    simp only [hlt, ↓reduceIte]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec coded at_ (by simpa using hlt'))
    have hbl := u8_lt b
    obtain ⟨n1, hn1, hn1v, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b 4#i32 (by decide)
      (by decide))
    have h4 : (4#i32).toNat = 4 := rfl
    rw [h4, Nat.shiftRight_eq_div_pow] at hn1v
    have hn1v' : n1.val = coded.val[at_.val].val / 16 := by rw [hn1v, hbv]; rfl
    obtain ⟨high, hhigh, hhv⟩ := row_effect st n1 (by rw [hn1v']; have := u8_lt coded.val[at_.val]; omega)
    rw [hn1v'] at hhv
    simp only [hb, hn1, hhigh, bind_ok]
    by_cases hr : rowNat st.val (coded.val[at_.val].val / 16) = 65535
    · have hfail : high = huffman.FAIL := by
        rw [fail_eq]
        exact UScalar.val_eq_imp _ _ (by rw [hhv, hr]; rfl)
      simp only [hfail, ↓reduceIte]
      exact ⟨_, rfl, hc.highFail at_.val hlt' st count hinv hr⟩
    have hne : high ≠ huffman.FAIL := by
      rw [fail_eq]
      intro h
      apply hr
      rw [← hhv, h]
      rfl
    simp only [hne, ↓reduceIte, lift, bind_ok]
    have hlo : (b &&& 15#u8).val = coded.val[at_.val].val % 16 := by
      rw [UScalar.val_and, hbv]
      exact Nat.and_two_pow_sub_one_eq_mod _ 4
    have hmid : (UScalar.cast .U8 high).val = rowNat st.val (coded.val[at_.val].val / 16) % 256 := by
      rw [cast_u8_of_u16, hhv]
    obtain ⟨low, hlow, hlv⟩ := row_effect (UScalar.cast .U8 high) (b &&& 15#u8) (by rw [hlo]; omega)
    rw [hmid, hlo] at hlv
    simp only [hlow, bind_ok]
    by_cases hr2 : rowNat (rowNat st.val (coded.val[at_.val].val / 16) % 256) (coded.val[at_.val].val % 16) = 65535
    · have hfail2 : low = huffman.FAIL := by
        rw [fail_eq]
        exact UScalar.val_eq_imp _ _ (by rw [hlv, hr2]; rfl)
      simp only [hfail2, ↓reduceIte]
      exact ⟨_, rfl, hc.lowFail at_.val hlt' st count hinv hr hr2⟩
    have hne2 : low ≠ huffman.FAIL := by
      rw [fail_eq]
      intro h
      apply hr2
      rw [← hlv, h]
      rfl
    simp only [hne2, ↓reduceIte]
    obtain ⟨e, he, hev⟩ := emits_effect high
    obtain ⟨e2, he2, he2v⟩ := emits_effect low
    have hle1 : e.val ≤ 1 := by rw [hev]; split <;> omega
    have hle2 : e2.val ≤ 1 := by rw [he2v]; split <;> omega
    have hbound := hc.stepBound at_.val hlt' st count hinv
    obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Usize.add_spec (x := e) (y := e2) (by omega))
    obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := count) (y := i6) (by omega))
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize)
      (by have h := coded.property; have h1 : (1#usize).val = 1 := rfl; omega))
    have hat1v' : at1.val = at_.val + 1 := by rw [hat1v]; rfl
    simp only [he, he2, hi6, hc1, hat1, bind_ok]
    have hinv' := hc.bothOk at_.val hlt' st (UScalar.cast .U8 low) count c1 hinv hr hr2
      (by rw [cast_u8_of_u16, hlv]; rfl)
      (by rw [hc1v, hi6v, hev, he2v, hhv, hlv]; omega)
    exact ih at1 c1 (UScalar.cast .U8 low) (by omega) (by omega) (hat1v'.symm ▸ hinv')

theorem decoded_len_effect (coded : Slice U8)
    (Inv : Nat → U8 → Usize → Prop)
    (Post : core.result.Result Usize huffman.Error → Prop)
    (hc : DecodedLenContract coded Inv Post)
    (h0 : Inv 0 0#u8 0#usize) :
    ∃ r, huffman.decoded_len coded = ok r ∧ Post r := by
  unfold huffman.decoded_len
  exact decoded_len_loop_effect coded Inv Post hc coded.length 0#usize 0#usize 0#u8
    le_rfl (by simp) h0

end HuffmanProofs.Effect

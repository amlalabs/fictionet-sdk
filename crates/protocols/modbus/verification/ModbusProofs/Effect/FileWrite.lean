import ModbusProofs.Effect.FileRead

/-! # Effect lemmas for Write File Record (function 21)

Per-function effects for `file_address_ok`, `read_file_write_loop`, and
`read_file_write`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusEffect

private theorem regsOf_even : ∀ l : Bytes, l.length % 2 = 0 →
    ∃ vs, Modbus.regsOf l = some vs ∧ vs.length = l.length / 2
  | [], _ => ⟨[], rfl, rfl⟩
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    have hr : rest.length % 2 = 0 := by simp only [List.length_cons] at h; omega
    obtain ⟨vs, hvs, hl⟩ := regsOf_even rest hr
    refine ⟨Modbus.be16 a b :: vs, by simp only [Modbus.regsOf, hvs, Option.map_some], ?_⟩
    simp only [List.length_cons, hl]
    omega

/-- The spec's sub-request of a head and its registers. -/
def fileWriteSubOf (sub : modbus.FileReadSub) (vs : List Nat) : Modbus.FileWriteSub :=
  ⟨sub.reference, (word16 sub.file).val, (word16 sub.record).val, vs⟩

theorem file_address_ok_effect (sub : modbus.FileReadSub) (vs : List Nat)
    (hl : vs.length = (word16 sub.quantity).val) :
    modbus.file_address_ok sub =
      ok (Modbus.Request.writeFileRecord [fileWriteSubOf sub vs]).staticAddressOk := by
  unfold modbus.file_address_ok
  simp only [u16_get_eq, bind_ok, lift]
  obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast .U32 (word16 sub.record)) (y := UScalar.cast .U32 (word16 sub.quantity))
    (by rw [cast_u16_u32, cast_u16_u32]
        have := (word16 sub.record).hmax; have := (word16 sub.quantity).hmax; scalar_tac))
  rw [hs, bind_ok]
  have hsval : s.val = (word16 sub.record).val + (word16 sub.quantity).val := by
    simpa only [cast_u16_u32] using hsv
  have hfile : word16 sub.file = 0#u16 ↔ (word16 sub.file).val = 0 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  have href : (sub.reference = 6#u8) ↔ sub.reference = Wire.byte 6 := Iff.rfl
  have hf : (word16 sub.file).val < 65536 := by have := (word16 sub.file).hmax; scalar_tac
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Modbus.Request.staticAddressOk, List.all_cons, List.all_nil, fileWriteSubOf,
    Bool.and_eq_true, decide_eq_true_eq, and_true,
    bne_iff_ne, ne_eq, hfile, href, UScalar.le_equiv, hsval, hl,
    show (9999#u16).val = 9999 from rfl, show (10000#u32).val = 10000 from rfl]
  constructor
  · rintro ⟨⟨⟨hr, hf0⟩, ha⟩, hn⟩
    exact ⟨⟨⟨⟨hr, by omega⟩, by omega⟩, ha⟩, hn⟩
  · rintro ⟨⟨⟨⟨hr, hfmin⟩, _⟩, ha⟩, hn⟩
    exact ⟨⟨⟨hr, by omega⟩, ha⟩, hn⟩

theorem read_file_write_loop_false (sl : Slice U8) (at_ : Usize) (a : Bool) :
    modbus.read_file_write_loop sl at_ false a = ok (false, a) := by
  rw [modbus.read_file_write_loop]
  rfl

private theorem parseWriteSubs_short (fuel : Nat) : ∀ bs : Bytes, bs ≠ [] → bs.length < 7 →
    Modbus.parseWriteSubs (fuel + 1) bs = none := by
  intro bs hne hlt
  unfold Modbus.parseWriteSubs
  split
  · exact absurd rfl hne
  · rename_i h; simp at h
  · exfalso; simp only [List.length_cons] at hlt; omega
  · rfl

private structure SevenHead (bs : Bytes) where
  r : U8
  f1 : U8
  f0 : U8
  n1 : U8
  n0 : U8
  l1 : U8
  l0 : U8
  rest : Bytes
  eq : bs = r :: f1 :: f0 :: n1 :: n0 :: l1 :: l0 :: rest

private def splitSevenHead (bs : Bytes) (h : ¬ bs.length < 7) : SevenHead bs :=
  match hbs : bs with
  | r :: f1 :: f0 :: n1 :: n0 :: l1 :: l0 :: rest =>
      { r, f1, f0, n1, n0, l1, l0, rest, eq := rfl }
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] =>
      False.elim (h (by simp))

private theorem fileSubParsed_cons_w (r f1 f0 a1 a0 n1 n0 : U8) (rest : Bytes) :
    fileSubParsed (r :: f1 :: f0 :: a1 :: a0 :: n1 :: n0 :: rest) =
      fileSubParsed [r, f1, f0, a1, a0, n1, n0] := by
  simp [fileSubParsed]

private theorem fileSubParsed_seven_w (r f1 f0 a1 a0 n1 n0 : U8) :
    let sub := fileSubParsed [r, f1, f0, a1, a0, n1, n0]
    sub.reference = r ∧
      (word16 sub.file).val = Modbus.be16 f1 f0 ∧
      (word16 sub.record).val = Modbus.be16 a1 a0 ∧
      (word16 sub.quantity).val = Modbus.be16 n1 n0 := by
  have hf := fileSubParsed_fields [r, f1, f0, a1, a0, n1, n0]
  refine ⟨by simpa using hf.reference, ?_, ?_, ?_⟩
  · rw [hf.file_eq]; simp [arr2, Pz.be16_val, beNat, Modbus.be16]
  · rw [hf.record_eq]; simp [arr2, Pz.be16_val, beNat, Modbus.be16]
  · rw [hf.quantity_eq]; simp [arr2, Pz.be16_val, beNat, Modbus.be16]

theorem read_file_write_loop_effect (sl : Slice U8) (hsl : sl.val.length ≤ 252) :
    ∀ (fuel : Nat) (bs : Bytes) (at_ : Usize) (a : Bool),
      bs.length ≤ fuel → sl.val.drop at_.val = bs →
      ∃ w b, modbus.read_file_write_loop sl at_ true a = ok (w, b) ∧
        match Modbus.parseWriteSubs fuel bs with
        | some subs => w = true ∧
            b = (a && (Modbus.Request.writeFileRecord subs).staticAddressOk)
        | none => w = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro bs at_ a hlen hat
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hge : ¬ at_ < Slice.len sl := by
      have hl := congrArg List.length hat
      simp only [List.length_drop, List.length_nil] at hl
      exact (show ¬ at_.val < sl.val.length by omega)
    refine ⟨true, a, ?_, ?_⟩
    · rw [modbus.read_file_write_loop]
      simp only [hge, ↓reduceIte]
    · simp [Modbus.parseWriteSubs, Modbus.Request.staticAddressOk]
  | succ fuel ih =>
    intro bs at_ a hlen hat
    cases bs with
    | nil =>
      have hge : ¬ at_ < Slice.len sl := by
        have hl := congrArg List.length hat
        simp only [List.length_drop, List.length_nil] at hl
        exact (show ¬ at_.val < sl.val.length by omega)
      refine ⟨true, a, ?_, ?_⟩
      · rw [modbus.read_file_write_loop]
        simp only [hge, ↓reduceIte]
      · simp [Modbus.parseWriteSubs, Modbus.Request.staticAddressOk]
    | cons x xs =>
      have hlt : at_ < Slice.len sl := by
        have hl := congrArg List.length hat
        simp only [List.length_drop, List.length_cons] at hl
        exact (show at_.val < sl.val.length by omega)
      obtain ⟨rs, hrs, hrsv⟩ := rest_spec sl at_
      rw [hat] at hrsv
      have hr := file_read_sub_read_effect rs
      by_cases h7 : (x :: xs).length < 7
      · have hshort : rs.val.length < 7 := by rw [hrsv]; exact h7
        simp only [hshort, ↓reduceIte] at hr
        refine ⟨false, a, ?_, ?_⟩
        · rw [modbus.read_file_write_loop]
          simp only [hlt, ↓reduceIte, hrs, bind_ok, hr, read_file_write_loop_false]
        · rw [parseWriteSubs_short fuel (x :: xs) (List.cons_ne_nil _ _) h7]
      have hd := splitSevenHead (x :: xs) h7
      have hbs := hd.eq
      rw [hbs] at hrsv hlen hat ⊢
      have hlong : ¬ rs.val.length < 7 := by rw [hrsv]; simp
      simp only [hlong, ↓reduceIte] at hr
      let sub := fileSubParsed [hd.r, hd.f1, hd.f0, hd.n1, hd.n0, hd.l1, hd.l0]
      have hsub : fileSubParsed rs.val = sub := by
        rw [hrsv, fileSubParsed_cons_w]
      have h7f := fileSubParsed_seven_w hd.r hd.f1 hd.f0 hd.n1 hd.n0 hd.l1 hd.l0
      have hq : (word16 sub.quantity).val = Modbus.be16 hd.l1 hd.l0 := h7f.2.2.2
      have hqmax : Modbus.be16 hd.l1 hd.l0 ≤ 65535 := by
        have := (word16 sub.quantity).hmax; rw [← hq]; scalar_tac
      have hatlen : at_.val + 7 + hd.rest.length = sl.val.length := by
        have hl := congrArg List.length hat
        simp only [List.length_drop, List.length_cons] at hl
        omega
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := at_)
        (y := modbus.FILE_READ_SUB_LEN) (by rw [file_read_sub_len_eq]; scalar_tac))
      have hi1v' : i1.val = at_.val + 7 := by rw [hi1v, file_read_sub_len_eq]; rfl
      have hcast : (UScalar.cast .Usize (word16 sub.quantity)).val = Modbus.be16 hd.l1 hd.l0 := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq, hq]
        have := (word16 sub.quantity).hmax; scalar_tac
      obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize)
        (y := UScalar.cast .Usize (word16 sub.quantity)) (by rw [hcast]; scalar_tac))
      obtain ⟨e, he, hev⟩ := Library.ok_of_spec (Usize.add_spec (x := i1) (y := i4)
        (by simp only [hi1v', hi4v, hcast]; scalar_tac))
      have hevv : e.val = at_.val + 7 + 2 * Modbus.be16 hd.l1 hd.l0 := by
        simp only [hev, hi1v', hi4v, hcast]; simp
      have hloop : modbus.read_file_write_loop sl at_ true a =
          (if e > Slice.len sl then modbus.read_file_write_loop sl at_ false a
           else do
             let b ← modbus.file_address_ok sub
             modbus.read_file_write_loop sl e true (a && b)) := by
        rw [modbus.read_file_write_loop]
        simp only [hlt, ↓reduceIte, hrs, bind_ok, hr, hsub, hi1, u16_get_eq, lift]
        show (do
            let i4 ← 2#usize * UScalar.cast UScalarTy.Usize (word16 sub.quantity)
            let e' ← i1 + i4
            if e' > Slice.len sl then modbus.read_file_write_loop sl at_ false a
            else do
              let b ← modbus.file_address_ok sub
              modbus.read_file_write_loop sl e' true (a && b)) = _
        simp only [hi4, he, bind_tc_ok]
        rfl
      rw [hloop]
      by_cases hend : hd.rest.length < 2 * Modbus.be16 hd.l1 hd.l0
      · have hgt : e > Slice.len sl := (show sl.val.length < e.val by omega)
        refine ⟨false, a, by simp only [hgt, ↓reduceIte, read_file_write_loop_false], ?_⟩
        simp only [Modbus.parseWriteSubs, hend, ↓reduceIte]
      have hle : ¬ e > Slice.len sl := (show ¬ sl.val.length < e.val by omega)
      obtain ⟨vs, hvs, hvsl⟩ := regsOf_even (hd.rest.take (2 * Modbus.be16 hd.l1 hd.l0))
        (by simp only [List.length_take]; omega)
      have hvsl' : vs.length = (word16 sub.quantity).val := by
        rw [hvsl, hq]; simp only [List.length_take]; omega
      have haddr := file_address_ok_effect sub vs hvsl'
      have hdrop : sl.val.drop e.val = hd.rest.drop (2 * Modbus.be16 hd.l1 hd.l0) := by
        rw [hevv, show at_.val + 7 + 2 * Modbus.be16 hd.l1 hd.l0 =
          (at_.val + 7) + 2 * Modbus.be16 hd.l1 hd.l0 by omega, ← List.drop_drop, ← List.drop_drop, hat]
        simp
      obtain ⟨w, b, hw, hspec⟩ := ih (hd.rest.drop (2 * Modbus.be16 hd.l1 hd.l0)) e
        (a && (Modbus.Request.writeFileRecord [fileWriteSubOf sub vs]).staticAddressOk)
        (by simp only [List.length_drop, List.length_cons] at hlen ⊢; omega) hdrop
      refine ⟨w, b, by simp only [hle, ↓reduceIte, haddr, bind_ok, hw], ?_⟩
      have hsubOf : fileWriteSubOf sub vs =
          ⟨hd.r, Modbus.be16 hd.f1 hd.f0, Modbus.be16 hd.n1 hd.n0, vs⟩ := by
        simp only [fileWriteSubOf, sub, h7f.1, h7f.2.1, h7f.2.2.1]
      simp only [Modbus.parseWriteSubs, hend, ↓reduceIte, hvs]
      revert hspec
      cases Modbus.parseWriteSubs fuel (hd.rest.drop (2 * Modbus.be16 hd.l1 hd.l0)) with
      | none => intro h; exact h
      | some subs =>
        intro h
        refine ⟨h.1, ?_⟩
        rw [h.2, ← hsubOf]
        simp only [Modbus.Request.staticAddressOk, List.all_cons,
          List.all_nil, Bool.and_true, Bool.and_assoc]

/-- Outcome of `modbus.read_file_write sl`, with spans described by bounds. -/
inductive FileWriteOutcome (sl : Slice U8) :
    core.result.Result parse.Span modbus.FileWriteError → Prop
  | pduTooLong :
      252 < sl.val.length →
      FileWriteOutcome sl (.Err .PduTooLong)
  | empty :
      sl.val = [] →
      FileWriteOutcome sl (.Err .LengthMismatch)
  | byteCountTooSmall (bc : U8) (body : Bytes) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      bc.val < 9 →
      FileWriteOutcome sl (.Err .ByteCountOutOfRange)
  | byteCountTooLarge (bc : U8) (body : Bytes) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 9 →
      251 < bc.val →
      FileWriteOutcome sl (.Err .ByteCountOutOfRange)
  | lengthMismatch (bc : U8) (body : Bytes) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 9 →
      ¬ 251 < bc.val →
      sl.val.length ≠ 1 + bc.val →
      FileWriteOutcome sl (.Err .LengthMismatch)
  | malformedSubs (bc : U8) (body : Bytes) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 9 →
      ¬ 251 < bc.val →
      sl.val.length = 1 + bc.val →
      Modbus.parseWriteSubs body.length body = none →
      FileWriteOutcome sl (.Err .LengthMismatch)
  | addressOutOfRange (bc : U8) (body : Bytes) (subs : List Modbus.FileWriteSub) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 9 →
      ¬ 251 < bc.val →
      sl.val.length = 1 + bc.val →
      Modbus.parseWriteSubs body.length body = some subs →
      (Modbus.Request.writeFileRecord subs).staticAddressOk ≠ true →
      FileWriteOutcome sl (.Err .AddressOutOfRange)
  | valid (bc : U8) (body : Bytes) (subs : List Modbus.FileWriteSub) (span : parse.Span) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 9 →
      ¬ 251 < bc.val →
      sl.val.length = 1 + bc.val →
      Modbus.parseWriteSubs body.length body = some subs →
      (Modbus.Request.writeFileRecord subs).staticAddressOk = true →
      SpanIs span 1 (1 + bc.val) →
      FileWriteOutcome sl (.Ok span)

theorem read_file_write_effect (sl : Slice U8) :
    ∃ out, modbus.read_file_write sl = ok out ∧ FileWriteOutcome sl out := by
  unfold modbus.read_file_write
  rw [max_pdu_sub_one, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hn : Slice.len sl > 252#usize := hl
    exact ⟨.Err .PduTooLong, by simp [hn], .pduTooLong hl⟩
  have hn : ¬ Slice.len sl > 252#usize := hl
  simp only [hn, ↓reduceIte, byte_at_spec, bind_ok]
  have hsl : sl.val.length ≤ 252 := by omega
  cases hs : sl.val with
  | nil =>
    exact ⟨.Err .LengthMismatch, by simp, .empty hs⟩
  | cons bc body =>
    simp only [show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]
    by_cases hmin : bc.val < 9
    · have hc : bc < 9#u8 := hmin
      exact ⟨.Err .ByteCountOutOfRange, by simp [hc], .byteCountTooSmall bc body hs hl hmin⟩
    have hcmin : ¬ bc < 9#u8 := hmin
    simp only [hcmin, ↓reduceIte]
    by_cases hmax : 251 < bc.val
    · have hc : bc > 251#u8 := hmax
      exact ⟨.Err .ByteCountOutOfRange, by simp [hc], .byteCountTooLarge bc body hs hl hmin hmax⟩
    have hcmax : ¬ bc > 251#u8 := hmax
    simp only [hcmax, ↓reduceIte, lift, bind_ok]
    obtain ⟨total, ht, hv⟩ := Library.ok_of_spec (Usize.add_spec
      (x := 1#usize) (y := UScalar.cast .Usize bc)
      (by rw [cast_u8_usize]; have := bc.hmax; scalar_tac))
    have htotal : total.val = 1 + bc.val := by
      simpa only [cast_u8_usize, show (1#usize).val = 1 from rfl] using hv
    rw [ht, bind_ok]
    by_cases hlen : sl.val.length = 1 + bc.val
    · have ht' : Slice.len sl = total := UScalar.eq_of_val_eq (by rw [htotal]; exact hlen)
      simp only [ht', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w, b, hloop, hspec⟩ := read_file_write_loop_effect sl hsl body.length body 1#usize true
        (Nat.le_refl _) (by simp [hs])
      rw [hloop, bind_ok]
      revert hspec
      cases hp : Modbus.parseWriteSubs body.length body with
      | none =>
        intro hw
        subst hw
        exact ⟨.Err .LengthMismatch, by simp, .malformedSubs bc body hs hl hmin hmax hlen hp⟩
      | some subs =>
        rintro ⟨rfl, rfl⟩
        simp only [Bool.true_and]
        by_cases haddr : (Modbus.Request.writeFileRecord subs).staticAddressOk = true
        · simp only [haddr]
          exact ⟨_, rfl,
            .valid bc body subs _ hs hl hmin hmax hlen hp haddr ⟨rfl, htotal⟩⟩
        · exact ⟨.Err .AddressOutOfRange, by simp [haddr],
            .addressOutOfRange bc body subs hs hl hmin hmax hlen hp haddr⟩
    · have ht' : Slice.len sl ≠ total := by
        intro he
        have he' := congrArg UScalar.val he
        exact hlen (he'.trans htotal)
      exact ⟨.Err .LengthMismatch, by simp [ht'], .lengthMismatch bc body hs hl hmin hmax hlen⟩

end ModbusEffect

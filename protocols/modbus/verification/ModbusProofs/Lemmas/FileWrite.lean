import ModbusProofs.Lemmas.FileRequest

/-! # Write File Record (21)

`read_file_write` reads the byte count, then each sub-request's seven-octet
head (laid out as a read sub-request: reference type, file number, record
number, record length) and steps over its registers. These are its facts
against `Modbus.decodeRequest` on every input slice: the loop walks the
sub-requests `Modbus.parseWriteSubs` parses, and keeps the static address
check over them. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFileWrite

/-- The number a big-endian 16-bit field holds: what `U16::get` gives. -/
local notation "num " x => core.num.U16.from_be_bytes x

/-- An even number of octets is that many halves of registers. -/
theorem regsOf_even : ∀ l : Bytes, l.length % 2 = 0 →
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
def subOf (sub : modbus.FileReadSub) (vs : List Nat) : Modbus.FileWriteSub :=
  ⟨sub.reference, (num sub.file).val, (num sub.record).val, vs⟩

/-- The static address check of one sub-request is the spec's, for
registers as many as its record length. -/
theorem file_address_ok_spec (sub : modbus.FileReadSub) (vs : List Nat)
    (hl : vs.length = (num sub.quantity).val) :
    modbus.file_address_ok sub =
      ok (Modbus.Request.writeFileRecord [subOf sub vs]).staticAddressOk := by
  unfold modbus.file_address_ok
  simp only [ModbusHeader.get_eq, bind_ok, lift]
  obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast .U32 (num sub.record)) (y := UScalar.cast .U32 (num sub.quantity))
    (by rw [ModbusMultipleWrite.cast_u32, ModbusMultipleWrite.cast_u32]
        have := (num sub.record).hmax; have := (num sub.quantity).hmax; scalar_tac))
  rw [hs, bind_ok]
  have hsval : s.val = (num sub.record).val + (num sub.quantity).val := by
    simpa only [ModbusMultipleWrite.cast_u32] using hsv
  have hfile : ((num sub.file) = 0#u16) ↔ (num sub.file).val = 0 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  have href : (sub.reference = 6#u8) ↔ sub.reference = Wire.byte 6 := Iff.rfl
  have hf : (num sub.file).val < 65536 := by have := (num sub.file).hmax; scalar_tac
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Modbus.Request.staticAddressOk, List.all_cons, List.all_nil, subOf,
    Bool.and_eq_true, decide_eq_true_eq, and_true,
    bne_iff_ne, ne_eq, hfile, href, UScalar.le_equiv, hsval, hl,
    show (9999#u16).val = 9999 from rfl, show (10000#u32).val = 10000 from rfl]
  constructor
  · rintro ⟨⟨⟨hr, hf0⟩, ha⟩, hn⟩
    exact ⟨⟨⟨⟨hr, by omega⟩, by omega⟩, ha⟩, hn⟩
  · rintro ⟨⟨⟨⟨hr, hfmin⟩, _⟩, ha⟩, hn⟩
    exact ⟨⟨⟨hr, by omega⟩, ha⟩, hn⟩

/-- Once a sub-request is short, the loop stops. -/
theorem loop_false (sl : Slice U8) (at_ : Usize) (a : Bool) :
    modbus.read_file_write_loop sl at_ false a = ok (false, a) := by
  rw [modbus.read_file_write_loop]
  rfl

/-- A nonempty tail shorter than a sub-request's head parses as nothing. -/
theorem parse_short (fuel : Nat) : ∀ bs : Bytes, bs ≠ [] → bs.length < 7 →
    Modbus.parseWriteSubs (fuel + 1) bs = none := by
  intro bs hne hlt
  unfold Modbus.parseWriteSubs
  split
  · exact absurd rfl hne
  · rename_i h; simp at h
  · exfalso; simp only [List.length_cons] at hlt; omega
  · rfl

/-- The loop from the octet `at`, when the octets there are `bs`: it reads
the sub-requests `Modbus.parseWriteSubs` parses from `bs`, and ends whole
with the static address check over them, or not whole when the spec parses
nothing. -/
theorem loop_spec (sl : Slice U8) (hsl : sl.val.length ≤ 252) :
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
    have hge : ¬at_ < Slice.len sl := by
      have hl := congrArg List.length hat
      simp only [List.length_drop, List.length_nil] at hl
      exact (show ¬at_.val < sl.val.length by omega)
    refine ⟨true, a, ?_, ?_⟩
    · rw [modbus.read_file_write_loop]
      simp only [hge, ↓reduceIte]
    · simp [Modbus.parseWriteSubs, Modbus.Request.staticAddressOk]
  | succ fuel ih =>
    intro bs at_ a hlen hat
    cases bs with
    | nil =>
      have hge : ¬at_ < Slice.len sl := by
        have hl := congrArg List.length hat
        simp only [List.length_drop, List.length_nil] at hl
        exact (show ¬at_.val < sl.val.length by omega)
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
      have hr := ModbusFileLayout.file_read_sub_read rs
      by_cases h7 : (x :: xs).length < 7
      · have hshort : rs.val.length < 7 := by rw [hrsv]; exact h7
        simp only [hshort, ↓reduceIte] at hr
        refine ⟨false, a, ?_, ?_⟩
        · rw [modbus.read_file_write_loop]
          simp only [hlt, ↓reduceIte, hrs, bind_ok, hr, loop_false]
        · rw [parse_short fuel (x :: xs) (List.cons_ne_nil _ _) h7]
      obtain ⟨r, f1, f0, n1, n0, l1, l0, rest, hbs⟩ : ∃ r f1 f0 n1 n0 l1 l0 rest,
          x :: xs = r :: f1 :: f0 :: n1 :: n0 :: l1 :: l0 :: rest := by
        rcases xs with _ | ⟨f1, _ | ⟨f0, _ | ⟨n1, _ | ⟨n0, _ | ⟨l1, _ | ⟨l0, rest⟩⟩⟩⟩⟩⟩ <;>
          first
            | exact ⟨x, f1, f0, n1, n0, l1, l0, rest, rfl⟩
            | (exfalso; simp at h7)
      rw [hbs] at hrsv hlen hat ⊢
      have hlong : ¬rs.val.length < 7 := by rw [hrsv]; simp
      simp only [hlong, ↓reduceIte] at hr
      let sub := ModbusFileLayout.parsed [r, f1, f0, n1, n0, l1, l0]
      have hsub : ModbusFileLayout.parsed rs.val = sub := by
        rw [hrsv, ModbusFileRead.parsed_cons]
      obtain ⟨hfr, hff, hfn, hfq⟩ := ModbusFileRead.parsed_fields r f1 f0 n1 n0 l1 l0
      have hq : (num sub.quantity).val = Modbus.be16 l1 l0 := hfq
      have hqmax : Modbus.be16 l1 l0 ≤ 65535 := by
        have := (num sub.quantity).hmax; rw [← hq]; scalar_tac
      have hatlen : at_.val + 7 + rest.length = sl.val.length := by
        have hl := congrArg List.length hat
        simp only [List.length_drop, List.length_cons] at hl
        omega
      have hn7 : modbus.FILE_READ_SUB_LEN = 7#usize := by simp [modbus.FILE_READ_SUB_LEN]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := at_)
        (y := modbus.FILE_READ_SUB_LEN) (by rw [hn7]; scalar_tac))
      have hi1v' : i1.val = at_.val + 7 := by rw [hi1v, hn7]; rfl
      have hcast : (UScalar.cast .Usize (num sub.quantity)).val = Modbus.be16 l1 l0 := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq, hq]
        · have := (num sub.quantity).hmax; scalar_tac
      obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize)
        (y := UScalar.cast .Usize (num sub.quantity)) (by rw [hcast]; scalar_tac))
      obtain ⟨e, he, hev⟩ := Library.ok_of_spec (Usize.add_spec (x := i1) (y := i4)
        (by simp only [hi1v', hi4v, hcast]; scalar_tac))
      have hevv : e.val = at_.val + 7 + 2 * Modbus.be16 l1 l0 := by
        simp only [hev, hi1v', hi4v, hcast]; simp
      have hloop : modbus.read_file_write_loop sl at_ true a =
          (if e > Slice.len sl then modbus.read_file_write_loop sl at_ false a
           else do
             let b ← modbus.file_address_ok sub
             modbus.read_file_write_loop sl e true (a && b)) := by
        rw [modbus.read_file_write_loop]
        simp only [hlt, ↓reduceIte, hrs, bind_ok, hr, hsub, hi1,
          ModbusHeader.get_eq, lift, ModbusHeader.word]
        show (do
            let i4 ← 2#usize * UScalar.cast UScalarTy.Usize (num sub.quantity)
            let e' ← i1 + i4
            if e' > Slice.len sl then modbus.read_file_write_loop sl at_ false a
            else do
              let b ← modbus.file_address_ok sub
              modbus.read_file_write_loop sl e' true (a && b)) = _
        simp only [hi4, he, bind_tc_ok]
        rfl
      rw [hloop]
      by_cases hend : rest.length < 2 * Modbus.be16 l1 l0
      · have hgt : e > Slice.len sl := (show sl.val.length < e.val by omega)
        refine ⟨false, a, by simp only [hgt, ↓reduceIte, loop_false], ?_⟩
        simp only [Modbus.parseWriteSubs, hend, ↓reduceIte]
      have hle : ¬e > Slice.len sl := (show ¬sl.val.length < e.val by omega)
      obtain ⟨vs, hvs, hvsl⟩ := regsOf_even (rest.take (2 * Modbus.be16 l1 l0))
        (by simp only [List.length_take]; omega)
      have hvsl' : vs.length = (num sub.quantity).val := by
        rw [hvsl, hq]; simp only [List.length_take]; omega
      have haddr := file_address_ok_spec sub vs hvsl'
      have hdrop : sl.val.drop e.val = rest.drop (2 * Modbus.be16 l1 l0) := by
        rw [hevv, show at_.val + 7 + 2 * Modbus.be16 l1 l0 =
          (at_.val + 7) + 2 * Modbus.be16 l1 l0 by omega, ← List.drop_drop, ← List.drop_drop, hat]
        simp
      obtain ⟨w, b, hw, hspec⟩ := ih (rest.drop (2 * Modbus.be16 l1 l0)) e
        (a && (Modbus.Request.writeFileRecord [subOf sub vs]).staticAddressOk)
        (by simp only [List.length_drop, List.length_cons] at hlen ⊢; omega) hdrop
      refine ⟨w, b, by simp only [hle, ↓reduceIte, haddr, bind_ok, hw], ?_⟩
      have hsubOf : subOf sub vs =
          ⟨r, Modbus.be16 f1 f0, Modbus.be16 n1 n0, vs⟩ := by
        simp only [subOf, sub, hfr, hff, hfn]
      simp only [Modbus.parseWriteSubs, hend, ↓reduceIte, hvs]
      revert hspec
      cases Modbus.parseWriteSubs fuel (rest.drop (2 * Modbus.be16 l1 l0)) with
      | none => intro h; exact h
      | some subs =>
        intro h
        refine ⟨h.1, ?_⟩
        rw [h.2, ← hsubOf]
        simp only [Modbus.Request.staticAddressOk, List.all_cons,
          List.all_nil, Bool.and_true, Bool.and_assoc]

/-- Function 21 with the fixed checks before the loop, in the order of
`decodeRequestFields` and `decodeRequest`. -/
def read (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if 252 < data.length then .error .pduTooLong else
  match data with
  | [] => .error .lengthMismatch
  | bc :: body =>
    if bc.val < 9 then .error .byteCountOutOfRange
    else if 251 < bc.val then .error .byteCountOutOfRange
    else if data.length ≠ 1 + bc.val then .error .lengthMismatch
    else match Modbus.parseWriteSubs body.length body with
      | none => .error .lengthMismatch
      | some subs =>
        if (Modbus.Request.writeFileRecord subs).staticAddressOk then
          .ok (.writeFileRecord subs)
        else .error .addressOutOfRange

private def fields (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  match data with
  | bc :: rest =>
    if ¬ (0x09 ≤ bc.val ∧ bc.val ≤ 0xFB) then .error .byteCountOutOfRange
    else if rest.length ≠ bc.val then .error .lengthMismatch
    else match Modbus.parseWriteSubs rest.length rest with
      | none => .error .lengthMismatch
      | some subs => .ok (.writeFileRecord subs)
  | [] => .error .lengthMismatch

private def after : Except Modbus.RequestError Modbus.Request →
    Except Modbus.RequestError Modbus.Request
  | .error e => .error e
  | .ok q => if q.staticAddressOk then .ok q else .error .addressOutOfRange

theorem decode_write (data : Bytes) :
    Modbus.decodeRequest (byte 21 :: data) = read data := by
  have heq : Modbus.decodeRequest (byte 21 :: data) =
      after (if data.length + 1 > 253 then .error .pduTooLong else fields data) := rfl
  rw [heq]
  by_cases hl : 252 < data.length
  · simp [read, after, hl, show 253 < data.length + 1 by omega]
  simp only [read, hl, show ¬253 < data.length + 1 by omega, ↓reduceIte]
  cases data with
  | nil => rfl
  | cons bc body =>
    by_cases hmin : bc.val < 9
    · simp [fields, after, hmin, show ¬9 ≤ bc.val by omega]
    simp only [hmin, ↓reduceIte]
    by_cases hmax : 251 < bc.val
    · simp [fields, after, hmax, show ¬bc.val ≤ 251 by omega]
    simp only [hmax, ↓reduceIte]
    have hrange : 9 ≤ bc.val ∧ bc.val ≤ 251 := by omega
    simp only [fields]
    by_cases hlen : body.length = bc.val
    · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte, hrange, and_self,
        List.length_cons, show bc.val + 1 = 1 + bc.val by omega]
      cases Modbus.parseWriteSubs bc.val body with
      | none => rfl
      | some subs => simp only [after]
    · have hlen' : body.length + 1 ≠ 1 + bc.val := by omega
      simp [hlen, hlen', hrange, after]

/-- What a reader result means: the sub-requests in the returned span of
the data. -/
def view (data : Bytes) : core.result.Result parse.Span modbus.FileWriteError →
    Except Modbus.RequestError Modbus.Request
  | .Ok span => .ok (.writeFileRecord ((Modbus.parseWriteSubs (span.end.val - span.start.val)
      ((data.drop span.start.val).take (span.end.val - span.start.val))).getD []))
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .ByteCountOutOfRange => .error .byteCountOutOfRange
  | .Err .AddressOutOfRange => .error .addressOutOfRange

theorem read_file_write_spec (sl : Slice U8) :
    ∃ out, modbus.read_file_write sl = ok out ∧
      view sl.val out = Modbus.decodeRequest (byte 21 :: sl.val) := by
  rw [decode_write]
  unfold modbus.read_file_write
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hn : Slice.len sl > 252#usize := hl
    exact ⟨.Err .PduTooLong, by simp [hn], by simp [view, read, hl]⟩
  have hn : ¬Slice.len sl > 252#usize := hl
  simp only [hn, ↓reduceIte, byte_at_spec, bind_ok]
  have hsl : sl.val.length ≤ 252 := by omega
  cases hs : sl.val with
  | nil =>
    refine ⟨.Err .LengthMismatch, by simp, ?_⟩
    simp [view, read]
  | cons bc body =>
    have hsmall : ¬252 < (bc :: body).length := by rw [← hs]; omega
    simp only [show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]
    by_cases hmin : bc.val < 9
    · have hc : bc < 9#u8 := hmin
      exact ⟨.Err .ByteCountOutOfRange, by simp [hc],
        by simp only [view, read, hsmall, hmin, ↓reduceIte]⟩
    have hcmin : ¬bc < 9#u8 := hmin
    simp only [hcmin, ↓reduceIte]
    by_cases hmax : 251 < bc.val
    · have hc : bc > 251#u8 := hmax
      exact ⟨.Err .ByteCountOutOfRange, by simp [hc],
        by simp only [view, read, hsmall, hmin, hmax, ↓reduceIte]⟩
    have hcmax : ¬bc > 251#u8 := hmax
    simp only [hcmax, ↓reduceIte, lift, bind_ok]
    obtain ⟨total, ht, hv⟩ := Library.ok_of_spec (Usize.add_spec
      (x := 1#usize) (y := UScalar.cast .Usize bc)
      (by rw [ModbusMultipleWrite.cast_usize]; have := bc.hmax; scalar_tac))
    have htotal : total.val = 1 + bc.val := by
      simpa only [ModbusMultipleWrite.cast_usize, show (1#usize).val = 1 from rfl] using hv
    rw [ht, bind_ok]
    by_cases hlen : sl.val.length = 1 + bc.val
    · have ht' : Slice.len sl = total := UScalar.eq_of_val_eq (by rw [htotal]; exact hlen)
      simp only [ht', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hbody : body.length = bc.val := by simp only [hs, List.length_cons] at hlen; omega
      have hbodyLen : (bc :: body).length = 1 + bc.val := by simp [hbody, Nat.add_comm]
      obtain ⟨w, b, hloop, hspec⟩ := loop_spec sl hsl body.length body 1#usize true
        (Nat.le_refl _) (by simp [hs])
      rw [hloop, bind_ok]
      have hread : read (bc :: body) = (match Modbus.parseWriteSubs body.length body with
          | none => .error .lengthMismatch
          | some subs =>
            if (Modbus.Request.writeFileRecord subs).staticAddressOk then
              .ok (.writeFileRecord subs)
            else .error .addressOutOfRange) := by
        simp only [read, hmin, hmax, hbodyLen, show ¬252 < 1 + bc.val by omega, ne_eq,
          not_true_eq_false, ↓reduceIte]
      rw [hread]
      revert hspec
      cases hp : Modbus.parseWriteSubs body.length body with
      | none =>
        intro hw
        subst hw
        exact ⟨.Err .LengthMismatch, by simp, rfl⟩
      | some subs =>
        rintro ⟨rfl, rfl⟩
        simp only [Bool.true_and]
        by_cases haddr : (Modbus.Request.writeFileRecord subs).staticAddressOk = true
        · refine ⟨.Ok ⟨1#usize, total⟩, by simp [haddr], ?_⟩
          simp only [view, haddr, ↓reduceIte]
          have hspan : ((bc :: body).drop 1).take (total.val - 1) = body := by
            simp [htotal, ← hbody]
          have hfuel : total.val - 1 = body.length := by omega
          change Except.ok (Modbus.Request.writeFileRecord
            ((Modbus.parseWriteSubs (total.val - 1)
              (((bc :: body).drop 1).take (total.val - 1))).getD [])) = _
          rw [hspan, hfuel, hp]
          rfl
        · exact ⟨.Err .AddressOutOfRange, by simp [haddr], by simp [view, haddr]⟩
    · have ht' : Slice.len sl ≠ total := by
        intro he
        have he' := congrArg UScalar.val he
        exact hlen (he'.trans htotal)
      have hne : (bc :: body).length ≠ 1 + bc.val := by rw [← hs]; exact hlen
      refine ⟨.Err .LengthMismatch, by simp [ht'], ?_⟩
      simp only [view, read, hsmall, hmin, hmax, ↓reduceIte]
      split
      · rfl
      · rename_i h
        exact False.elim (h hne)

#print axioms regsOf_even
#print axioms file_address_ok_spec
#print axioms loop_spec
#print axioms decode_write
#print axioms read_file_write_spec

end ModbusFileWrite

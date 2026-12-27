import ModbusProofs.Effect.FileLayout
import ModbusProofs.Effect.FileScan
import ModbusProofs.Effect.MultipleWrite
import ModbusProofs.Lemmas.FileSpec

/-! # Effect lemmas for Read File Record (function 20)

Per-function effects for `read_file_request_loop` and `read_file_request`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusEffect

/-- Budget invariant for `FileReadScan` after charging `used` response bytes. -/
def FileReadBudget (s : modbus.FileReadScan) (used : Nat) : Prop :=
  s.response_too_long = decide (245 < used) ∧
    (used ≤ 245 → s.response_left.val = 245 - used)

/-- Result of running `read_file_request_loop` over parsed sub-requests. -/
structure FileReadLoopPost (sl : Slice U8) (s : modbus.FileReadScan) (at_ : Usize)
    (used : Nat) (subs : List Modbus.FileReadSub) (t : modbus.FileReadScan) : Prop where
  run : modbus.read_file_request_loop sl s at_ true = ok (t, true)
  budget : FileReadBudget t (used + ModbusFileSpec.charge subs)
  address_ok : t.address_ok =
    (s.address_ok && (Modbus.Request.readFileRecord subs).staticAddressOk)

private theorem account_budget_step (s : modbus.FileReadScan) (sub : modbus.FileReadSub)
    (used : Nat) (hs : FileReadBudget s used) :
    ∃ t, modbus.FileReadScan.account s sub = ok t ∧
      FileReadBudget t (used + (2 + 2 * (word16 sub.quantity).val)) := by
  obtain ⟨t, hacc⟩ := account_effect s sub
  refine ⟨t, hacc.run, ?_, ?_⟩
  · rw [hacc.response_too_long]
    by_cases hc : s.response_left.val < 2 + 2 * (word16 sub.quantity).val
    · simp only [hc, ↓reduceIte]
      symm
      apply decide_eq_true
      by_cases hu : used ≤ 245
      · have := hs.2 hu; omega
      · omega
    · simp only [hc, ↓reduceIte, hs.1]
      congr 1
      apply propext
      constructor
      · omega
      · intro h
        by_contra hu
        have := hs.2 (by omega)
        omega
  · intro h
    have hu : used ≤ 245 := by omega
    have hrem := hs.2 hu
    have hc : ¬ s.response_left.val < 2 + 2 * (word16 sub.quantity).val := by omega
    have hl : t.response_left.val = s.response_left.val - (2 + 2 * (word16 sub.quantity).val) := by
      simpa only [word16, hc, ↓reduceIte] using hacc.response_left
    omega

private theorem account_address_step (s : modbus.FileReadScan) (sub : modbus.FileReadSub) :
    ∃ t, modbus.FileReadScan.account s sub = ok t ∧
      t.address_ok = (s.address_ok &&
        (Modbus.Request.readFileRecord
          [⟨sub.reference, (word16 sub.file).val, (word16 sub.record).val,
            (word16 sub.quantity).val⟩]).staticAddressOk) := by
  obtain ⟨t, hacc⟩ := account_effect s sub
  refine ⟨t, hacc.run, ?_⟩
  rw [hacc.address_ok]
  have hfile : word16 sub.file = 0#u16 ↔ (word16 sub.file).val = 0 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  have href : (sub.reference = 6#u8) ↔ sub.reference = Wire.byte 6 := Iff.rfl
  have hf : (word16 sub.file).val < 65536 := by have := (word16 sub.file).hmax; scalar_tac
  apply Bool.eq_iff_iff.mpr
  simp only [Modbus.Request.staticAddressOk, List.all_cons, List.all_nil,
    Bool.and_eq_true, decide_eq_true_eq, and_true,
    bne_iff_ne, ne_eq, hfile, href, UScalar.le_equiv,
    show (9999#u16).val = 9999 from rfl]
  change _ ↔ (s.address_ok = true ∧
    (((sub.reference = Wire.byte 6 ∧ 1 ≤ (word16 sub.file).val) ∧ (word16 sub.file).val ≤ 65535) ∧
      (word16 sub.record).val ≤ 9999) ∧ (word16 sub.record).val + (word16 sub.quantity).val ≤ 10000)
  constructor
  · rintro ⟨⟨⟨⟨hs, hr⟩, hf0⟩, ha⟩, hn⟩
    exact ⟨hs, ⟨⟨⟨hr, by omega⟩, by omega⟩, ha⟩, hn⟩
  · rintro ⟨hs, ⟨⟨⟨hr, hfmin⟩, _⟩, ha⟩, hn⟩
    exact ⟨⟨⟨⟨hs, hr⟩, by omega⟩, ha⟩, hn⟩

private theorem fileSubParsed_cons (r f1 f0 a1 a0 n1 n0 : U8) (rest : Bytes) :
    fileSubParsed (r :: f1 :: f0 :: a1 :: a0 :: n1 :: n0 :: rest) =
      fileSubParsed [r, f1, f0, a1, a0, n1, n0] := by
  simp [fileSubParsed]

private theorem fileSubParsed_seven (r f1 f0 a1 a0 n1 n0 : U8) :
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

theorem read_file_request_loop_effect (sl : Slice U8) (bs : Bytes) : ∀ subs,
    Modbus.parseReadSubs bs = some subs →
    ∀ (s : modbus.FileReadScan) (at_ : Usize) (used : Nat),
      sl.val.drop at_.val = bs → FileReadBudget s used →
      ∃ t, FileReadLoopPost sl s at_ used subs t := by
  fun_induction Modbus.parseReadSubs bs with
  | case1 r f1 f0 a1 a0 n1 n0 rest ih =>
    intro subs h s at_ used hat hbudget
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    have hlen : at_.val + 7 ≤ sl.val.length := by
      have hl := congrArg List.length hat
      simp only [List.length_drop, List.length_cons] at hl
      omega
    have hlt : at_ < Slice.len sl := (show at_.val < sl.val.length by omega)
    obtain ⟨rs, hrs, hrsv⟩ := rest_spec sl at_
    rw [← hrsv] at hat
    have hr := file_read_sub_read_effect rs
    simp only [show ¬ rs.val.length < 7 by rw [hat]; simp, ↓reduceIte] at hr
    let sub := fileSubParsed [r, f1, f0, a1, a0, n1, n0]
    have hsub : fileSubParsed rs.val = sub := by rw [hat, fileSubParsed_cons]
    obtain ⟨t1, hacc, hbud⟩ := account_budget_step s sub used hbudget
    obtain ⟨t1', hacc', haddr⟩ := account_address_step s sub
    have he : t1' = t1 := by simpa only [ok.injEq] using hacc'.symm.trans hacc
    subst t1'
    obtain ⟨next, hnext, hnextv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_)
      (y := 7#usize) (by scalar_tac))
    have hdrop : sl.val.drop next.val = rest := by
      have hv : next.val = at_.val + 7 := by simpa using hnextv
      rw [hv, ← List.drop_drop, ← hrsv, hat]
      simp
    obtain ⟨t, hpost⟩ := ih tail ht t1 next (used + (2 + 2 * (word16 sub.quantity).val))
      hdrop hbud
    have h7f := fileSubParsed_seven r f1 f0 a1 a0 n1 n0
    refine ⟨t, { run := ?_, budget := ?_, address_ok := ?_ }⟩
    · rw [modbus.read_file_request_loop]
      simp only [hlt, ↓reduceIte, hrs, bind_ok, hr]
      change (do
        let scan1 ← s.account (fileSubParsed rs.val)
        let at1 ← at_ + modbus.FILE_READ_SUB_LEN
        modbus.read_file_request_loop sl scan1 at1 true) = ok (t, true)
      rw [hsub, hacc, bind_ok, file_read_sub_len_eq, hnext, bind_ok]
      exact hpost.run
    · have hsum : used + (2 + 2 * (word16 sub.quantity).val) + ModbusFileSpec.charge tail =
          used + ModbusFileSpec.charge
            (⟨r, Modbus.be16 f1 f0, Modbus.be16 a1 a0, Modbus.be16 n1 n0⟩ :: tail) := by
        simp only [sub, ModbusFileSpec.charge, List.map_cons, List.sum_cons, h7f.2.2.2]
        omega
      rw [← hsum]
      exact hpost.budget
    · rw [hpost.address_ok, haddr]
      simp only [sub, h7f.1, h7f.2.1, h7f.2.2.1, h7f.2.2.2,
        Modbus.Request.staticAddressOk, List.all_cons, List.all_nil, Bool.true_and, Bool.and_assoc]
  | case2 =>
    intro subs h s at_ used hat hbudget
    cases h
    have hge : ¬ at_ < Slice.len sl := by
      have hl := congrArg List.length hat
      simp only [List.length_drop, List.length_nil] at hl
      exact (show ¬ at_.val < sl.val.length by omega)
    refine ⟨s, { run := ?_, budget := ?_, address_ok := ?_ }⟩
    · rw [modbus.read_file_request_loop]
      simp only [hge, ↓reduceIte]
    · simpa only [ModbusFileSpec.charge, List.map_nil, List.sum_nil, Nat.add_zero] using hbudget
    · simp only [Modbus.Request.staticAddressOk, List.all_nil, Bool.and_true]
  | case3 => intro subs h; cases h

/-- Outcome of `modbus.read_file_request sl`, with spans described by bounds. -/
inductive FileReadOutcome (sl : Slice U8) :
    core.result.Result parse.Span modbus.FileReadError → Prop
  | pduTooLong :
      252 < sl.val.length →
      FileReadOutcome sl (.Err .PduTooLong)
  | empty :
      sl.val = [] →
      FileReadOutcome sl (.Err .LengthMismatch)
  | byteCountTooSmall (bc : U8) (body : Bytes) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      bc.val < 7 →
      FileReadOutcome sl (.Err .ByteCountOutOfRange)
  | byteCountTooLarge (bc : U8) (body : Bytes) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 7 →
      245 < bc.val →
      FileReadOutcome sl (.Err .ByteCountOutOfRange)
  | lengthMismatch (bc : U8) (body : Bytes) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 7 →
      ¬ 245 < bc.val →
      sl.val.length ≠ 1 + bc.val →
      FileReadOutcome sl (.Err .LengthMismatch)
  | byteCountNotMultiple (bc : U8) (body : Bytes) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 7 →
      ¬ 245 < bc.val →
      sl.val.length = 1 + bc.val →
      bc.val % 7 ≠ 0 →
      FileReadOutcome sl (.Err .ByteCountOutOfRange)
  | responseTooLong (bc : U8) (body : Bytes) (subs : List Modbus.FileReadSub) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 7 →
      ¬ 245 < bc.val →
      sl.val.length = 1 + bc.val →
      bc.val % 7 = 0 →
      Modbus.parseReadSubs body = some subs →
      245 < ModbusFileSpec.charge subs →
      FileReadOutcome sl (.Err .ResponseTooLong)
  | addressOutOfRange (bc : U8) (body : Bytes) (subs : List Modbus.FileReadSub) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 7 →
      ¬ 245 < bc.val →
      sl.val.length = 1 + bc.val →
      bc.val % 7 = 0 →
      Modbus.parseReadSubs body = some subs →
      ¬ 245 < ModbusFileSpec.charge subs →
      (Modbus.Request.readFileRecord subs).staticAddressOk ≠ true →
      FileReadOutcome sl (.Err .AddressOutOfRange)
  | valid (bc : U8) (body : Bytes) (subs : List Modbus.FileReadSub) (span : parse.Span) :
      sl.val = bc :: body →
      ¬ 252 < sl.val.length →
      ¬ bc.val < 7 →
      ¬ 245 < bc.val →
      sl.val.length = 1 + bc.val →
      bc.val % 7 = 0 →
      Modbus.parseReadSubs body = some subs →
      ¬ 245 < ModbusFileSpec.charge subs →
      (Modbus.Request.readFileRecord subs).staticAddressOk = true →
      SpanIs span 1 (1 + bc.val) →
      FileReadOutcome sl (.Ok span)

private theorem finish_file_read_loop {sl : Slice U8} {bc : U8} {body : Bytes}
    {subs : List Modbus.FileReadSub} {init : modbus.FileReadScan} {okSpan : parse.Span}
    (hs : sl.val = bc :: body) (hl : ¬ 252 < sl.val.length)
    (hmin : ¬ bc.val < 7) (hmax : ¬ 245 < bc.val) (hlen : sl.val.length = 1 + bc.val)
    (hdiv : bc.val % 7 = 0)
    (hparse : Modbus.parseReadSubs body = some subs)
    (hbud0 : FileReadBudget init 0) (haddr0 : init.address_ok = true)
    (hspan : SpanIs okSpan 1 (1 + bc.val)) :
    ∃ out : core.result.Result parse.Span modbus.FileReadError,
      (do
        let (scan, whole) ← modbus.read_file_request_loop sl init 1#usize true
        if whole = true then
          if scan.response_too_long = true then
            ok (core.result.Result.Err modbus.FileReadError.ResponseTooLong)
          else if scan.address_ok = true then
            ok (core.result.Result.Ok okSpan)
          else ok (core.result.Result.Err modbus.FileReadError.AddressOutOfRange)
        else ok (core.result.Result.Err modbus.FileReadError.LengthMismatch)) = ok out ∧
      FileReadOutcome sl out := by
  obtain ⟨final, hpost⟩ := read_file_request_loop_effect sl body subs hparse init 1#usize 0
    (by simp [hs]) hbud0
  rw [hpost.run, bind_ok]
  change ∃ out : core.result.Result parse.Span modbus.FileReadError,
    (if true = true then
      if final.response_too_long = true then
        ok (core.result.Result.Err modbus.FileReadError.ResponseTooLong)
      else if final.address_ok = true then
        ok (core.result.Result.Ok okSpan)
      else ok (core.result.Result.Err modbus.FileReadError.AddressOutOfRange)
    else ok (core.result.Result.Err modbus.FileReadError.LengthMismatch)) = ok out ∧
    FileReadOutcome sl out
  have hlong : final.response_too_long = decide (245 < ModbusFileSpec.charge subs) := by
    simpa only [Nat.zero_add] using hpost.budget.1
  have hadr : final.address_ok = (Modbus.Request.readFileRecord subs).staticAddressOk := by
    simpa only [haddr0, Bool.true_and] using hpost.address_ok
  simp only [↓reduceIte, hlong, hadr, decide_eq_true_eq]
  by_cases hcost : 245 < ModbusFileSpec.charge subs
  · exact ⟨.Err .ResponseTooLong, by simp [hcost],
      .responseTooLong bc body subs hs hl hmin hmax hlen hdiv hparse hcost⟩
  simp only [hcost, ↓reduceIte]
  by_cases haddr : (Modbus.Request.readFileRecord subs).staticAddressOk = true
  · simp only [haddr, ↓reduceIte]
    exact ⟨_, rfl,
      .valid bc body subs _ hs hl hmin hmax hlen hdiv hparse hcost haddr hspan⟩
  · exact ⟨.Err .AddressOutOfRange, by simp [haddr],
      .addressOutOfRange bc body subs hs hl hmin hmax hlen hdiv hparse hcost haddr⟩

theorem read_file_request_effect (sl : Slice U8) :
    ∃ out, modbus.read_file_request sl = ok out ∧ FileReadOutcome sl out := by
  unfold modbus.read_file_request
  rw [max_pdu_sub_one, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hn : Slice.len sl > 252#usize := hl
    exact ⟨.Err .PduTooLong, by simp [hn], .pduTooLong hl⟩
  have hn : ¬ Slice.len sl > 252#usize := hl
  simp only [hn, ↓reduceIte, byte_at_spec, bind_ok]
  cases hs : sl.val with
  | nil =>
    exact ⟨.Err .LengthMismatch, by simp, .empty hs⟩
  | cons bc body =>
    simp only [show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]
    by_cases hmin : bc.val < 7
    · have hc : bc < 7#u8 := hmin
      exact ⟨.Err .ByteCountOutOfRange, by simp [hc], .byteCountTooSmall bc body hs hl hmin⟩
    have hcmin : ¬ bc < 7#u8 := hmin
    simp only [hcmin, ↓reduceIte]
    by_cases hmax : 245 < bc.val
    · have hc : bc > 245#u8 := hmax
      exact ⟨.Err .ByteCountOutOfRange, by simp [hc], .byteCountTooLarge bc body hs hl hmin hmax⟩
    have hcmax : ¬ bc > 245#u8 := hmax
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
      have hbody : body.length = bc.val := by simp only [hs, List.length_cons] at hlen; omega
      obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec (U8.rem_spec bc (y := 7#u8) (by decide))
      have hremval : rem.val = bc.val % 7 := by simpa using hremv
      rw [hrem, bind_ok]
      by_cases hdiv : bc.val % 7 = 0
      · have hz : rem = 0#u8 := UScalar.eq_of_val_eq (by rw [hremval, hdiv]; rfl)
        simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hdiv' : body.length % 7 = 0 := by rw [hbody]; exact hdiv
        obtain ⟨subs, hparse⟩ := ModbusFileSpec.parse_exists body hdiv'
        apply finish_file_read_loop hs hl hmin hmax hlen hdiv hparse
        · exact ⟨rfl, fun _ => rfl⟩
        · rfl
        · exact ⟨rfl, htotal⟩
      · have hz : rem ≠ 0#u8 := by
          intro he
          have hv' := congrArg UScalar.val he
          simp only [show (0#u8).val = 0 from rfl, hremval] at hv'
          exact hdiv hv'
        exact ⟨.Err .ByteCountOutOfRange, by simp [hz],
          .byteCountNotMultiple bc body hs hl hmin hmax hlen hdiv⟩
    · have ht' : Slice.len sl ≠ total := by
        intro he
        have he' := congrArg UScalar.val he
        exact hlen (he'.trans htotal)
      exact ⟨.Err .LengthMismatch, by simp [ht'],
        .lengthMismatch bc body hs hl hmin hmax hlen⟩

end ModbusEffect

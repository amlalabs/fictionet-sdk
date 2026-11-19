import Http1BridgeEncoderBody
import Http1BridgeStartVersion

/-! # Bridge: `encoder.rs`, the start-line

The translated `Encoder::status_line` writes a response's status-line as the
reference renders it (`StatusLine.render`) and takes it exactly when the
reference reader `parseStatusLine` reads those octets back as that
status-line (`status_line_spec`, `parse_render`); it refuses as invalid from
inside a message, for a version a sender does not write, and for a status
outside 100 to 599 (`status_line_refused`). The check in the Rust is the
translated `start::status_line` on the octets written, which
`Http1BridgeStartVersion.status_line_spec` (start.rs, unit P1) relates to
`parseStatusLine`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Encoder

open Http1Bridge (overwrite part_spec range scan_spec FieldByte_has fieldByte)
open CodecInputProofs (cnt cnt_cons)

variable {K : Type} {LINES : Usize}

/-! ## Writes in a row -/

theorem overwrite_length (l : List U8) (i : Nat) (a : List U8) :
    (overwrite l i a).length = l.length := by
  unfold overwrite
  split
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · rfl

theorem overwrite_fit (l : List U8) (i : Nat) (a : List U8) (h : i + a.length ≤ l.length) :
    overwrite l i a = l.take i ++ a ++ l.drop (i + a.length) := by
  unfold overwrite
  rw [if_t h]

/-- Two writes in a row, the second where the first ended, are one write of
both. -/
theorem overwrite_append (l : List U8) (i : Nat) (a b : List U8)
    (h : i + a.length + b.length ≤ l.length) :
    overwrite (overwrite l i a) (i + a.length) b = overwrite l i (a ++ b) := by
  have h1 : i + a.length ≤ l.length := by omega
  have hfirst : overwrite l i a = (l.take i ++ a) ++ l.drop (i + a.length) := overwrite_fit l i a h1
  have hpre : (l.take i ++ a).length = i + a.length := by
    simp only [List.length_append, List.length_take]
    omega
  have hl : (overwrite l i a).length = l.length := overwrite_length l i a
  have hsecond : overwrite (overwrite l i a) (i + a.length) b =
      (overwrite l i a).take (i + a.length) ++ b ++
        (overwrite l i a).drop (i + a.length + b.length) :=
    overwrite_fit _ _ _ (by rw [hl]; omega)
  have hall : overwrite l i (a ++ b) = l.take i ++ (a ++ b) ++ l.drop (i + (a ++ b).length) :=
    overwrite_fit _ _ _ (by simp only [List.length_append]; omega)
  rw [hsecond, hall, hfirst, List.take_left' hpre]
  have hd : ((l.take i ++ a) ++ l.drop (i + a.length)).drop (i + a.length + b.length) =
      l.drop (i + (a ++ b).length) := by
    rw [show i + a.length + b.length = (l.take i ++ a).length + b.length by rw [hpre],
      ← List.drop_drop, List.drop_left, List.drop_drop]
    congr 1
    simp only [List.length_append]
    omega
  rw [hd]
  simp only [List.append_assoc]

/-- A write that fits. -/
theorem write_fit (out : Slice U8) (at_ : Usize) (bytes : Slice U8)
    (h : at_.val + bytes.val.length ≤ out.val.length) :
    ∃ e rs, http1.encoder.write out at_ bytes = ok (some e, rs) ∧
      e.val = at_.val + bytes.val.length ∧ rs.val = overwrite out.val at_.val bytes.val := by
  obtain ⟨⟨ro, rs⟩, hrun, hrv, hre⟩ := write_spec out at_ bytes
  rw [if_t h] at hre
  cases ro with
  | none => simp at hre
  | some e => exact ⟨e, rs, hrun, by simpa using hre, hrv⟩

/-- A write that does not fit. -/
theorem write_nofit (out : Slice U8) (at_ : Usize) (bytes : Slice U8)
    (h : out.val.length < at_.val + bytes.val.length) :
    ∃ rs, http1.encoder.write out at_ bytes = ok (none, rs) ∧ rs.val = out.val := by
  obtain ⟨⟨ro, rs⟩, hrun, hrv, hre⟩ := write_spec out at_ bytes
  rw [if_f (by omega)] at hre
  cases ro with
  | none =>
    refine ⟨rs, hrun, ?_⟩
    rw [hrv]
    unfold overwrite
    rw [if_f (by omega)]
  | some e => simp at hre

/-! ## The status-line -/

theorem fieldByte_eq_reason : ∀ x : Http1Spec.Byte, fieldByte x = isReasonOctet x := by
  decide

theorem cnt_eq_length_iff (pc : U8 → Bool) :
    ∀ l : List U8, cnt pc l = l.length ↔ l.all pc = true
  | [] => by simp [cnt]
  | b :: t => by
    rw [cnt_cons]
    by_cases hb : pc b = true
    · simp only [hb, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff, List.all_cons,
        Bool.true_and]
      exact cnt_eq_length_iff pc t
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.all_cons,
        Bool.false_and]
      constructor
      · intro h
        omega
      · intro h
        exact absurd h (by simp)

/-- The clean flag `status_line` passes: every octet of the line is a reason
octet, as the reader's `clean` argument asks. -/
theorem clean_flag (line : Slice U8) (n : Usize)
    (hn : n.val = cnt (fun b => fieldByte (specByte b)) (line.val.drop 0)) :
    decide (n = Slice.len line) = (specBytes line.val).all isReasonOctet := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  have hlen : (Slice.len line).val = line.val.length := Slice.len_val line
  constructor
  · intro h
    have hc : cnt (fun b => fieldByte (specByte b)) line.val = line.val.length := by
      rw [← hlen, ← h, hn, List.drop_zero]
    rw [cnt_eq_length_iff] at hc
    simp only [specBytes, List.all_map]
    rw [List.all_eq_true] at hc ⊢
    intro x hx
    have := hc x hx
    simp only [Function.comp_apply, ← fieldByte_eq_reason]
    exact this
  · intro h
    apply UScalar.eq_of_val_eq
    rw [hn, hlen, List.drop_zero, cnt_eq_length_iff]
    simp only [specBytes, List.all_map] at h
    rw [List.all_eq_true] at h ⊢
    intro x hx
    have := h x hx
    simp only [Function.comp_apply, ← fieldByte_eq_reason] at this
    exact this

/-- `write` at any position, read as its two outcomes. -/
theorem write_at (out : Slice U8) (at_ : Usize) (bytes : Slice U8) :
    ∃ ro rs, http1.encoder.write out at_ bytes = ok (ro, rs) ∧
      rs.val = overwrite out.val at_.val bytes.val ∧
      (at_.val + bytes.val.length ≤ out.val.length →
        ∃ w : Usize, ro = some w ∧ w.val = at_.val + bytes.val.length) ∧
      (out.val.length < at_.val + bytes.val.length → ro = none) := by
  obtain ⟨⟨ro, rs⟩, hrun, hrv, hre⟩ := write_spec out at_ bytes
  refine ⟨ro, rs, hrun, hrv, ?_, ?_⟩
  · intro hfit
    rw [if_t hfit] at hre
    cases ro with
    | none => simp at hre
    | some w => exact ⟨w, rfl, by simpa using hre⟩
  · intro hno
    rw [if_f (by omega)] at hre
    cases ro with
    | none => rfl
    | some w => simp at hre

/-- The reference's reading of a status-line it renders, for a version a
sender writes and a code below 1000: the line itself when its reason is all
reason-phrase octets, nothing otherwise. -/
theorem parse_render (sl : Http1Spec.StatusLine) (hv : sl.version.Valid) (hc : sl.code < 1000) :
    parseStatusLine sl.render = if sl.reason.all isReasonOctet then some sl else none := by
  by_cases hr : sl.reason.all isReasonOctet = true
  · rw [if_t hr]
    exact (parseStatusLine_iff _ _).mpr ⟨⟨hv, hc, (optReason_iff _).mpr hr⟩, rfl⟩
  · rw [if_f hr]
    cases hp : parseStatusLine sl.render with
    | none => rfl
    | some sl' =>
      exfalso
      obtain ⟨hv', hre⟩ := (parseStatusLine_iff _ _).mp hp
      have hall := Http1Bridge.render_all_reason sl' hv'
      rw [hre] at hall
      simp only [Http1Spec.StatusLine.render, List.all_append, Bool.and_eq_true] at hall
      exact hr hall.2

theorem sendable_valid (v : http1.start.Version)
    (hv : (versionOf v == http11 || versionOf v == http10) = true) : (versionOf v).Valid := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with h | h <;> rw [h] <;> exact ⟨by decide, by decide⟩

/-- `status_line` from between messages, for a version a sender writes and a
status from 100 to 599. The octets `L` it writes first are the reference's
`StatusLine.render` of the version, the status and the reason. When they do
not fit, the call is refused for room. When they fit, the call takes them
exactly when the reference's `parseStatusLine` reads them back as that
status-line (`parse_render`: when the reason holds only HTAB, SP, VCHAR and
obs-text), and is refused as invalid otherwise. A line it takes is ended with
CRLF and starts a response head, or is refused for room when the CRLF does not
fit. A refused call leaves the encoder as it was. -/
theorem status_line_spec (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (hst : e.state = .Idle) (out : Slice U8) (v : http1.start.Version) (status : U16)
    (reason : Slice U8) (hv : (versionOf v == http11 || versionOf v == http10) = true)
    (hs : 100 ≤ status.val ∧ status.val ≤ 599) :
    ∃ L r e' o, http1.encoder.Encoder.status_line inst e out v status reason = ok (r, e', o) ∧
      specBytes L = (StatusLine.mk (versionOf v) status.val (specBytes reason.val)).render ∧
      (out.val.length < L.length → r = .Err .Room ∧ e' = e) ∧
      (L.length ≤ out.val.length → parseStatusLine (specBytes L) = none →
        r = .Err .Invalid ∧ e' = e) ∧
      (L.length ≤ out.val.length → out.val.length < L.length + 2 →
        parseStatusLine (specBytes L) =
          some (StatusLine.mk (versionOf v) status.val (specBytes reason.val)) →
        r = .Err .Room ∧ e' = e) ∧
      (L.length + 2 ≤ out.val.length →
        parseStatusLine (specBytes L) =
          some (StatusLine.mk (versionOf v) status.val (specBytes reason.val)) →
        ∃ w : Usize, r = .Ok () ∧ w.val = L.length + 2 ∧
          o.val = overwrite out.val 0 (L ++ [13#u8, 10#u8]) ∧
          e' = { e with
            state := .Head, request := false, connect := false, version := v,
            status := status, filled := w, count := 0#usize,
            start_end := core.num.Usize.wrapping_sub w 2#usize }) := by
  have hsend : http1.encoder.sendable v = ok true := by rw [sendable_spec, hv]
  obtain ⟨d1, hd1, hd1v⟩ := Library.ok_of_spec (U16.div_spec status (y := 100#u16) (by decide))
  obtain ⟨d2, hd2, hd2v⟩ := Library.ok_of_spec (U16.div_spec status (y := 10#u16) (by decide))
  obtain ⟨d3, hd3, hd3v⟩ := Library.ok_of_spec (U16.rem_spec d2 (y := 10#u16) (by decide))
  obtain ⟨d4, hd4, hd4v⟩ := Library.ok_of_spec (U16.rem_spec status (y := 10#u16) (by decide))
  have v100 : (100#u16 : U16).val = 100 := rfl
  have v10 : (10#u16 : U16).val = 10 := rfl
  rw [v100] at hd1v
  rw [v10] at hd2v hd3v hd4v
  obtain ⟨a, ha, hav⟩ := version_octets_spec v
  have hal : a.val.length = 8 := array_length a
  let c5 : Slice U8 := Array.to_slice (Array.make 5#usize [32#u8,
    core.num.U8.wrapping_add 48#u8 (UScalar.cast .U8 d1),
    core.num.U8.wrapping_add 48#u8 (UScalar.cast .U8 d3),
    core.num.U8.wrapping_add 48#u8 (UScalar.cast .U8 d4), 32#u8])
  have hc5 : c5.val.length = 5 := rfl
  let L := a.val ++ c5.val ++ reason.val
  have hLl : L.length = 13 + reason.val.length := by
    simp only [L, List.length_append, hal, hc5]
  have hcode : specBytes c5.val = [bSP] ++ code3 status.val ++ [bSP] := by
    have hc5v : c5.val = [32#u8,
        core.num.U8.wrapping_add 48#u8 (UScalar.cast .U8 d1),
        core.num.U8.wrapping_add 48#u8 (UScalar.cast .U8 d3),
        core.num.U8.wrapping_add 48#u8 (UScalar.cast .U8 d4), 32#u8] := rfl
    have h1 : (UScalar.cast .U8 d1).val = status.val / 100 % 10 := by
      rw [UScalar.cast_val_eq, hd1v]
      simp only [UScalarTy.U8_numBits_eq]
      omega
    have h3 : (UScalar.cast .U8 d3).val = status.val / 10 % 10 := by
      rw [UScalar.cast_val_eq, hd3v, hd2v]
      simp only [UScalarTy.U8_numBits_eq]
      omega
    have h4 : (UScalar.cast .U8 d4).val = status.val % 10 := by
      rw [UScalar.cast_val_eq, hd4v]
      simp only [UScalarTy.U8_numBits_eq]
      omega
    rw [hc5v]
    simp only [specBytes, List.map_cons, List.map_nil, specByte_wrapping_add, code3, h1, h3, h4]
    rfl
  have hrender : specBytes L =
      (StatusLine.mk (versionOf v) status.val (specBytes reason.val)).render := by
    simp only [L, specBytes, List.map_append] at hcode hav ⊢
    rw [hav, hcode]
    simp [StatusLine.render]
  have hparse : parseStatusLine (specBytes L) =
      if (specBytes reason.val).all isReasonOctet then
        some (StatusLine.mk (versionOf v) status.val (specBytes reason.val))
      else none := by
    rw [hrender]
    exact parse_render _ (sendable_valid v hv) (by simp only; omega)
  have hcond : ¬ (status.val < 100 ∨ 599 < status.val) := by omega
  have hz : (0#usize : Usize).val = 0 := rfl
  -- the version octets
  obtain ⟨o1, s1, hw1, hs1, hf1, hn1⟩ := write_at out 0#usize (Array.to_slice a)
  have hl1 : s1.val.length = out.val.length := by rw [hs1]; exact overwrite_length _ _ _
  by_cases h1 : 8 ≤ out.val.length
  swap
  · rw [hn1 (by rw [hz, to_slice_val, hal]; omega)] at hw1
    have hrun : http1.encoder.Encoder.status_line inst e out v status reason =
        ok (.Err .Room, e, s1) := by
      unfold http1.encoder.Encoder.status_line http1.encoder.Encoder.refuse
      simp [hst, hsend, hd1, hd2, hd3, hd4, ha, lift, eta_state e hst, hcond, hw1]
    exact ⟨L, _, _, _, hrun, hrender, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  obtain ⟨w1, rfl, hw1v⟩ := hf1 (by rw [hz, to_slice_val, hal]; omega)
  rw [hz, to_slice_val, Nat.zero_add] at hw1v
  -- the status code
  obtain ⟨o2, s2, hw2, hs2, hf2, hn2⟩ := write_at s1 w1 c5
  have hl2 : s2.val.length = out.val.length := by rw [hs2, overwrite_length, hl1]
  by_cases h2 : 13 ≤ out.val.length
  swap
  · rw [hn2 (by rw [hl1, hw1v, hal, hc5]; omega)] at hw2
    have hrun : http1.encoder.Encoder.status_line inst e out v status reason =
        ok (.Err .Room, e, s2) := by
      unfold http1.encoder.Encoder.status_line http1.encoder.Encoder.refuse
      simp [hst, hsend, hd1, hd2, hd3, hd4, ha, lift, eta_state e hst, hcond, hw1, hw2, c5]
    exact ⟨L, _, _, _, hrun, hrender, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  obtain ⟨w2, rfl, hw2v⟩ := hf2 (by rw [hl1, hw1v, hal, hc5]; omega)
  rw [hw1v] at hw2v
  -- the reason
  obtain ⟨o3, s3, hw3, hs3, hf3, hn3⟩ := write_at s2 w2 reason
  have hl3 : s3.val.length = out.val.length := by rw [hs3, overwrite_length, hl2]
  by_cases h3 : L.length ≤ out.val.length
  swap
  · rw [hn3 (by rw [hl2, hw2v, hal, hc5]; omega)] at hw3
    have hrun : http1.encoder.Encoder.status_line inst e out v status reason =
        ok (.Err .Room, e, s3) := by
      unfold http1.encoder.Encoder.status_line http1.encoder.Encoder.refuse
      simp [hst, hsend, hd1, hd2, hd3, hd4, ha, lift, eta_state e hst, hcond, hw1, hw2, hw3, c5]
    exact ⟨L, _, _, _, hrun, hrender, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  obtain ⟨w3, rfl, hw3v⟩ := hf3 (by rw [hl2, hw2v, hal, hc5]; omega)
  rw [hw2v] at hw3v
  have hw3L : w3.val = L.length := by rw [hw3v]; simp only [L, List.length_append]
  -- what is in the room: the line
  have hs3L : s3.val = overwrite out.val 0 L := by
    have k1 := overwrite_append out.val 0 a.val c5.val (by rw [hal, hc5]; omega)
    have k2 := overwrite_append out.val 0 (a.val ++ c5.val) reason.val
      (by simp only [List.length_append, hal, hc5]; omega)
    simp only [Nat.zero_add, List.length_append] at k1 k2
    rw [hs3, hs2, hs1, hz, to_slice_val, hw2v, hw1v, k1, k2]
  obtain ⟨line, hpart, hline⟩ := part_spec s3 0#usize w3
  have hlineL : line.val = L := by
    rw [hline, hs3L, hz, hw3L]
    unfold range
    rw [if_t ⟨Nat.zero_le _, by rw [overwrite_length]; exact h3⟩,
      overwrite_fit _ _ _ (by simpa using h3)]
    simp
  obtain ⟨i10, hscan, hi10⟩ :=
    scan_spec http1.class.FieldByte.Insts.Fictionet_codecAsciiClass _ FieldByte_has line 0#usize
  have hclean := clean_flag line i10 hi10
  obtain ⟨rd, hrd, hrdv⟩ := Http1Bridge.status_line_spec line _ hclean
  rw [hlineL, hparse] at hrdv
  by_cases hcl : (specBytes reason.val).all isReasonOctet = true
  swap
  · -- the reader refuses the line
    have hnone : rd = none := by
      rw [if_f hcl] at hrdv
      cases rd with
      | none => rfl
      | some x => simp at hrdv
    subst hnone
    have hrun : http1.encoder.Encoder.status_line inst e out v status reason =
        ok (.Err .Invalid, e, s3) := by
      unfold http1.encoder.Encoder.status_line http1.encoder.Encoder.refuse
      simp [hst, hsend, hd1, hd2, hd3, hd4, ha, lift, eta_state e hst, hcond, hw1, hw2, hw3, c5,
        hpart, hscan, hrd]
    refine ⟨L, _, _, _, hrun, hrender, fun h => absurd h (by omega), fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ hp => ?_, fun _ hp => ?_⟩
    · rw [hparse, if_f hcl] at hp
      cases hp
    · rw [hparse, if_f hcl] at hp
      cases hp
  -- the reader takes the line: the CRLF
  have hsome : ∃ x, rd = some x := by
    rw [if_t hcl] at hrdv
    cases rd with
    | none => simp at hrdv
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := hsome
  have hpok : parseStatusLine (specBytes L) =
      some (StatusLine.mk (versionOf v) status.val (specBytes reason.val)) := by
    rw [hparse, if_t hcl]
  obtain ⟨o4, s4, hw4, hs4, hf4, hn4⟩ :=
    write_at s3 w3 (Array.to_slice (Array.make 2#usize [13#u8, 10#u8]))
  have hcr : (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])).val = [13#u8, 10#u8] := rfl
  by_cases h4 : L.length + 2 ≤ out.val.length
  swap
  · rw [hn4 (by rw [hl3, hw3L, hcr]; simp only [List.length_cons, List.length_nil]; omega)] at hw4
    have hrun : http1.encoder.Encoder.status_line inst e out v status reason =
        ok (.Err .Room, e, s4) := by
      unfold http1.encoder.Encoder.status_line http1.encoder.Encoder.refuse
      simp [hst, hsend, hd1, hd2, hd3, hd4, ha, lift, eta_state e hst, hcond, hw1, hw2, hw3, c5,
        hpart, hscan, hrd, hw4]
    exact ⟨L, _, _, _, hrun, hrender, fun h => absurd h (by omega),
      fun _ hp => (by rw [hpok] at hp; cases hp), fun _ _ _ => ⟨rfl, rfl⟩,
      fun h => absurd h (by omega)⟩
  obtain ⟨w4, rfl, hw4v⟩ :=
    hf4 (by rw [hl3, hw3L, hcr]; simp only [List.length_cons, List.length_nil]; omega)
  have hrun : http1.encoder.Encoder.status_line inst e out v status reason =
      ok (.Ok (), { e with
        state := .Head, request := false, connect := false, version := v,
        status := status, filled := w4, count := 0#usize,
        start_end := core.num.Usize.wrapping_sub w4 2#usize }, s4) := by
    unfold http1.encoder.Encoder.status_line http1.encoder.Encoder.refuse
    simp [hst, hsend, hd1, hd2, hd3, hd4, ha, lift, hcond, hw1, hw2, hw3, c5,
      hpart, hscan, hrd, hw4]
  refine ⟨L, _, _, _, hrun, hrender, fun h => absurd h (by omega),
    fun _ hp => (by rw [hpok] at hp; cases hp), fun _ h => absurd h (by omega), fun _ _ => ?_⟩
  refine ⟨w4, rfl, ?_, ?_, rfl⟩
  · rw [hw4v, hw3L, hcr]
    rfl
  · rw [hs4, hs3L, hw3L, hcr]
    have k := overwrite_append out.val 0 L [13#u8, 10#u8] (by simpa using h4)
    rw [Nat.zero_add] at k
    exact k

/-- `status_line` refuses as invalid, writing nothing and leaving the encoder
as it was, when the encoder is in a message, the version is not one a sender
writes, or the status is outside 100 to 599 (RFC 9110 15). -/
theorem status_line_refused (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out : Slice U8) (v : http1.start.Version) (status : U16) (reason : Slice U8)
    (h : e.state ≠ .Idle ∨ (versionOf v == http11 || versionOf v == http10) = false ∨
      status.val < 100 ∨ 599 < status.val) :
    http1.encoder.Encoder.status_line inst e out v status reason = ok (.Err .Invalid, e, out) := by
  unfold http1.encoder.Encoder.status_line http1.encoder.Encoder.refuse
  rw [sendable_spec]
  rcases h with h | h | h | h
  · cases hs : e.state <;> simp_all <;> rw [← hs]
  · cases hs : e.state <;> simp_all <;> rw [← hs]
  · cases hs : e.state <;> simp_all <;> rw [← hs]
  · cases hs : e.state <;> simp_all <;> rw [← hs]

#print axioms overwrite_append
#print axioms write_fit
#print axioms write_nofit
#print axioms write_at
#print axioms parse_render
#print axioms sendable_valid
#print axioms status_line_spec
#print axioms status_line_refused

end Http1Bridge.Encoder

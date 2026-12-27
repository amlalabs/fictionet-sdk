import Http1BridgeEncoderHead
import Http1BridgeSend
import Http1BridgeFieldLine
import Http1BridgeLines

/-! # Bridge: `encoder.rs`, a field line

The translated `Encoder::field` writes `fieldLineOf` of the field and CRLF
where the head (or trailer section) so far ends, and takes the field exactly
when the reference's sender check `sendFieldB` holds, the name is not "close"
(RFC 9112 9.6) and, in a trailer section, the name is not `headerOnlyField`
(RFC 9110 6.5.1). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Encoder

open Http1Bridge (overwrite part_spec range all_spec FieldByte_has fieldByte at_spec atVal sb
  is_ws_spec same_spec header_only_spec)
open CodecInputProofs (cnt cnt_cons leading_short_spec)

variable {K : Type} {LINES : Usize}

/-! ## What the checks decide -/

/-- The first octet of a value is whitespace. -/
def edgeFirst : Http1Spec.Bytes → Bool
  | [] => false
  | x :: _ => isWsp x

/-- The last octet of a value is whitespace. -/
def edgeLast (s : Http1Spec.Bytes) : Bool :=
  match s.getLast? with
  | none => false
  | some x => isWsp x

theorem fv_split : ∀ x : Http1Spec.Byte, isFieldVchar x = (fieldByte x && !isWsp x) := by
  decide

theorem rest_all (a : Http1Spec.Byte) (r : Http1Spec.Bytes) :
    fieldValueRest a r =
      (r.all fieldByte && isFieldVchar ((a :: r).getLast (List.cons_ne_nil a r))) := by
  induction r generalizing a with
  | nil => simp [fieldValueRest]
  | cons y r ih =>
    rw [fieldValueRest, ih y, List.getLast_cons (List.cons_ne_nil y r)]
    simp only [List.all_cons, fieldByte, Bool.and_assoc]

/-- field-value, as the encoder checks it: every octet a field-vchar, SP or
HTAB, and neither the first nor the last one whitespace. -/
theorem value_iff (s : Http1Spec.Bytes) :
    fieldValueB s = (s.all fieldByte && !edgeFirst s && !edgeLast s) := by
  cases s with
  | nil => rfl
  | cons x r =>
    have hL : (x :: r).getLast? = some ((x :: r).getLast (List.cons_ne_nil x r)) :=
      List.getLast?_eq_some_getLast _
    simp only [fieldValueB, rest_all, edgeFirst, edgeLast, hL]
    have hmem := List.getLast_mem (List.cons_ne_nil x r)
    generalize (x :: r).getLast (List.cons_ne_nil x r) = L at hmem ⊢
    rw [fv_split x, fv_split L]
    cases hfx : fieldByte x <;> cases hwx : isWsp x <;> cases hfL : fieldByte L <;>
      cases hwL : isWsp L <;> cases hr : r.all fieldByte <;> simp_all
    all_goals (rcases hmem with hm | hm <;> simp_all)

theorem token_iff (nm : List U8) (n : Nat)
    (hn : n = cnt (fun b => isTchar (specByte b)) nm) :
    (nm = [] ∨ ¬ n = nm.length) ↔ tokenB (specBytes nm) = false := by
  rw [hn, cnt_eq_length_iff]
  cases nm with
  | nil => simp [tokenB, specBytes]
  | cons x r => simp [tokenB, specBytes, List.all_map, Function.comp_def]

theorem clean_iff (vl : List U8) (n : Nat)
    (hn : n = cnt (fun b => fieldByte (specByte b)) (vl.drop 0)) :
    ¬ n = vl.length ↔ (specBytes vl).all fieldByte = false := by
  rw [hn, List.drop_zero, cnt_eq_length_iff]
  simp [specBytes, List.all_map, Function.comp_def]

theorem cast_byte (w : U16) (x : U8) (h : w.val = x.val) :
    specByte (UScalar.cast .U8 w) = specByte x := by
  unfold specByte
  congr 1
  rw [UScalar.cast_val_eq, h]
  simp only [UScalarTy.U8_numBits_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem first_iff (vl : List U8) (first : U16) (h : first.val = atVal vl 0) :
    (first.val < 256 ∧ isWsp (specByte (UScalar.cast .U8 first)) = true) ↔
      edgeFirst (specBytes vl) = true := by
  cases vl with
  | nil => simp [h, atVal, edgeFirst, specBytes]
  | cons x r =>
    have hx : first.val = x.val := by rw [h]; rfl
    have hlt : first.val < 256 := by rw [hx]; scalar_tac
    simp only [hlt, true_and, cast_byte first x hx, edgeFirst, specBytes, List.map_cons]

theorem last_iff (vl : Slice U8) (last : U16)
    (h : last.val = atVal vl.val (core.num.Usize.wrapping_sub (Slice.len vl) 1#usize).val) :
    (last.val < 256 ∧ isWsp (specByte (UScalar.cast .U8 last)) = true) ↔
      edgeLast (specBytes vl.val) = true := by
  have hlen : (Slice.len vl).val = vl.val.length := Slice.len_val vl
  cases hv : vl.val with
  | nil =>
    rw [hv, atVal_ge _ _ (by simp)] at h
    simp [h, edgeLast, specBytes]
  | cons x r =>
    have hw : (core.num.Usize.wrapping_sub (Slice.len vl) 1#usize).val = r.length := by
      rw [wsub_val _ _ (by
        have : (1#usize : Usize).val = 1 := rfl
        rw [this, hlen, hv]
        simp), hlen, hv]
      simp
    rw [hw, hv, atVal_lt _ _ (by simp)] at h
    have hlast : (x :: r)[r.length]'(by simp) = (x :: r).getLast (List.cons_ne_nil x r) := by
      rw [List.getLast_eq_getElem]
      simp
    rw [hlast] at h
    have hlt : last.val < 256 := by rw [h]; scalar_tac
    have hL : (specBytes (x :: r)).getLast? =
        some (specByte ((x :: r).getLast (List.cons_ne_nil x r))) := by
      simp only [specBytes, List.getLast?_map, List.getLast?_eq_some_getLast (List.cons_ne_nil x r),
        Option.map_some]
    simp only [hlt, true_and, cast_byte last _ h, edgeLast, hL]

theorem close_iff (nm : Slice U8) :
    lowerBytes (sb nm) = sb (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8,
      101#u8])) ↔ ciEq (sb nm) (str "close") = true := by
  have hc : sb (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8,
      101#u8])) = lowerBytes (str "close") := by decide
  rw [hc]
  simp [ciEq]

/-- Whether the encoder takes a field: one a sender can write a line for
(`sendFieldB`), not named "close" (RFC 9112 9.6), and in a trailer section
not a field that is only a header (RFC 9110 6.5.1). -/
def fieldOk (trailer : Bool) (f : Field) : Bool :=
  sendFieldB f && !ciEq f.name (str "close") && !(trailer && headerOnlyField f.name)

#print axioms value_iff
#print axioms token_iff
#print axioms clean_iff
#print axioms first_iff
#print axioms last_iff
#print axioms close_iff

theorem cond_head_iff (nm vl : Slice U8) (first last : U16)
    (hf : first.val = atVal vl.val 0)
    (hl : last.val = atVal vl.val (core.num.Usize.wrapping_sub (Slice.len vl) 1#usize).val) :
    ((((nm.val = [] ∨ ¬ cnt (fun b => isTchar (specByte b)) nm.val = nm.val.length) ∨
        ¬ cnt (fun b => fieldByte (specByte b)) vl.val = vl.val.length) ∨
        (first.val < 256 ∧ isWsp (specByte (UScalar.cast .U8 first)) = true ∨
          last.val < 256 ∧ isWsp (specByte (UScalar.cast .U8 last)) = true)) ∨
      lowerBytes (sb nm) = sb (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8,
        101#u8]))) ↔ fieldOk false ⟨sb nm, sb vl⟩ = false := by
  rw [token_iff _ _ rfl, clean_iff _ _ (by rw [List.drop_zero]), first_iff _ _ hf, last_iff _ _ hl, close_iff]
  simp only [fieldOk, sendFieldB, value_iff, sb, Bool.false_and, Bool.not_false, Bool.and_true]
  generalize tokenB (specBytes nm.val) = a
  generalize (specBytes vl.val).all fieldByte = b
  generalize edgeFirst (specBytes vl.val) = c
  generalize edgeLast (specBytes vl.val) = d
  generalize ciEq (specBytes nm.val) (str "close") = k
  cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> simp

theorem cond_trailer_iff (nm vl : Slice U8) (first last : U16)
    (hf : first.val = atVal vl.val 0)
    (hl : last.val = atVal vl.val (core.num.Usize.wrapping_sub (Slice.len vl) 1#usize).val) :
    (((((nm.val = [] ∨ ¬ cnt (fun b => isTchar (specByte b)) nm.val = nm.val.length) ∨
        ¬ cnt (fun b => fieldByte (specByte b)) vl.val = vl.val.length) ∨
        (first.val < 256 ∧ isWsp (specByte (UScalar.cast .U8 first)) = true ∨
          last.val < 256 ∧ isWsp (specByte (UScalar.cast .U8 last)) = true)) ∨
      lowerBytes (sb nm) = sb (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8,
        101#u8]))) ∨ headerOnlyField (sb nm) = true) ↔ fieldOk true ⟨sb nm, sb vl⟩ = false := by
  rw [token_iff _ _ rfl, clean_iff _ _ (by rw [List.drop_zero]), first_iff _ _ hf, last_iff _ _ hl, close_iff]
  simp only [fieldOk, sendFieldB, value_iff, sb, Bool.true_and]
  generalize tokenB (specBytes nm.val) = a
  generalize (specBytes vl.val).all fieldByte = b
  generalize edgeFirst (specBytes vl.val) = c
  generalize edgeLast (specBytes vl.val) = d
  generalize ciEq (specBytes nm.val) (str "close") = k
  generalize headerOnlyField (specBytes nm.val) = h
  cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> cases h <;> simp

/-- `set_row` at a row that exists. -/
theorem set_row_spec (rows : Slice http1.lines.Row) (i : Usize) (row : http1.lines.Row)
    (_h : i.val < rows.val.length) :
    ∃ s, http1.lines.set_row rows i row = ok s ∧ s.val = rows.val.set i.val row :=
  Http1BridgeLines.set_row_spec rows i row

/-- The line `field` writes is the reference's `fieldLineOf`. -/
theorem field_line (nm vl : Slice U8) :
    specBytes (nm.val ++ [58#u8, 32#u8] ++ vl.val) = fieldLineOf ⟨sb nm, sb vl⟩ := by
  simp only [specBytes, List.map_append, fieldLineOf, sb, List.map_cons, List.map_nil]
  rfl

/-- Whether a trailer line `L`, written after the `filled` octets so far, keeps
the line and the trailer section within the encoder's own limits, as
`Encoder::within` measures them: the line without its CRLF, and the section
from after the last chunk's three octets to the line's CRLF. -/
def withinOk (e : http1.encoder.Encoder K LINES) (L : List U8) : Bool :=
  decide (L.length ≤ e.limits.max_field_line.val) &&
    decide (e.filled.val + L.length + 2 - 3 ≤ e.limits.max_trailer.val)

/-- `Encoder::within`. -/
theorem within_spec (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (start end_ next : Usize) :
    http1.encoder.Encoder.within inst e start end_ next =
      ok (decide ((core.num.Usize.wrapping_sub end_ start).val ≤ e.limits.max_field_line.val) &&
        decide ((core.num.Usize.wrapping_sub next 3#usize).val ≤ e.limits.max_trailer.val)) := by
  unfold http1.encoder.Encoder.within
  simp [lift]

/-- `Encoder::line_within`. -/
theorem line_within_spec (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (start end_ : Usize) :
    http1.encoder.Encoder.line_within inst e start end_ =
      ok (decide ((core.num.Usize.wrapping_sub end_ start).val ≤ e.limits.max_field_line.val)) := by
  unfold http1.encoder.Encoder.line_within
  simp [lift]

/-- `field` in a head (`trailer = false`) or a trailer section
(`trailer = true`). Refused as invalid, the encoder unchanged, unless
`fieldOk trailer` holds of the field; refused for room, the encoder
unchanged, when the table of field lines is full or the line `L` and CRLF do
not fit after the octets written so far. Otherwise `L ++ CRLF` is written
there, `L` is the reference's `fieldLineOf` of the field, and the line is
recorded as the next row. -/
theorem field_spec (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (trailer : Bool)
    (hst : (e.state = .Head ∧ trailer = false) ∨ (e.state = .Trailers ∧ trailer = true))
    (out nm vl : Slice U8) :
    ∃ L r e' o, http1.encoder.Encoder.field inst e out nm vl = ok (r, e', o) ∧
      L = nm.val ++ [58#u8, 32#u8] ++ vl.val ∧
      specBytes L = fieldLineOf ⟨sb nm, sb vl⟩ ∧
      (fieldOk trailer ⟨sb nm, sb vl⟩ = false → r = .Err .Invalid ∧ e' = e ∧ o = out) ∧
      (fieldOk trailer ⟨sb nm, sb vl⟩ = true → LINES.val ≤ e.count.val →
        r = .Err .Room ∧ e' = e ∧ o = out) ∧
      (fieldOk trailer ⟨sb nm, sb vl⟩ = true → e.count.val < LINES.val →
        out.val.length < e.filled.val + L.length + 2 → r = .Err .Room ∧ e' = e) ∧
      (fieldOk trailer ⟨sb nm, sb vl⟩ = true → e.count.val < LINES.val →
        e.filled.val + L.length + 2 ≤ out.val.length → 4294967295 < e.filled.val + L.length + 2 →
        r = .Err .Room ∧ e' = e) ∧
      (fieldOk trailer ⟨sb nm, sb vl⟩ = true → e.count.val < LINES.val →
        e.filled.val + L.length + 2 ≤ out.val.length → e.filled.val + L.length + 2 ≤ 4294967295 →
        trailer = true → withinOk e L = false → r = .Err .Invalid ∧ e' = e) ∧
      (fieldOk trailer ⟨sb nm, sb vl⟩ = true → e.count.val < LINES.val →
        e.filled.val + L.length + 2 ≤ out.val.length → e.filled.val + L.length + 2 ≤ 4294967295 →
        trailer = false → e.limits.max_field_line.val < L.length → r = .Err .Invalid ∧ e' = e) ∧
      (fieldOk trailer ⟨sb nm, sb vl⟩ = true → e.count.val < LINES.val →
        e.filled.val + L.length + 2 ≤ out.val.length → e.filled.val + L.length + 2 ≤ 4294967295 →
        (trailer = true → withinOk e L = true) →
        (trailer = false → L.length ≤ e.limits.max_field_line.val) →
        ∃ (we w : Usize) (rows : Std.Array http1.lines.Row LINES),
          we.val = e.filled.val + L.length ∧ w.val = we.val + 2 ∧ r = .Ok () ∧
          o.val = overwrite out.val e.filled.val (L ++ [13#u8, 10#u8]) ∧
          rows.val = e.rows.val.set e.count.val
            { http1.lines.Row.EMPTY with
              start := UScalar.cast .U32 e.filled, «end» := UScalar.cast .U32 we,
              name_end := UScalar.cast .U32 (core.num.Usize.wrapping_add e.filled (Slice.len nm)),
              value_start := UScalar.cast .U32 (core.num.Usize.wrapping_sub we (Slice.len vl)),
              value_end := UScalar.cast .U32 we, clean := true,
              known := Http1Bridge.Field.knownRef (sb nm) } ∧
          e' = { e with
            filled := w, count := core.num.Usize.wrapping_add e.count 1#usize, rows := rows }) := by
  have hi :=
    all_spec ascii.Token.Insts.Fictionet_codecAsciiClass _ Http1ChunkLine.token_spec nm
  have hi2 :=
    all_spec http1.class.FieldByte.Insts.Fictionet_codecAsciiClass _ FieldByte_has vl
  obtain ⟨first, hfirst, hfirstv⟩ := at_spec vl 0#usize
  obtain ⟨last, hlast, hlastv⟩ :=
    at_spec vl (core.num.Usize.wrapping_sub (Slice.len vl) 1#usize)
  let L := nm.val ++ [58#u8, 32#u8] ++ vl.val
  have hLl : L.length = nm.val.length + 2 + vl.val.length := by
    simp only [L, List.length_append, List.length_cons, List.length_nil]
  rcases hst with ⟨hst, rfl⟩ | ⟨hst, rfl⟩
  · have hcond := cond_head_iff nm vl first last hfirstv hlastv
    by_cases hok : fieldOk false ⟨sb nm, sb vl⟩ = true
    swap
    · have hc := hcond.mpr (by simpa using hok)
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Invalid, e, out) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hc]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun h => absurd h hok, fun h => absurd h hok, fun h => absurd h hok,
        fun h => absurd h hok,
        fun h => absurd h hok, fun h => absurd h hok⟩
    have hnc := mt hcond.mp (by simp [hok])
    have hbad : ∀ h : fieldOk false ⟨sb nm, sb vl⟩ = false, False := fun h => by
      rw [hok] at h
      cases h
    by_cases hcnt : LINES.val ≤ e.count.val
    · have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, out) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => absurd hcnt (by omega),
        fun _ h => absurd hcnt (by omega), fun _ h => absurd hcnt (by omega), fun _ h => absurd hcnt (by omega),
        fun _ h => absurd hcnt (by omega)⟩
    -- the name
    obtain ⟨o1, s1, hw1, hs1, hf1, hn1⟩ := write_at out e.filled nm
    have hl1 : s1.val.length = out.val.length := by rw [hs1]; exact overwrite_length _ _ _
    by_cases h1 : e.filled.val + nm.val.length ≤ out.val.length
    swap
    · rw [hn1 (by omega)] at hw1
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, s1) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
    obtain ⟨w1, rfl, hw1v⟩ := hf1 h1
    -- ": "
    let c2 : Slice U8 := Array.to_slice (Array.make 2#usize [58#u8, 32#u8])
    have hc2 : c2.val = [58#u8, 32#u8] := rfl
    obtain ⟨o2, s2, hw2, hs2, hf2, hn2⟩ := write_at s1 w1 c2
    have hl2 : s2.val.length = out.val.length := by rw [hs2, overwrite_length, hl1]
    by_cases h2 : e.filled.val + nm.val.length + 2 ≤ out.val.length
    swap
    · rw [hn2 (by rw [hl1, hw1v, hc2]; simp only [List.length_cons, List.length_nil]; omega)] at hw2
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, s2) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, c2]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
    obtain ⟨w2, rfl, hw2v⟩ :=
      hf2 (by rw [hl1, hw1v, hc2]; simp only [List.length_cons, List.length_nil]; omega)
    rw [hw1v, hc2] at hw2v
    simp only [List.length_cons, List.length_nil] at hw2v
    -- the value
    obtain ⟨o3, s3, hw3, hs3, hf3, hn3⟩ := write_at s2 w2 vl
    have hl3 : s3.val.length = out.val.length := by rw [hs3, overwrite_length, hl2]
    by_cases h3 : e.filled.val + L.length ≤ out.val.length
    swap
    · rw [hn3 (by rw [hl2, hw2v]; omega)] at hw3
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, s3) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, hw3, c2]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
    obtain ⟨w3, rfl, hw3v⟩ := hf3 (by rw [hl2, hw2v]; omega)
    rw [hw2v] at hw3v
    -- CRLF
    have hcr : (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])).val = [13#u8, 10#u8] := rfl
    obtain ⟨o4, s4, hw4, hs4, hf4, hn4⟩ :=
      write_at s3 w3 (Array.to_slice (Array.make 2#usize [13#u8, 10#u8]))
    by_cases h4 : e.filled.val + L.length + 2 ≤ out.val.length
    swap
    · rw [hn4 (by rw [hl3, hw3v, hcr]; simp only [List.length_cons, List.length_nil]; omega)] at hw4
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, s4) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, hw3, hw4, c2]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
    obtain ⟨w4, rfl, hw4v⟩ :=
      hf4 (by rw [hl3, hw3v, hcr]; simp only [List.length_cons, List.length_nil]; omega)
    -- a row records positions in 32 bits
    have h4v : w4.val = e.filled.val + L.length + 2 := by
      rw [hw4v, hcr, hw3v]; simp only [hLl, List.length_cons, List.length_nil]; omega
    by_cases hbig : 4294967295 < e.filled.val + L.length + 2
    · have hgt : ¬ w4.val ≤ 4294967295 := by rw [h4v]; omega
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, s4) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, hw3, hw4, c2, hgt]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ h => absurd h (by omega), fun _ _ _ _ => ⟨rfl, rfl⟩,
        fun _ _ _ h => absurd h (by omega),
        fun _ _ _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega)⟩
    have hngt : w4.val ≤ 4294967295 := by rw [h4v]; omega
    have hwlh : (core.num.Usize.wrapping_sub w3 e.filled).val = L.length := by
      rw [Http1Bridge.wsub_val _ _ (by rw [hw3v]; omega), hw3v]
      simp only [hLl]
      omega
    have hlwe : http1.encoder.Encoder.line_within inst e e.filled w3 =
        ok (decide (L.length ≤ e.limits.max_field_line.val)) := by
      rw [line_within_spec, hwlh]
    have hngt' : ¬ 4294967295 < w4.val := by omega
    by_cases hline : L.length ≤ e.limits.max_field_line.val
    swap
    · have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Invalid, e, s4) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, hw3, hw4, c2, hngt',
          hlwe, within_spec, hline]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ h => absurd h (by omega),
        fun _ _ _ h => absurd h (by omega), fun _ _ _ _ h => absurd h (by simp),
        fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ h => absurd (h rfl) hline⟩
    -- the row
    obtain ⟨s5, hset, hs5⟩ := set_row_spec (Array.to_slice e.rows) e.count
      { http1.lines.Row.EMPTY with
        start := UScalar.cast .U32 e.filled, «end» := UScalar.cast .U32 w3,
        name_end := UScalar.cast .U32 (core.num.Usize.wrapping_add e.filled (Slice.len nm)),
        value_start := UScalar.cast .U32 (core.num.Usize.wrapping_sub w3 (Slice.len vl)),
        value_end := UScalar.cast .U32 w3, clean := true,
        known := Http1Bridge.Field.knownRef (sb nm) }
      (by rw [to_slice_val, array_length]; omega)
    have hrun : http1.encoder.Encoder.field inst e out nm vl =
        ok (.Ok (), { e with
          filled := w4, count := core.num.Usize.wrapping_add e.count 1#usize,
          rows := Std.Array.from_slice e.rows s5 }, s4) := by
      unfold http1.encoder.Encoder.field; simp only [refuse_eq]
      simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
        core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, hw3, hw4, c2,
        Std.Array.to_slice_mut, hset, Http1Bridge.Field.known_name_spec, within_spec, hngt,
        hlwe, hline]
    refine ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
      fun _ h => absurd h hcnt, fun _ _ h => absurd h (by omega),
      fun _ _ _ h => absurd h (by omega), fun _ _ _ _ h => absurd h (by simp),
      fun _ _ _ _ _ h => absurd h (by omega),
      fun _ _ _ _ _ _ => ⟨w3, w4, Std.Array.from_slice e.rows s5, ?_, ?_, rfl, ?_, ?_, rfl⟩⟩
    · rw [hw3v]
      simp only [L, List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hw4v, hcr]
      rfl
    · have k1 := overwrite_append out.val e.filled.val nm.val c2.val
        (by rw [hc2]; simp only [List.length_cons, List.length_nil]; omega)
      have k2 := overwrite_append out.val e.filled.val (nm.val ++ c2.val) vl.val
        (by rw [hc2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      have k3 := overwrite_append out.val e.filled.val (nm.val ++ c2.val ++ vl.val) [13#u8, 10#u8]
        (by rw [hc2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [hs4, hs3, hs2, hs1, hcr]
      rw [show w1.val = e.filled.val + nm.val.length from hw1v, k1]
      rw [show w2.val = e.filled.val + (nm.val ++ c2.val).length by
        rw [hw2v, hc2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega, k2]
      rw [show w3.val = e.filled.val + (nm.val ++ c2.val ++ vl.val).length by
        rw [hw3v, hc2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega, k3]
      rfl
    · rw [Std.Array.from_slice_val _ _ (by rw [hs5]; simp), hs5,
        to_slice_val]
  · have hcond := cond_trailer_iff nm vl first last hfirstv hlastv
    by_cases hok : fieldOk true ⟨sb nm, sb vl⟩ = true
    swap
    · have hc := hcond.mpr (by simpa using hok)
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Invalid, e, out) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hc]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun h => absurd h hok, fun h => absurd h hok, fun h => absurd h hok,
        fun h => absurd h hok,
        fun h => absurd h hok, fun h => absurd h hok⟩
    have hnc := mt hcond.mp (by simp [hok])
    have hbad : ∀ h : fieldOk true ⟨sb nm, sb vl⟩ = false, False := fun h => by
      rw [hok] at h
      cases h
    by_cases hcnt : LINES.val ≤ e.count.val
    · have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, out) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h => absurd hcnt (by omega),
        fun _ h => absurd hcnt (by omega), fun _ h => absurd hcnt (by omega), fun _ h => absurd hcnt (by omega),
        fun _ h => absurd hcnt (by omega)⟩
    -- the name
    obtain ⟨o1, s1, hw1, hs1, hf1, hn1⟩ := write_at out e.filled nm
    have hl1 : s1.val.length = out.val.length := by rw [hs1]; exact overwrite_length _ _ _
    by_cases h1 : e.filled.val + nm.val.length ≤ out.val.length
    swap
    · rw [hn1 (by omega)] at hw1
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, s1) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
    obtain ⟨w1, rfl, hw1v⟩ := hf1 h1
    -- ": "
    let c2 : Slice U8 := Array.to_slice (Array.make 2#usize [58#u8, 32#u8])
    have hc2 : c2.val = [58#u8, 32#u8] := rfl
    obtain ⟨o2, s2, hw2, hs2, hf2, hn2⟩ := write_at s1 w1 c2
    have hl2 : s2.val.length = out.val.length := by rw [hs2, overwrite_length, hl1]
    by_cases h2 : e.filled.val + nm.val.length + 2 ≤ out.val.length
    swap
    · rw [hn2 (by rw [hl1, hw1v, hc2]; simp only [List.length_cons, List.length_nil]; omega)] at hw2
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, s2) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, c2]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
    obtain ⟨w2, rfl, hw2v⟩ :=
      hf2 (by rw [hl1, hw1v, hc2]; simp only [List.length_cons, List.length_nil]; omega)
    rw [hw1v, hc2] at hw2v
    simp only [List.length_cons, List.length_nil] at hw2v
    -- the value
    obtain ⟨o3, s3, hw3, hs3, hf3, hn3⟩ := write_at s2 w2 vl
    have hl3 : s3.val.length = out.val.length := by rw [hs3, overwrite_length, hl2]
    by_cases h3 : e.filled.val + L.length ≤ out.val.length
    swap
    · rw [hn3 (by rw [hl2, hw2v]; omega)] at hw3
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, s3) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, hw3, c2]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
    obtain ⟨w3, rfl, hw3v⟩ := hf3 (by rw [hl2, hw2v]; omega)
    rw [hw2v] at hw3v
    -- CRLF
    have hcr : (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])).val = [13#u8, 10#u8] := rfl
    obtain ⟨o4, s4, hw4, hs4, hf4, hn4⟩ :=
      write_at s3 w3 (Array.to_slice (Array.make 2#usize [13#u8, 10#u8]))
    by_cases h4 : e.filled.val + L.length + 2 ≤ out.val.length
    swap
    · rw [hn4 (by rw [hl3, hw3v, hcr]; simp only [List.length_cons, List.length_nil]; omega)] at hw4
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, s4) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, hw3, hw4, c2]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega),
        fun _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
    obtain ⟨w4, rfl, hw4v⟩ :=
      hf4 (by rw [hl3, hw3v, hcr]; simp only [List.length_cons, List.length_nil]; omega)
    -- a row records positions in 32 bits
    have h4v : w4.val = e.filled.val + L.length + 2 := by
      rw [hw4v, hcr, hw3v]; simp only [hLl, List.length_cons, List.length_nil]; omega
    by_cases hbig : 4294967295 < e.filled.val + L.length + 2
    · have hgt : ¬ w4.val ≤ 4294967295 := by rw [h4v]; omega
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Room, e, s4) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, hw3, hw4, c2, hgt]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ h => absurd h (by omega), fun _ _ _ _ => ⟨rfl, rfl⟩,
        fun _ _ _ h => absurd h (by omega),
        fun _ _ _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega)⟩
    have hngt : w4.val ≤ 4294967295 := by rw [h4v]; omega
    -- the row
    obtain ⟨s5, hset, hs5⟩ := set_row_spec (Array.to_slice e.rows) e.count
      { http1.lines.Row.EMPTY with
        start := UScalar.cast .U32 e.filled, «end» := UScalar.cast .U32 w3,
        name_end := UScalar.cast .U32 (core.num.Usize.wrapping_add e.filled (Slice.len nm)),
        value_start := UScalar.cast .U32 (core.num.Usize.wrapping_sub w3 (Slice.len vl)),
        value_end := UScalar.cast .U32 w3, clean := true,
        known := Http1Bridge.Field.knownRef (sb nm) }
      (by rw [to_slice_val, array_length]; omega)
    -- the encoder's own limits (RFC 9110 2.3)
    have hLl2 : 2 ≤ L.length := by simp only [hLl]; omega
    have hwl : (core.num.Usize.wrapping_sub w3 e.filled).val = L.length := by
      rw [Http1Bridge.wsub_val _ _ (by rw [hw3v]; omega), hw3v]
      simp only [hLl]
      omega
    have hws : (core.num.Usize.wrapping_sub w4 3#usize).val =
        e.filled.val + L.length + 2 - 3 := by
      have h4v : w4.val = e.filled.val + L.length + 2 := by
        rw [hw4v, hcr, hw3v]; simp only [hLl, List.length_cons, List.length_nil]; omega
      rw [Http1Bridge.wsub_val _ _ (by rw [h4v]; simp; omega), h4v]
      rfl
    have hb6 : (decide ((core.num.Usize.wrapping_sub w3 e.filled).val ≤
        e.limits.max_field_line.val) &&
        decide ((core.num.Usize.wrapping_sub w4 3#usize).val ≤ e.limits.max_trailer.val)) =
        withinOk e L := by
      rw [hwl, hws]
      rfl
    have hwv : ∀ e2 : http1.encoder.Encoder K LINES, e2.limits = e.limits →
        http1.encoder.Encoder.within inst e2 e.filled w3 w4 = ok (withinOk e L) := by
      intro e2 he2
      rw [within_spec, he2]
      exact congrArg ok hb6
    have hlw : ∀ e2 : http1.encoder.Encoder K LINES, e2.limits = e.limits →
        http1.encoder.Encoder.line_within inst e2 e.filled w3 =
          ok (decide (L.length ≤ e.limits.max_field_line.val)) := by
      intro e2 he2
      rw [line_within_spec, he2, hwl]
    by_cases hwin : withinOk e L = true
    swap
    · have hwin' : withinOk e L = false := by simpa using hwin
      have hrun : http1.encoder.Encoder.field inst e out nm vl = ok (.Err .Invalid, e, s4) := by
        unfold http1.encoder.Encoder.field; simp only [refuse_eq]
        simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
          core.slice.Slice.is_empty, eta_state e hst, hnc, hcnt, hw1, hw2, hw3, hw4, c2,
          hwv, hwin', hngt, hlw]
      exact ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
        fun _ h => absurd h hcnt, fun _ _ h => absurd h (by omega),
        fun _ _ _ h => absurd h (by omega), fun _ _ _ _ _ _ => ⟨rfl, rfl⟩,
        fun _ _ _ _ h => absurd h (by simp),
        fun _ _ _ _ h _ => absurd (h rfl) hwin⟩
    have hlt : L.length ≤ e.limits.max_field_line.val := by
      unfold withinOk at hwin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      exact hwin.1
    have hrun : http1.encoder.Encoder.field inst e out nm vl =
        ok (.Ok (), { e with
          filled := w4, count := core.num.Usize.wrapping_add e.count 1#usize,
          rows := Std.Array.from_slice e.rows s5 }, s4) := by
      unfold http1.encoder.Encoder.field; simp only [refuse_eq]
      simp [hst, hi, hi2, hfirst, hlast, is_ws_spec, same_spec, header_only_spec, lift,
        core.slice.Slice.is_empty, hnc, hcnt, hw1, hw2, hw3, hw4, c2,
        Std.Array.to_slice_mut, hset, Http1Bridge.Field.known_name_spec, hwv, hwin, hngt,
        hlw, hlt]
    refine ⟨L, _, _, _, hrun, rfl, field_line nm vl, fun h => (hbad h).elim,
      fun _ h => absurd h hcnt, fun _ _ h => absurd h (by omega),
      fun _ _ _ h => absurd h (by omega), fun _ _ _ _ _ h => absurd h (by simp [hwin]),
      fun _ _ _ _ h => absurd h (by simp),
      fun _ _ _ _ _ _ => ⟨w3, w4, Std.Array.from_slice e.rows s5, ?_, ?_, rfl, ?_, ?_, rfl⟩⟩
    · rw [hw3v]
      simp only [L, List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hw4v, hcr]
      rfl
    · have k1 := overwrite_append out.val e.filled.val nm.val c2.val
        (by rw [hc2]; simp only [List.length_cons, List.length_nil]; omega)
      have k2 := overwrite_append out.val e.filled.val (nm.val ++ c2.val) vl.val
        (by rw [hc2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      have k3 := overwrite_append out.val e.filled.val (nm.val ++ c2.val ++ vl.val) [13#u8, 10#u8]
        (by rw [hc2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [hs4, hs3, hs2, hs1, hcr]
      rw [show w1.val = e.filled.val + nm.val.length from hw1v, k1]
      rw [show w2.val = e.filled.val + (nm.val ++ c2.val).length by
        rw [hw2v, hc2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega, k2]
      rw [show w3.val = e.filled.val + (nm.val ++ c2.val ++ vl.val).length by
        rw [hw3v, hc2]; simp only [List.length_append, List.length_cons, List.length_nil]; omega, k3]
      rfl
    · rw [Std.Array.from_slice_val _ _ (by rw [hs5]; simp), hs5,
        to_slice_val]

#print axioms cond_head_iff
#print axioms cond_trailer_iff
#print axioms set_row_spec
#print axioms field_line
#print axioms line_within_spec
#print axioms field_spec

theorem field_ok_state (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {out nm vl o : Slice U8}
    (h : http1.encoder.Encoder.field inst e out nm vl = ok (.Ok (), e', o)) :
    e.state = .Head ∨ e.state = .Trailers := by
  cases hs : e.state
  case Head => exact Or.inl rfl
  case Trailers => exact Or.inr rfl
  all_goals
    unfold http1.encoder.Encoder.field at h
    simp [hs, refuse_eq] at h

end Http1Bridge.Encoder

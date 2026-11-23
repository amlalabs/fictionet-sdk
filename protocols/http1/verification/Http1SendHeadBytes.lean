import Http1RfcSendFull
import Http1RfcEncode

/-! # The octets of a head the encoder sends (RFC 9112 2.1, 3, 4, 5)

A head written with `request_line` or `status_line`, then field lines with
`field`, then `head`: the octets `head` gives to send are the start-line, CRLF,
each field line as a sender writes it (`fieldLineOf`, then CRLF), and the empty
line. For a response the start-line is the spec's rendering of the
status-line (`StatusLine.render`), which is valid.

* `fields_bytes`: the field lines, one after another.
* `head_ok_bytes`: what `head` adds, the empty line.
* `response_head_bytes`: the whole response head. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc.SendHeadBytes

open Http1Rfc.SendHead (Written written_field head_ok_inv status_line_ok_inv)
open Http1Rfc.SendBody (bind_ok_iff)

variable {K : Type} {LINES : Usize}

/-- The field a call of `field` with `nm` and `vl` writes. -/
abbrev fieldOf (f : http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × Slice U8) : Field :=
  ⟨specBytes f.2.2.1.val, specBytes f.2.2.2.val⟩

theorem foldr_lines (ls : List Bytes) (t : Bytes) :
    ls.foldr (fun l acc => l ++ CRLF ++ acc) t = joinLines ls ++ t := by
  induction ls with
  | nil => simp [joinLines]
  | cons a ls ih =>
    rw [List.foldr_cons, ih]
    simp only [joinLines, List.foldr_cons, List.append_assoc]

theorem joinLines_snoc (ls : List Bytes) (l : Bytes) :
    joinLines (ls ++ [l]) = joinLines ls ++ (l ++ CRLF) := by
  unfold joinLines
  rw [List.foldr_append, foldr_lines]
  simp [joinLines]

theorem specBytes_append (a b : List U8) : specBytes (a ++ b) = specBytes a ++ specBytes b := by
  simp [specBytes]

/-- The octets before a position, then the ones from it to a later one. -/
theorem take_split (l : List U8) (a b : Nat) (h : a ≤ b) :
    l.take b = l.take a ++ (l.take b).drop a := by
  conv_lhs => rw [← List.take_append_drop a (l.take b)]
  rw [List.take_take, Nat.min_eq_left h]

/-- One field line taken by `field` in a head: the octets before are kept, and
the line as a sender writes it and CRLF follow. -/
theorem field_bytes (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {out o nm vl : Slice U8} {fs : List Field} (hw : Written e out fs)
    (h : http1.encoder.Encoder.field inst e out nm vl = ok (.Ok (), e', o)) :
    Written e' o (fs ++ [⟨specBytes nm.val, specBytes vl.val⟩]) ∧ e'.limits = e.limits ∧
      specBytes (o.val.take e'.filled.val) =
        specBytes (out.val.take e.filled.val) ++
          (Ref.fieldLineOf ⟨specBytes nm.val, specBytes vl.val⟩ ++ CRLF) := by
  obtain ⟨hw', hlim⟩ := written_field inst hw h
  refine ⟨hw', hlim, ?_⟩
  obtain ⟨hle, -, hpre, line, hline, hspare, -⟩ :=
    field_encode inst e (Or.inl hw.st) out nm vl e' o h
  have hl : line = Ref.fieldLineOf ⟨specBytes nm.val, specBytes vl.val⟩ := hspare.1
  rw [take_split o.val e.filled.val e'.filled.val hle, specBytes_append, hpre]
  congr 1
  rw [← hl]
  exact hline

/-- The field lines written one after another, each in the room the one
before gave back: each line as a sender writes it, then CRLF, after the
octets before. -/
theorem fields_bytes (inst : http1.send.Knowledge K) :
    ∀ (fields : List (http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × Slice U8))
      (e : http1.encoder.Encoder K LINES) (out : Slice U8) (fs : List Field) (pre : Bytes),
      Written e out fs → specBytes (out.val.take e.filled.val) = pre →
      (∀ x ∈ ((e, out) :: fields.map (fun f => (f.1, f.2.1))).zip fields,
        http1.encoder.Encoder.field inst x.1.1 x.1.2 x.2.2.2.1 x.2.2.2.2 =
          ok (.Ok (), x.2.1, x.2.2.1)) →
      specBytes ((((e, out) :: fields.map (fun f => (f.1, f.2.1))).getLast
          (List.cons_ne_nil _ _)).2.val.take
          (((e, out) :: fields.map (fun f => (f.1, f.2.1))).getLast
            (List.cons_ne_nil _ _)).1.filled.val) =
        pre ++ joinLines (Ref.fieldLinesOf (fields.map fieldOf))
  | [], e, out, fs, pre, _, hp, _ => by simpa [Ref.fieldLinesOf, joinLines] using hp
  | f :: rest, e, out, fs, pre, hw, hp, hf => by
    have h1 := hf ((e, out), f) (by simp)
    obtain ⟨hw', -, hb⟩ := field_bytes inst hw h1
    have ih := fields_bytes inst rest f.1 f.2.1 _ _ hw' hb (fun x hx => by
      apply hf x
      rw [List.map_cons, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _), ih, hp]
    simp only [Ref.fieldLinesOf, List.map_cons, joinLines, List.foldr_cons, List.append_assoc]

/-- Each field line `field` took is a field-line of its field (RFC 9112 5). -/
theorem fields_lines (inst : http1.send.Knowledge K) :
    ∀ (fields : List (http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × Slice U8))
      (e : http1.encoder.Encoder K LINES) (out : Slice U8) (fs : List Field),
      Written e out fs →
      (∀ x ∈ ((e, out) :: fields.map (fun f => (f.1, f.2.1))).zip fields,
        http1.encoder.Encoder.field inst x.1.1 x.1.2 x.2.2.2.1 x.2.2.2.2 =
          ok (.Ok (), x.2.1, x.2.2.1)) →
      SendFields FieldLine (Ref.fieldLinesOf (fields.map fieldOf)) (fields.map fieldOf)
  | [], _, _, _, _, _ => .nil
  | f :: rest, e, out, fs, hw, hf => by
    have h1 := hf ((e, out), f) (by simp)
    obtain ⟨hw', -⟩ := written_field inst hw h1
    obtain ⟨-, -, -, line, -, hspare, hfl⟩ :=
      field_encode inst e (Or.inl hw.st) out f.2.2.1 f.2.2.2 f.1 f.2.1 h1
    have hl : line = Ref.fieldLineOf (fieldOf f) := hspare.1
    have ih := fields_lines inst rest f.1 f.2.1 _ hw' (fun x hx => by
      apply hf x
      rw [List.map_cons, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ hx)
    exact Each2.cons (hl ▸ hfl) ih

/-- `head`, when it takes the head: it writes the empty line after the octets
written so far and gives where it ends. -/
theorem head_ok_bytes (inst : http1.send.Knowledge K) {e eb : http1.encoder.Encoder K LINES}
    {out ob : Slice U8} {ctx : http1.send.SendContext} {kind : http1.head.BodyKind} {w : Usize}
    (h : http1.encoder.Encoder.head inst e out ctx kind = ok (.Ok w, eb, ob)) :
    ob.val.take w.val = out.val.take e.filled.val ++ [13#u8, 10#u8] ∧ w.val ≤ ob.val.length := by
  cases hs : e.state
  case Head =>
    unfold http1.encoder.Encoder.head at h
    simp [hs, lift, Std.Array.to_slice_mut] at h
    obtain ⟨⟨sec, s2⟩, -, h⟩ := bind_ok_iff.mp h
    try simp at h
    obtain ⟨s3, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨hd, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨n, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨facts, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨b1, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨k, -, h⟩ := bind_ok_iff.mp h
    split at h
    · simp [http1.encoder.Encoder.refuse] at h
    · obtain ⟨⟨ro, rs⟩, hwr, h⟩ := bind_ok_iff.mp h
      cases ro with
      | none => simp [http1.encoder.Encoder.refuse] at h
      | some en =>
        have hwt := Http1Rfc.SendBody.write_take hwr
        rcases kind with _ | _ | _ | _ | _ | n0
        rotate_left 5
        · simp at h
          split at h <;>
            · simp at h
              obtain ⟨rfl, -, rfl⟩ := h
              exact ⟨by simpa using hwt.1, hwt.2⟩
        all_goals
          simp at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨by simpa using hwt.1, hwt.2⟩
  all_goals
    unfold http1.encoder.Encoder.head at h
    simp [hs, http1.encoder.Encoder.refuse] at h

/-- `status_line` takes a line only between messages, for HTTP/1.1 or
HTTP/1.0, and for a status code from 100 to 599 (RFC 9110 6.2, 15). -/
theorem status_line_ok_args (inst : http1.send.Knowledge K) {e e1 : http1.encoder.Encoder K LINES}
    {r0 o1 : Slice U8} {v : http1.start.Version} {status : U16} {reason : Slice U8}
    (h : http1.encoder.Encoder.status_line inst e r0 v status reason = ok (.Ok (), e1, o1)) :
    e.state = .Idle ∧ (v.major.val = 1 ∧ (v.minor.val = 1 ∨ v.minor.val = 0)) ∧
      (100 ≤ status.val ∧ status.val ≤ 599) := by
  have hsv := Http1Bridge.Encoder.sendable_spec v
  cases hst : e.state
  case Idle =>
    unfold http1.encoder.Encoder.status_line at h
    simp only [hst, bind_ok, hsv] at h
    by_cases hA : (Http1Bridge.Encoder.versionOf v == http11 ||
        Http1Bridge.Encoder.versionOf v == http10) = true
    swap
    · simp [hA, http1.encoder.Encoder.refuse] at h
    by_cases hB : 100#u16 ≤ status ∧ status ≤ 599#u16
    swap
    · have hB3 : status.val < 100 ∨ 599 < status.val := by
        by_contra hn
        exact hB ⟨by scalar_tac, by scalar_tac⟩
      simp [hA, hB3, http1.encoder.Encoder.refuse] at h
    obtain ⟨h1, h2⟩ := hB
    refine ⟨rfl, ?_, by scalar_tac, by scalar_tac⟩
    simp only [Bool.or_eq_true, beq_iff_eq, Http1Bridge.Encoder.versionOf, http11, http10,
      Version.mk.injEq] at hA
    omega
  all_goals
    unfold http1.encoder.Encoder.status_line at h
    simp [hst, hsv, http1.encoder.Encoder.refuse] at h

/-- RFC 9112 4, 5, 2.1: a response head the encoder takes (`status_line`
then field lines, then `head`): the octets `head` gives to send are the spec's
status-line, CRLF, each field line as a sender writes it with CRLF, and the
empty line; the status-line is valid, and the field lines are field-lines of
the fields as written. -/
theorem response_head_bytes (inst : http1.send.Knowledge K)
    (e0 e1 : http1.encoder.Encoder K LINES) (r0 o1 : Slice U8)
    (v : http1.start.Version) (status : U16) (reason : Slice U8)
    (hstart : http1.encoder.Encoder.status_line inst e0 r0 v status reason = ok (.Ok (), e1, o1))
    (fields : List (http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × Slice U8))
    (hfields : ∀ x ∈ ((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).zip fields,
      http1.encoder.Encoder.field inst x.1.1 x.1.2 x.2.2.2.1 x.2.2.2.2 =
        ok (.Ok (), x.2.1, x.2.2.1))
    (ctx : http1.send.SendContext) (kind : http1.head.BodyKind) (w : Usize)
    (eb : http1.encoder.Encoder K LINES) (ob : Slice U8)
    (hhead : http1.encoder.Encoder.head inst
      (((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).1
      (((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).2
      ctx kind = ok (.Ok w, eb, ob)) :
    let sl : StatusLine := ⟨⟨v.major.val, v.minor.val⟩, status.val, specBytes reason.val⟩
    w.val ≤ ob.val.length ∧ sl.Valid ∧
      SendFields FieldLine (Ref.fieldLinesOf (fields.map fieldOf)) (fields.map fieldOf) ∧
      specBytes (ob.val.take w.val) =
        sl.render ++ CRLF ++ joinLines (Ref.fieldLinesOf (fields.map fieldOf)) ++ CRLF := by
  intro sl
  obtain ⟨hidle, hv, hs⟩ := status_line_ok_args inst hstart
  obtain ⟨hvalid, -, hb1⟩ :=
    status_line_encode inst e0 hidle r0 v status reason hv hs e1 o1 hstart
  have hw1 : Written e1 o1 [] := by
    obtain ⟨h1, h2, h3, -⟩ := status_line_ok_inv inst hstart
    exact ⟨h1, h2, by simp, h3, by simp, by simp, by simp, fun k hk => absurd hk (by simp)⟩
  have hfb := fields_bytes inst fields e1 o1 [] _ hw1 hb1 hfields
  obtain ⟨hwf, -⟩ := Http1Rfc.SendFull.fields_written inst fields e1 o1 [] hw1 hfields
  obtain ⟨ht, hle⟩ := head_ok_bytes inst hhead
  refine ⟨hle, hvalid, ?_, ?_⟩
  · exact fields_lines inst fields e1 o1 [] hw1 hfields
  · rw [ht, specBytes_append, hfb]
    rfl

#print axioms fields_bytes
#print axioms fields_lines
#print axioms head_ok_bytes
#print axioms response_head_bytes

end Http1Rfc.SendHeadBytes

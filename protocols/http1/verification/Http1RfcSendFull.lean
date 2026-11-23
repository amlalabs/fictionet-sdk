import Http1RfcSendHead

/-! # The body after a head the encoder sent, against RFC 9112

* `send_body_encode` (RFC 9112 6, 7.1; RFC 9110 2.3): a head written with
  `request_line` or `status_line`, field lines and `head`, then a run of body
  calls the encoder accepted, put on the wire a body that is `SendBody` of the
  head's fields as written: under a final chunked coding a chunked body of the
  content with the trailer fields as written, within the encoder's own limits
  (`chunked_send_encode`); otherwise the content itself, with no trailer
  fields. The head is a request's, or one with a body (RFC 9112 6.3 items 1
  and 2 frame a response with none); a chunked body ends with the message. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc.SendFull

open Http1Rfc.SendBody (Step BodyStep Runs lastOf lastOf_getLast runs_of trailerOf
  flatMap_trailerOf content_ok_inv content_end_ok_inv last_chunk_ok_inv field_ok_state finish_ok_inv)
open Http1Rfc.SendHead (Written written_field kindState head_te framesBody
  status_line_ok_inv request_line_ok_inv)

variable {K : Type} {LINES : Usize}

/-! ## A body not chunked -/

/-- Outside a chunked body: what went out is the content, and no trailer
field was written. -/
def Plain (e : http1.encoder.Encoder K LINES) (body content : Bytes) (trailers : List Field) :
    Prop :=
  (e.state = .Idle ∨ (∃ n, e.state = .Length n) ∨ e.state = .UntilClose) ∧ body = content ∧
    trailers = []

theorem plain_step (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (body content : Bytes) (trailers : List Field) (s : Step K LINES)
    (hp : Plain e body content trailers) (hs : BodyStep inst e s) :
    Plain s.1 (body ++ specBytes s.2.2.2.1) (content ++ specBytes s.2.2.2.2.1)
      (trailers ++ trailerOf s.2.2.2.2.2) := by
  obtain ⟨e', out, o, p, d, t⟩ := s
  unfold BodyStep at hs
  dsimp only at hs ⊢
  obtain ⟨hst, hB, hT⟩ := hp
  have hnot : ∀ x, e.state = x → x ≠ .Idle → (∀ n, x ≠ .Length n) → x ≠ .UntilClose → False := by
    intro x hx h1 h2 h3
    rw [hx] at hst
    rcases hst with h | ⟨n, h⟩ | h
    · exact h1 h
    · exact h2 n h
    · exact h3 h
  rcases hs with ⟨len, w, hc, hd, hpc, ht⟩ | ⟨w, hc, hpc, hd, ht⟩ | ⟨hc, hpc, hd, ht⟩ |
    ⟨nm, vl, hc, hpc, hd, ht⟩ | ⟨w, hc, hpc, hd, ht⟩
  · obtain ⟨-, -, hk⟩ := content_ok_inv inst hc
    rcases hk with ⟨n, -, hw0, rfl, m, hm⟩ | ⟨hs', -⟩ | ⟨-, hw0, rfl, hu⟩
    · refine ⟨Or.inr (Or.inl ⟨m, hm⟩), ?_, ?_⟩
      · rw [hB, hpc, show w.val = 0 from hw0]
        simp [specBytes]
      · rw [hT, ht]
        rfl
    · exact (hnot _ hs' (by simp) (by simp) (by simp)).elim
    · refine ⟨Or.inr (Or.inr hu), ?_, ?_⟩
      · rw [hB, hpc, show w.val = 0 from hw0]
        simp [specBytes]
      · rw [hT, ht]
        rfl
  · rcases content_end_ok_inv inst hc with ⟨-, hw0, rfl, rfl⟩ | ⟨hs', -⟩
    · refine ⟨hst, ?_, ?_⟩
      · rw [hB, hpc, hd, show w.val = 0 from hw0]
        simp [specBytes]
      · rw [hT, ht]
        rfl
    · exact (hnot _ hs' (by simp) (by simp) (by simp)).elim
  · exact (hnot _ (last_chunk_ok_inv inst hc).1 (by simp) (by simp) (by simp)).elim
  · rcases field_ok_state inst hc with hs' | hs'
    · exact (hnot _ hs' (by simp) (by simp) (by simp)).elim
    · exact (hnot _ hs' (by simp) (by simp) (by simp)).elim
  · obtain ⟨-, hidle, hk⟩ := finish_ok_inv inst hc
    rcases hk with ⟨-, hw0, rfl⟩ | ⟨hs', -⟩ | ⟨hs', -⟩
    · refine ⟨Or.inl hidle, ?_, ?_⟩
      · rw [hB, hpc, hd, show w.val = 0 from hw0]
        simp [specBytes]
      · rw [hT, ht]
        rfl
    · exact (hnot _ hs' (by simp) (by simp) (by simp)).elim
    · exact (hnot _ hs' (by simp) (by simp) (by simp)).elim

theorem plain_runs (inst : http1.send.Knowledge K) :
    ∀ (run : List (Step K LINES)) (e : http1.encoder.Encoder K LINES) (room : Slice U8)
      (body content : Bytes) (trailers : List Field),
      Plain e body content trailers → Runs inst e room run →
      Plain (lastOf e run) (body ++ specBytes (run.map (fun s => s.2.2.2.1)).flatten)
        (content ++ specBytes (run.map (fun s => s.2.2.2.2.1)).flatten)
        (trailers ++ run.flatMap (fun s => trailerOf s.2.2.2.2.2))
  | [], e, room, body, content, trailers, hp, _ => by
    simpa [lastOf, specBytes] using hp
  | s :: rest, e, room, body, content, trailers, hp, ⟨hs, _, hrest⟩ => by
    have := plain_runs inst rest s.1 s.2.2.1 _ _ _ (plain_step inst e body content trailers s hp hs)
      hrest
    simp only [lastOf, List.map_cons, List.flatten_cons, List.flatMap_cons,
      Http1Rfc.SendBody.specBytes_append, List.append_assoc] at this ⊢
    exact this

/-! ## The field lines of a head -/

/-- The field lines written one after another, each in the room the one
before gave back. -/
theorem fields_written (inst : http1.send.Knowledge K) :
    ∀ (fields : List (http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × Slice U8))
      (e : http1.encoder.Encoder K LINES) (out : Slice U8) (fs : List Field),
      Written e out fs →
      (∀ x ∈ ((e, out) :: fields.map (fun f => (f.1, f.2.1))).zip fields,
        http1.encoder.Encoder.field inst x.1.1 x.1.2 x.2.2.2.1 x.2.2.2.2 =
          ok (.Ok (), x.2.1, x.2.2.1)) →
      Written (((e, out) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).1
          (((e, out) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).2
          (fs ++ fields.map (fun f => (⟨specBytes f.2.2.1.val, specBytes f.2.2.2.val⟩ : Field))) ∧
        (((e, out) :: fields.map (fun f => (f.1, f.2.1))).getLast
          (List.cons_ne_nil _ _)).1.limits = e.limits
  | [], e, out, fs, hw, _ => by simpa using hw
  | f :: rest, e, out, fs, hw, hf => by
    have h1 := hf ((e, out), f) (by simp)
    obtain ⟨hw', hlim⟩ := written_field inst hw h1
    obtain ⟨hw'', hlim'⟩ := fields_written inst rest f.1 f.2.1 _ hw' (fun x hx => by
      apply hf x
      rw [List.map_cons, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _)]
    refine ⟨?_, by rw [hlim', hlim]⟩
    simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hw''

end Http1Rfc.SendFull

namespace Http1Rfc

open Http1Rfc.SendFull Http1Rfc.SendBody Http1Rfc.SendHead

variable {K : Type} {LINES : Usize}

set_option quotPrecheck false in
local notation "Accepted" inst:max e:max s:max =>
  ((∃ len w : Usize, http1.encoder.Encoder.content inst e len s.2.1 = ok (core.result.Result.Ok w, s.1, s.2.2.1) ∧
      s.2.2.2.2.1.length = len.val ∧ s.2.2.2.1 = s.2.2.1.val.take w.val ++ s.2.2.2.2.1 ∧
      s.2.2.2.2.2 = none) ∨
    (∃ w : Usize, http1.encoder.Encoder.content_end inst e s.2.1 = ok (core.result.Result.Ok w, s.1, s.2.2.1) ∧
      s.2.2.2.1 = s.2.2.1.val.take w.val ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = none) ∨
    (http1.encoder.Encoder.last_chunk inst e s.2.1 = ok (core.result.Result.Ok (), s.1, s.2.2.1) ∧
      s.2.2.2.1 = [] ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = none) ∨
    (∃ nm vl : Slice U8, http1.encoder.Encoder.field inst e s.2.1 nm vl = ok (core.result.Result.Ok (), s.1, s.2.2.1) ∧
      s.2.2.2.1 = [] ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = some (nm, vl)) ∨
    (∃ w : Usize, http1.encoder.Encoder.finish inst e s.2.1 = ok (core.result.Result.Ok w, s.1, s.2.2.1) ∧
      s.2.2.2.1 = s.2.2.1.val.take w.val ∧ s.2.2.2.2.1 = [] ∧ s.2.2.2.2.2 = none))

/-- RFC 9112 6, 7.1, RFC 9110 2.3: an encoder between messages writes a head
(its start-line with `request_line` or `status_line` in the room `r0`, then
field lines with `field`, each in the room the call before gave back, then
`head` with body kind `kind`), then a run of body calls it accepted (as in
`chunked_send_encode`). The head is a request's, or a response with a body;
under chunked the run ends the message. Then the octets on the wire after
the head, the encoder's and the caller's in order, are a body that `SendBody`
gives for the head's fields as written, the caller's content joined and the
trailer fields as written, with the sender's own limits `own` (the encoder's),
for the codings the Transfer-Encoding names before a final chunked. -/
theorem send_body_encode (inst : http1.send.Knowledge K) (own : Limits)
    (e0 e1 : http1.encoder.Encoder K LINES) (r0 o1 : Slice U8)
    (hown : own.maxTrailer = e0.limits.max_trailer.val ∧
      own.maxFieldLine = e0.limits.max_field_line.val)
    (hstart : (∃ (method target : Slice U8) (v : http1.start.Version),
        http1.encoder.Encoder.request_line inst e0 r0 method target v = ok (.Ok (), e1, o1)) ∨
      (∃ (v : http1.start.Version) (status : U16) (reason : Slice U8),
        http1.encoder.Encoder.status_line inst e0 r0 v status reason = ok (.Ok (), e1, o1)))
    (fields : List (http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × Slice U8))
    (hfields : ∀ x ∈ ((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).zip fields,
      http1.encoder.Encoder.field inst x.1.1 x.1.2 x.2.2.2.1 x.2.2.2.2 =
        ok (.Ok (), x.2.1, x.2.2.1))
    (ctx : http1.send.SendContext) (kind : http1.head.BodyKind) (hw : Usize)
    (eb : http1.encoder.Encoder K LINES) (ob : Slice U8)
    (hhead : http1.encoder.Encoder.head inst
      (((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).1
      (((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).2
      ctx kind = ok (.Ok hw, eb, ob))
    (hbody : (∃ c, ctx = .Request c) ∨ kind = .Chunked ∨ kind = .UntilClose ∨
      ∃ n, kind = .Length n)
    (run : List (http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × List U8 × List U8 ×
      Option (Slice U8 × Slice U8)))
    (hsteps : ∀ x ∈ (eb :: run.map (fun s => s.1)).zip run, Accepted inst x.1 x.2)
    (hrooms : ∀ y ∈ run.zip run.tail, y.1.1.state = .Trailers → y.2.2.1 = y.1.2.2.1)
    (hend : kind = .Chunked →
      ((eb :: run.map (fun s => s.1)).getLast (List.cons_ne_nil _ _)).state = .Idle) :
    ∃ codings, SendBody FieldLine own
      (fields.map (fun f => (⟨f.2.2.1.val.map (fun b : U8 => UInt8.ofNat b.val),
        f.2.2.2.val.map (fun b : U8 => UInt8.ofNat b.val)⟩ : Field)))
      ((run.map (fun s => s.2.2.2.2.1)).flatten.map (fun b : U8 => UInt8.ofNat b.val)) codings
      (run.filterMap (fun s => s.2.2.2.2.2.map (fun nv =>
        (⟨nv.1.val.map (fun b : U8 => UInt8.ofNat b.val),
          nv.2.val.map (fun b : U8 => UInt8.ofNat b.val)⟩ : Field))))
      ((run.map (fun s => s.2.2.2.1)).flatten.map (fun b : U8 => UInt8.ofNat b.val)) := by
  -- the start-line
  have hw1 : Written e1 o1 [] ∧ e1.limits = e0.limits := by
    have hst : e1.state = .Head ∧ e1.count.val = 0 ∧ e1.filled.val ≤ o1.val.length ∧
        e1.limits = e0.limits := by
      rcases hstart with ⟨m, t, v, h⟩ | ⟨v, st, rs, h⟩
      · exact request_line_ok_inv inst h
      · exact status_line_ok_inv inst h
    obtain ⟨h1, h2, h3, h4⟩ := hst
    refine ⟨⟨h1, h2, by simp, h3, by simp, by simp, by simp, fun k hk => absurd hk (by simp)⟩, h4⟩
  -- the field lines
  obtain ⟨hwf, hlimf⟩ := fields_written inst fields e1 o1 [] hw1.1 hfields
  rw [List.nil_append] at hwf
  -- the head
  obtain ⟨hlimb, hstate, hte0, hte⟩ := head_te inst hwf hhead (by
    rcases hbody with h | h | h | ⟨n, h⟩
    · exact Or.inl h
    · subst h; exact Or.inr trivial
    · subst h; exact Or.inr trivial
    · subst h; exact Or.inr trivial)
  have hlim : eb.limits = e0.limits := by rw [hlimb, hlimf, hw1.2]
  have hfs : fields.map (fun f => (⟨specBytes f.2.2.1.val, specBytes f.2.2.2.val⟩ : Field)) =
      fields.map (fun f => (⟨f.2.2.1.val.map (fun b : U8 => UInt8.ofNat b.val),
        f.2.2.2.val.map (fun b : U8 => UInt8.ofNat b.val)⟩ : Field)) := rfl
  rw [hfs] at hte0 hte
  unfold SendBody
  by_cases hck : kind = .Chunked
  · -- a chunked body
    subst hck
    have hst : eb.state = .Chunked := by rw [hstate]; rfl
    obtain ⟨cb, hcs, hcc, hct⟩ := chunked_send_encode inst own eb hst
      (by rw [hlim]; exact hown) run hsteps hrooms (hend rfl)
    cases htv : combinedValue (fields.map (fun f => (⟨f.2.2.1.val.map (fun b : U8 => UInt8.ofNat b.val),
        f.2.2.2.val.map (fun b : U8 => UInt8.ofNat b.val)⟩ : Field))) (str "Transfer-Encoding") with
    | none => exact absurd rfl (hte0 htv)
    | some tv =>
      obtain ⟨tcs, hsend, hfinal, -⟩ := hte tv htv
      refine ⟨tcs.dropLast, tcs, hsend, ?_⟩
      rw [if_t (hfinal.mpr rfl)]
      exact ⟨rfl, cb, hcs, hcc, hct⟩
  · -- the content as it is
    have hp0 : Plain eb [] [] [] := by
      refine ⟨?_, rfl, rfl⟩
      rw [hstate]
      unfold kindState
      split
      · exact absurd rfl hck
      · exact Or.inr (Or.inr rfl)
      · split
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inl rfl
    have hruns : Runs inst eb (Slice.from ([] : List U8) (by simp)) run :=
      runs_of inst run eb _ hsteps hrooms (fun h => by
        exfalso
        rw [hstate] at h
        unfold kindState at h
        split at h
        · cases h
        · cases h
        · split at h <;> cases h
        · cases h)
    obtain ⟨-, hbc, htr⟩ := plain_runs inst run eb _ [] [] [] hp0 hruns
    simp only [List.nil_append] at hbc htr
    rw [flatMap_trailerOf] at htr
    cases htv : combinedValue (fields.map (fun f => (⟨f.2.2.1.val.map (fun b : U8 => UInt8.ofNat b.val),
        f.2.2.2.val.map (fun b : U8 => UInt8.ofNat b.val)⟩ : Field))) (str "Transfer-Encoding") with
    | none => exact ⟨[], rfl, hbc, htr⟩
    | some tv =>
      obtain ⟨tcs, hsend, hfinal, -⟩ := hte tv htv
      have hnf : chunkedFinal tcs = false := by
        cases h : chunkedFinal tcs
        · rfl
        · exact absurd (hfinal.mp h) hck
      refine ⟨tcs, tcs, hsend, ?_⟩
      rw [if_f (by simp [hnf])]
      exact ⟨rfl, hbc, htr⟩

#print axioms send_body_encode

end Http1Rfc

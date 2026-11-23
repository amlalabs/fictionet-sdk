import Http1SendOption

/-! # What `Encoder::head` checked of a response head (RFC 9110 7.6.1, RFC 9112 9.3, 9.6)

* `head_view`: the head `head` takes, written as `fs`, is checked as one
  `Headers` value whose known fields are `fs`'s: each known field's first line
  joins to `combinedValue fs`.
* `head_option`: over that head, `Headers::option` is `hasConnOptB fs`.
* `response_head_true`, `response_connection_true`: what a response head that
  passed `send::response_head` satisfies (per function).
* `response_head_close`: a response head `head` takes has the "close"
  connection option only when the server closes after it, and has it in every
  non-1xx response on a connection that does not persist. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref
open Http1Bridge.Head (SectionIs RowsAre wordAt)
open Http1Bridge.Field (JoinedOpt)
open Http1Rfc.SendBody (bind_ok_iff)

set_option autoImplicit false

namespace Http1Rfc.SendHeadClose

open Http1Rfc.SendHead (Written head_ok_inv written_section_spec fieldShape rowsOf)

variable {K : Type} {LINES : Usize}

/-- The head `head` takes, written as `fs`: it is checked as `Headers` `hd`
over the octets written and the rows `field` wrote, by `head_facts` on the
encoder with its status, version, side and knowledge, and each known field of
`hd` (index `j`, name `N`) has its first line joining to `fs`'s combined
value. -/
theorem head_view (inst : http1.send.Knowledge K) {e eb : http1.encoder.Encoder K LINES}
    {out ob : Slice U8} {ctx : http1.send.SendContext} {kind : http1.head.BodyKind} {w : Usize}
    {fs : List Field} (hw : Written e out fs)
    (h : http1.encoder.Encoder.head inst e out ctx kind = ok (.Ok w, eb, ob)) :
    ∃ (hd : http1.send.Headers) (n : http1.send.Names LINES) (facts : http1.encoder.HeadFacts)
      (e' : http1.encoder.Encoder K LINES),
      e'.status = e.status ∧ e'.version = e.version ∧ e'.request = e.request ∧
      e'.knowledge = e.knowledge ∧
      http1.encoder.Encoder.head_facts inst e' hd n ctx kind = ok facts ∧ facts.valid = true ∧
      hd.count = e.count ∧
      ∀ (j : U8) (N : Bytes), j.val ≠ 0 → j.val < 8 →
        (∀ nm, (Http1Bridge.Field.knownRef nm).val = j.val ↔ ciEq nm N = true) →
        ∃ fi, http1.head.first_of hd.section j = ok fi ∧
          JoinedOpt hd.bytes hd.rows fi.val (combinedValue fs N) := by
  obtain ⟨-, -, -, sec, s2, s3, hd, n, facts, hws, hpart, hnew, hfacts, hv⟩ :=
    head_ok_inv inst h
  have hrl : e.rows.val.length = LINES.val := Http1Bridge.Encoder.array_length e.rows
  obtain ⟨out', rows', hws', hsi, hra⟩ := written_section_spec (Std.Array.to_slice e.rows) e.count
    (by rw [Http1Bridge.Encoder.to_slice_val, hrl, hw.cnt]; exact hw.tbl)
    (by rw [hw.cnt]; exact hw.small)
    (fun k hk => by rw [hw.cnt] at hk; exact (hw.rows k hk).2.2.1)
  rw [hws] at hws'
  simp only [ok.injEq, Prod.mk.injEq] at hws'
  obtain ⟨rfl, rfl⟩ := hws'
  obtain ⟨s3', hpart', hs3⟩ := Http1Bridge.part_spec out 0#usize e.filled
  rw [hpart] at hpart'
  simp only [ok.injEq] at hpart'
  subst hpart'
  have hs3v : s3.val = out.val.take e.filled.val := by
    rw [hs3]
    unfold Http1Bridge.range
    rw [if_t ⟨by simp, hw.fit⟩]
    simp
  unfold http1.send.Headers.new at hnew
  simp only [ok.injEq] at hnew
  subst hnew
  have hrows : (Std.Array.to_slice (Std.Array.from_slice e.rows s2)).val = s2.val := by
    rw [Http1Bridge.Encoder.to_slice_val]
    exact Std.Array.from_slice_val _ _ (by
      rw [hra.length, Http1Bridge.Encoder.to_slice_val, hrl])
  have hl : Http1Rfc.LinesAre s3.val fieldShape (rowsOf (Std.Array.to_slice e.rows)) fs := by
    refine ⟨fun _ _ => rfl, fun k hk => (hw.rows k hk).1, fun k hk => (hw.rows k hk).2.1,
      fun k hk => (hw.rows k hk).2.2.2.1, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hs3v, List.length_take]
      have := (hw.rows k hk).2.2.2.2.1
      have := hw.fit
      omega
    · rw [hs3v]
      exact (hw.rows k hk).2.2.2.2.2
  have hsi' : SectionIs fieldShape (rowsOf (Std.Array.to_slice e.rows)) fs.length sec := by
    rw [← hw.cnt]; exact hsi
  have hra' : RowsAre (Std.Array.to_slice e.rows) s2 fieldShape (rowsOf (Std.Array.to_slice e.rows))
      fs.length := by
    rw [← hw.cnt]; exact hra
  refine ⟨_, n, facts, _, rfl, rfl, rfl, rfl, hfacts, hv, rfl, ?_⟩
  intro j N hj0 hj8 hN
  obtain ⟨-, hz, hj, -⟩ := Http1Rfc.section_known s3 (Std.Array.to_slice e.rows) s2 fieldShape
    (rowsOf (Std.Array.to_slice e.rows)) sec fs hsi' hra' hl j.val N hj0 hj8 hN
  obtain ⟨fi, hfi, hfiv⟩ := Http1Rfc.first_cast sec j
  refine ⟨fi, hfi, ?_⟩
  cases hc : combinedValue fs N with
  | none => exact hfiv.trans (hz.mpr hc)
  | some v =>
    have := hj v hc
    show Http1Bridge.Field.Joined _ _ fi.val v
    unfold Http1Bridge.Field.Joined at this ⊢
    rw [hrows, hfiv]
    exact this

/-- Over the head `head` takes, `Headers::option` is the spec's reading of the
fields as written (RFC 9110 7.6.1). -/
theorem head_option {fs : List Field} (hd : http1.send.Headers)
    (hview : ∀ (j : U8) (N : Bytes), j.val ≠ 0 → j.val < 8 →
        (∀ nm, (Http1Bridge.Field.knownRef nm).val = j.val ↔ ciEq nm N = true) →
        ∃ fi, http1.head.first_of hd.section j = ok fi ∧
          JoinedOpt hd.bytes hd.rows fi.val (combinedValue fs N))
    (nm : Slice U8) :
    http1.send.Headers.option hd nm = ok (hasConnOptB fs (Http1Bridge.sb nm)) := by
  obtain ⟨fi, hfi, hj⟩ := hview http1.field.CONNECTION (str "Connection")
    (by rw [Http1Rfc.CONNECTION_val]; decide) (by rw [Http1Rfc.CONNECTION_val]; decide)
    (by rw [Http1Rfc.CONNECTION_val]; exact Http1Rfc.knownRef_connection)
  rw [Http1Rfc.SendOption.option_spec hd nm fi hfi _ hj, Http1Rfc.SendOption.option_reading]

/-- `send::response_head` took the head: each of its checks passed. -/
theorem response_head_true {L : Usize} (inst : http1.send.Knowledge K) (k : K)
    (ctx : http1.send.ServerSendCtx) (hd : http1.send.Headers) (names : http1.send.Names L)
    (v : http1.start.Version) (s : U16) (kind : http1.head.BodyKind)
    (h : http1.send.response_head inst k ctx hd names (v, s) kind = ok true) :
    http1.send.fields_ok hd = ok true ∧ http1.send.repeats inst k hd names = ok true ∧
      http1.send.response_codings ctx hd v s = ok true ∧
      http1.send.response_length ctx hd s = ok true ∧
      http1.send.response_body ctx s kind = ok true ∧
      http1.send.response_upgrade inst k ctx hd s = ok true ∧
      http1.send.response_connection inst k ctx hd s = ok true ∧
      http1.send.response_dates ctx hd s = ok true := by
  unfold http1.send.response_head at h
  obtain ⟨b, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨b1, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨b2, -, h⟩ := bind_ok_iff.mp h
  split at h
  · obtain ⟨b3, h3, h⟩ := bind_ok_iff.mp h
    obtain ⟨b4, h4, h⟩ := bind_ok_iff.mp h
    split at h
    · simp at h
    · rename_i hb34
      obtain ⟨b5, -, h⟩ := bind_ok_iff.mp h
      split at h
      · simp at h
      · obtain ⟨b6, h6, h⟩ := bind_ok_iff.mp h
        obtain ⟨b7, h7, h⟩ := bind_ok_iff.mp h
        obtain ⟨b8, h8, h⟩ := bind_ok_iff.mp h
        obtain ⟨b9, h9, h⟩ := bind_ok_iff.mp h
        obtain ⟨b10, h10, h⟩ := bind_ok_iff.mp h
        obtain ⟨b11, h11, h⟩ := bind_ok_iff.mp h
        simp only [ok.injEq, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
        have hb3 : b3 = true := by cases b3 <;> simp_all
        have hb4 : b4 = true := by cases b4 <;> simp_all
        subst hb3 hb4
        exact ⟨h3, h4, h6, h7, h8, h9, h10, h11⟩
  · simp at h

/-- `send::response_connection` took the head: Upgrade lines go with the
"upgrade" option, the connection options pass, "close" is sent only when the
server closes, and on a connection that does not persist every non-1xx
response has it. -/
theorem response_connection_true (inst : http1.send.Knowledge K) (k : K)
    (ctx : http1.send.ServerSendCtx) (hd : http1.send.Headers) (s : U16) (close : Bool)
    (hclose : http1.send.Headers.option hd
      (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8, 101#u8])) = ok close)
    (h : http1.send.response_connection inst k ctx hd s = ok true) :
    http1.send.connection_options inst k hd = ok true ∧
      (close = true → ctx.closes = true) ∧
      (ctx.persistent = false → 200 ≤ s.val → close = true) := by
  unfold http1.send.response_connection at h
  simp only [lift, bind_ok] at h
  obtain ⟨i, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨b, -, h⟩ := bind_ok_iff.mp h
  split at h
  · simp at h
  · obtain ⟨b1, h1, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i hb1
      subst hb1
      rw [hclose, bind_ok] at h
      split at h
      · simp at h
      · rename_i hp
        split at h
        · simp at h
        · rename_i hc
          refine ⟨h1, fun hct => ?_, fun hpe hs => ?_⟩
          · subst hct
            simpa using hc
          · cases close
            · exfalso
              have h200 : ¬ (s < 200#u16) := by scalar_tac
              apply hp
              simp [hpe, h200]
            · rfl
    · simp at h

/-- RFC 9112 9.3, 9.6; RFC 9110 7.6.1: a response head the encoder takes,
written as `fs`, has the "close" connection option only when the server
closes the connection after it (`ctx.closes`), and has it in every non-1xx
response on a connection that does not persist. -/
theorem response_head_close (inst : http1.send.Knowledge K) {e eb : http1.encoder.Encoder K LINES}
    {out ob : Slice U8} {ctx : http1.send.ServerSendCtx} {kind : http1.head.BodyKind} {w : Usize}
    {fs : List Field} (hw : Written e out fs)
    (h : http1.encoder.Encoder.head inst e out (.Response ctx) kind = ok (.Ok w, eb, ob)) :
    (hasConnectionOption fs (str "close") → ctx.closes = true) ∧
      (ctx.persistent = false → 200 ≤ e.status.val → hasConnectionOption fs (str "close")) := by
  obtain ⟨hd, n, facts, e', hst, -, -, hk, hf, hv, -, hview⟩ := head_view inst hw h
  unfold http1.encoder.Encoder.head_facts http1.encoder.Encoder.response_facts at hf
  simp only at hf
  obtain ⟨a, -, hf⟩ := bind_ok_iff.mp hf
  obtain ⟨b, -, hf⟩ := bind_ok_iff.mp hf
  obtain ⟨b1, hb1, hf⟩ := bind_ok_iff.mp hf
  simp only [ok.injEq] at hf
  subst hf
  simp only [Bool.and_eq_true] at hv
  obtain ⟨-, rfl⟩ := hv
  obtain ⟨-, -, -, -, -, -, hconn, -⟩ :=
    response_head_true inst e'.knowledge ctx hd n e'.version e'.status kind hb1
  have hopt := head_option hd hview
    (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8, 101#u8]))
  have hcl : Http1Bridge.sb
      (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8, 101#u8])) =
      str "close" := by decide +kernel
  rw [hcl] at hopt
  obtain ⟨-, h1, h2⟩ := response_connection_true inst e'.knowledge ctx hd e'.status _ hopt hconn
  rw [hst] at h2
  refine ⟨fun ho => h1 ((hasConnOptB_iff _ _).mpr ho), fun hp hs => (hasConnOptB_iff _ _).mp
    (h2 hp hs)⟩

/-- A field line `field` takes in a head leaves the status, version, side and
knowledge of the encoder as they were. -/
theorem field_keeps (inst : http1.send.Knowledge K) {e e' : http1.encoder.Encoder K LINES}
    {out nm vl o : Slice U8} (hst : e.state = .Head)
    (h : http1.encoder.Encoder.field inst e out nm vl = ok (.Ok (), e', o)) :
    e'.status = e.status ∧ e'.version = e.version ∧ e'.request = e.request ∧
      e'.knowledge = e.knowledge := by
  obtain ⟨L, r, e1, o1, hr, -, -, hinv, hfull, hroom, hbig, -, hlh, hok⟩ :=
    Http1Bridge.Encoder.field_spec inst e false (Or.inl ⟨hst, rfl⟩) out nm vl
  rw [h] at hr
  simp only [ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  cases hfo : Http1Bridge.Encoder.fieldOk false ⟨Http1Bridge.sb nm, Http1Bridge.sb vl⟩ with
  | false => exact absurd (hinv hfo).1 (by simp)
  | true =>
  have hc' : e.count.val < LINES.val := by
    by_contra hc
    exact absurd (hfull hfo (by omega)).1 (by simp)
  have hfit : e.filled.val + L.length + 2 ≤ out.val.length := by
    by_contra hb
    exact absurd (hroom hfo hc' (by omega)).1 (by simp)
  have hsmall : e.filled.val + L.length + 2 ≤ 4294967295 := by
    by_contra hb
    exact absurd (hbig hfo hc' hfit (by omega)).1 (by simp)
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hok hfo hc' hfit hsmall (fun h => by cases h)
    (fun _ => by
      by_contra hb
      exact absurd (hlh hfo hc' hfit hsmall rfl (by omega)).1 (by simp))
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem fields_keep (inst : http1.send.Knowledge K) :
    ∀ (fields : List (http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × Slice U8))
      (e : http1.encoder.Encoder K LINES) (out : Slice U8) (fs : List Field),
      Written e out fs →
      (∀ x ∈ ((e, out) :: fields.map (fun f => (f.1, f.2.1))).zip fields,
        http1.encoder.Encoder.field inst x.1.1 x.1.2 x.2.2.2.1 x.2.2.2.2 =
          ok (.Ok (), x.2.1, x.2.2.1)) →
      (((e, out) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).1.status =
        e.status
  | [], _, _, _, _, _ => rfl
  | f :: rest, e, out, fs, hw, hf => by
    have h1 := hf ((e, out), f) (by simp)
    obtain ⟨hw', -⟩ := Http1Rfc.SendHead.written_field inst hw h1
    have ih := fields_keep inst rest f.1 f.2.1 _ hw' (fun x hx => by
      apply hf x
      rw [List.map_cons, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _), ih]
    exact (field_keeps inst hw.st h1).1

/-- RFC 9112 4, 5, 9.3, 9.6; RFC 9110 7.6.1: a response head the encoder takes
(`status_line` between messages for HTTP/1.1 or HTTP/1.0 and a status from 100
to 599, field lines, then `head` for the response context `c`). The octets
`head` gives are the valid status-line with that status, CRLF, the field lines
as a sender writes them, and the empty line; the fields written carry the
"close" connection option only when the server closes after the response
(`c.closes`), and carry it in every non-1xx response on a connection that does
not persist. -/
theorem response_head_sent (inst : http1.send.Knowledge K)
    (e0 e1 : http1.encoder.Encoder K LINES) (r0 o1 : Slice U8) (hidle : e0.state = .Idle)
    (v : http1.start.Version) (status : U16) (reason : Slice U8)
    (hv : v.major.val = 1 ∧ (v.minor.val = 1 ∨ v.minor.val = 0))
    (hs : 100 ≤ status.val ∧ status.val ≤ 599)
    (hstart : http1.encoder.Encoder.status_line inst e0 r0 v status reason = ok (.Ok (), e1, o1))
    (fields : List (http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × Slice U8))
    (hfields : ∀ x ∈ ((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).zip fields,
      http1.encoder.Encoder.field inst x.1.1 x.1.2 x.2.2.2.1 x.2.2.2.2 =
        ok (.Ok (), x.2.1, x.2.2.1))
    (c : http1.send.ServerSendCtx) (kind : http1.head.BodyKind) (w : Usize)
    (eb : http1.encoder.Encoder K LINES) (ob : Slice U8)
    (hhead : http1.encoder.Encoder.head inst
      (((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).1
      (((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).2
      (.Response c) kind = ok (.Ok w, eb, ob)) :
    let sl : StatusLine := ⟨⟨v.major.val, v.minor.val⟩, status.val, specBytes reason.val⟩
    let fs := fields.map Http1Rfc.SendHeadBytes.fieldOf
    w.val ≤ ob.val.length ∧ sl.Valid ∧
      SendFields FieldLine (Ref.fieldLinesOf fs) fs ∧
      specBytes (ob.val.take w.val) = sl.render ++ CRLF ++ joinLines (Ref.fieldLinesOf fs) ++ CRLF ∧
      (hasConnectionOption fs (str "close") → c.closes = true) ∧
      (c.persistent = false → 200 ≤ status.val → hasConnectionOption fs (str "close")) := by
  intro sl fs
  obtain ⟨h1, h2, h3, h4⟩ := Http1Rfc.SendHeadBytes.response_head_bytes inst e0 e1 r0 o1 hidle v
    status reason hv hs hstart fields hfields (.Response c) kind w eb ob hhead
  have hw1 : Written e1 o1 [] := by
    obtain ⟨g1, g2, g3, -⟩ := Http1Rfc.SendHead.status_line_ok_inv inst hstart
    exact ⟨g1, g2, by simp, g3, by simp, by simp, by simp, fun k hk => absurd hk (by simp)⟩
  obtain ⟨hwf, -⟩ := Http1Rfc.SendFull.fields_written inst fields e1 o1 [] hw1 hfields
  rw [List.nil_append] at hwf
  obtain ⟨c1, c2⟩ := response_head_close inst hwf hhead
  have hst : e1.status = status := by
    obtain ⟨L, r, e1', o1', hr, hL, hroom, hinv, hroom2, hok⟩ :=
      Http1Bridge.Encoder.status_line_spec inst e0 hidle r0 v status reason (by
        obtain ⟨g1, g2 | g2⟩ := hv <;>
          simp [Http1Bridge.Encoder.versionOf, http11, http10, g1, g2]) hs
    rw [hstart] at hr
    simp only [ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    by_cases hfit : r0.val.length < L.length
    · exact absurd (hroom hfit).1 (by simp)
    cases hp : Ref.parseStatusLine (specBytes L) with
    | none => exact absurd (hinv (by omega) hp).1 (by simp)
    | some sl' =>
      by_cases hfit2 : r0.val.length < L.length + 2
      · have hp' : Ref.parseStatusLine (specBytes L) = some
            (StatusLine.mk (Http1Bridge.Encoder.versionOf v) status.val (specBytes reason.val)) := by
          rw [hL, Http1Bridge.Encoder.parse_render _ (Http1Bridge.Encoder.sendable_valid v (by
            obtain ⟨g1, g2 | g2⟩ := hv <;>
              simp [Http1Bridge.Encoder.versionOf, http11, http10, g1, g2])) (by show status.val < 1000; omega)] at hp ⊢
          split at hp <;> simp_all
        exact absurd (hroom2 (by omega) hfit2 hp').1 (by simp)
      · have hp' : Ref.parseStatusLine (specBytes L) = some
            (StatusLine.mk (Http1Bridge.Encoder.versionOf v) status.val (specBytes reason.val)) := by
          rw [hL, Http1Bridge.Encoder.parse_render _ (Http1Bridge.Encoder.sendable_valid v (by
            obtain ⟨g1, g2 | g2⟩ := hv <;>
              simp [Http1Bridge.Encoder.versionOf, http11, http10, g1, g2])) (by show status.val < 1000; omega)] at hp ⊢
          split at hp <;> simp_all
        obtain ⟨w', -, -, -, he⟩ := hok (by omega) hp'
        rw [he]
  have hlast := fields_keep inst fields e1 o1 [] hw1 hfields
  refine ⟨h1, h2, h3, h4, c1, fun hp hs2 => c2 hp ?_⟩
  rw [hlast, hst]
  exact hs2

#print axioms response_head_close
#print axioms response_head_sent

end Http1Rfc.SendHeadClose

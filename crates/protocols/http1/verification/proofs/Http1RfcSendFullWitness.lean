import Http1RfcSendFull
import Http1RfcSendBodyWitness
import Http1SendOption

/-! # Witnesses for `send_body_encode`

A fresh encoder (`Known`, 64-octet limits) writes `HTTP/1.1 200 OK`, no field
lines, and `head` answering GET with a body that runs to the close (the
response says it closes): the check of `send.rs` passes on a head with no
field lines (`head_empty`). For the mutant, the same encoder put between
chunks ends the body with `finish`. Nothing else imports this module. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec
set_option autoImplicit false
open Http1Rfc.SendBody (bind_ok_iff)
open Http1ChunkLine (if_t if_f specBytes)

namespace Http1Rfc.Witness

/-- `field::list` over an absent field: the empty list, nothing read. -/
theorem list_zero {M : Type} (inst : http1.field.Member M) (sec : Slice U8)
    (rows : Slice http1.lines.Row) (m : M) (sender : Bool) :
    http1.field.list inst sec rows 0#usize m sender = ok (true, m) :=
  Http1Bridge.Field.list_zero inst sec rows m sender


/-- The headers of a head with no field lines. -/
def h0 (bytes : Slice U8) (rows : Slice http1.lines.Row) : http1.send.Headers :=
  { bytes, rows, count := 0#usize, «section» := http1.head.Section.EMPTY }

theorem first_empty (known : U8) (hk : known.val < 8) :
    http1.head.first_of http1.head.Section.EMPTY known = ok 0#usize :=
  Http1Bridge.Head.first_of_EMPTY known hk

theorem lines_empty (known : U8) (hk : known.val < 8) :
    http1.head.lines_of http1.head.Section.EMPTY known = ok 0#usize :=
  Http1Bridge.Head.lines_of_EMPTY known hk

theorem headers_new_empty (bytes : Slice U8) (rows : Slice http1.lines.Row) :
    http1.send.Headers.new bytes rows 0#usize http1.head.Section.EMPTY = ok (h0 bytes rows) :=
  Http1Rfc.SendHead.headers_new_eq bytes rows 0#usize http1.head.Section.EMPTY

theorem build_empty (names : http1.send.Names) (bytes : Slice U8)
    (rows : Slice http1.lines.Row) : ∃ n, http1.send.Names.build names (h0 bytes rows) = ok n := by
  obtain ⟨fresh, emptied, _⟩ := Library.ok_of_spec (alloc.vec.Vec.resize_spec
    core.clone.CloneU32 names.buckets 0#usize 0#u32 rfl)
  obtain ⟨_, buckets, _⟩ := Library.ok_of_spec (alloc.vec.Vec.resize_spec
    core.clone.CloneU32 fresh 0#usize 0#u32 rfl)
  obtain ⟨_, chain, _⟩ := Library.ok_of_spec (alloc.vec.Vec.resize_spec
    core.clone.CloneU32 names.chain 0#usize 0#u32 rfl)
  obtain ⟨_, repeated, _⟩ := Library.ok_of_spec (alloc.vec.Vec.resize_spec
    core.clone.CloneBool names.repeated 0#usize false rfl)
  simp only [http1.send.Names.build, h0, emptied, buckets, chain, repeated, bind_ok]
  rw [http1.send.Names.build_loop0]
  simp

theorem at_least_11_v11 : http1.start.Version.at_least_11 v11 = ok true := by
  rw [Http1Bridge.at_least_11_spec]
  rfl

theorem connection_empty (bytes : Slice U8) (rows : Slice http1.lines.Row) (sender : Bool) :
    ∃ c, http1.field.connection bytes rows 0#usize sender = ok c ∧ c.valid = true := by
  rw [Http1Bridge.Field.connection_spec bytes rows 0#usize none rfl sender]
  exact ⟨_, rfl, rfl⟩

theorem expect_empty (bytes : Slice U8) (rows : Slice http1.lines.Row) (sender : Bool) :
    ∃ c, http1.field.expect bytes rows 0#usize sender = ok c ∧ c.valid = true ∧
      c.continue_100 = false := by
  rw [Http1Bridge.Field.expect_spec bytes rows 0#usize none rfl sender]
  exact ⟨_, rfl, rfl, rfl⟩

/-- A response head with no field lines, 200 to GET, framed to run to the
close, passes `response_ok`. -/
theorem response_ok_empty {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (bytes : Slice U8) (rows : Slice http1.lines.Row)
    (hs : e.status = 200#u16) (hv : e.version = v11) :
    http1.encoder.Encoder.response_ok inst e bytes rows http1.head.Section.EMPTY .Other
      .UntilClose = ok true :=
  Http1Rfc.SendHead.response_ok_empty_200 inst e bytes rows hs (by rw [hv]; exact at_least_11_v11)


variable (bytes : Slice U8) (rows : Slice http1.lines.Row)

theorem h0_section : (h0 bytes rows).section = http1.head.Section.EMPTY := rfl

theorem fields_ok_empty : http1.send.fields_ok (h0 bytes rows) = ok true := by
  unfold http1.send.fields_ok
  rw [http1.send.fields_ok_loop]
  simp [h0]

theorem repeats_empty {K : Type} (inst : http1.send.Knowledge K) (k : K)
    (names : http1.send.Names) : http1.send.repeats inst k (h0 bytes rows) names = ok true := by
  unfold http1.send.repeats
  rw [http1.send.repeats_loop]
  simp [h0]

theorem combined_empty (nm : Slice U8) :
    http1.send.Headers.combined (h0 bytes rows) nm = ok none := by
  unfold http1.send.Headers.combined
  rw [http1.send.Headers.combined_loop]
  simp [h0]

theorem count_of_empty (nm : Slice U8) :
    http1.send.Headers.count_of (h0 bytes rows) nm = ok 0#usize := by
  unfold http1.send.Headers.count_of
  rw [http1.send.Headers.count_of_loop]
  simp [h0]

theorem option_empty (nm : Slice U8) :
    http1.send.Headers.option (h0 bytes rows) nm = ok false :=
  Http1Rfc.SendOption.option_spec (h0 bytes rows) nm 0#usize
    (first_empty _ (by rw [Http1Rfc.CONNECTION_val]; decide)) none rfl


/-- `GET` -/
def methodGET : Slice U8 := slice [71#u8, 69#u8, 84#u8] (by simp; scalar_tac)

/-- No octets. -/
def emptyS : Slice U8 := slice [] (by simp)

/-- What a server knows when it answers `GET` from an HTTP/1.1 client: nothing
asked for in TE or Upgrade, no clock, a persistent connection, and the
response ends by closing it. -/
def ctxGET : http1.send.ServerSendCtx :=
  { method := methodGET, request_version := v11, request_te := none, request_upgrade := none,
    get_length := none, upgrade_acceptable := emptyS, persistent := true, has_clock := false,
    clock_now := none, before_content_read := false, client_needs_downgrade := false,
    closes := true }

theorem exact_get (w : Slice U8) (hw : w.val ≠ [71#u8, 69#u8, 84#u8]) :
    http1.class.exact methodGET w = ok false := by
  rw [Http1Bridge.exact_spec]
  simp only [methodGET, slice_val]
  simp [Ne.symm hw]

theorem lines_cl : http1.head.lines_of http1.head.Section.EMPTY http1.field.CONTENT_LENGTH =
    ok 0#usize := lines_empty _ (by rw [Http1Rfc.CONTENT_LENGTH_val]; decide)
theorem lines_up : http1.head.lines_of http1.head.Section.EMPTY http1.field.UPGRADE =
    ok 0#usize := lines_empty _ (by rw [Http1Rfc.UPGRADE_val]; decide)
theorem lines_te : http1.head.lines_of http1.head.Section.EMPTY http1.field.TRANSFER_ENCODING =
    ok 0#usize := lines_empty _ (by rw [Http1Rfc.TRANSFER_ENCODING_val]; decide)

theorem response_codings_empty :
    http1.send.response_codings ctxGET (h0 bytes rows) v11 200#u16 = ok true :=
  Http1Rfc.SendHead.response_codings_empty_sec ctxGET (h0 bytes rows) v11 200#u16
    (h0_section bytes rows) (combined_empty bytes rows)

theorem response_length_empty :
    http1.send.response_length ctxGET (h0 bytes rows) 200#u16 = ok true :=
  Http1Rfc.SendHead.response_length_empty_sec ctxGET (h0 bytes rows) 200#u16
    (h0_section bytes rows) (combined_empty bytes rows) (Or.inl rfl)

theorem response_body_empty :
    http1.send.response_body ctxGET 200#u16 .UntilClose = ok true :=
  Http1Rfc.SendHead.response_body_empty_ok ctxGET 200#u16 .UntilClose
    (Or.inl ⟨rfl, rfl, by simp [ctxGET, methodGET, slice_val], rfl⟩)

theorem response_upgrade_empty {K : Type} (inst : http1.send.Knowledge K) (k : K) :
    http1.send.response_upgrade inst k ctxGET (h0 bytes rows) 200#u16 = ok true :=
  Http1Rfc.SendHead.response_upgrade_empty_sec inst k ctxGET (h0 bytes rows) 200#u16
    (combined_empty bytes rows) (Or.inl rfl)

theorem response_dates_empty :
    http1.send.response_dates ctxGET (h0 bytes rows) 200#u16 = ok true :=
  Http1Rfc.SendHead.response_dates_empty_sec ctxGET (h0 bytes rows) 200#u16
    (count_of_empty bytes rows) (fun h => absurd h (by decide))
    (Or.inl ⟨rfl, rfl, rfl⟩)

theorem connection_options_empty {K : Type} (inst : http1.send.Knowledge K) (k : K) :
    http1.send.connection_options inst k (h0 bytes rows) = ok true := by
  unfold http1.send.connection_options http1.send.connection_fields
    http1.send.Headers.option_end_to_end
  rw [http1.send.connection_fields_loop, h0_section,
    first_empty _ (by rw [Http1Rfc.CONNECTION_val]; decide)]
  simp [h0]

theorem response_connection_empty {K : Type} (inst : http1.send.Knowledge K) (k : K) :
    http1.send.response_connection inst k ctxGET (h0 bytes rows) 200#u16 = ok true :=
  Http1Rfc.SendHead.response_connection_empty_sec inst k ctxGET (h0 bytes rows) 200#u16
    (h0_section bytes rows) (option_empty bytes rows) (connection_options_empty bytes rows inst k)
    (Or.inl ⟨rfl, rfl, rfl⟩)

theorem response_head_empty {K : Type} (inst : http1.send.Knowledge K) (k : K)
    (names : http1.send.Names) :
    http1.send.response_head inst k ctxGET (h0 bytes rows) names (v11, 200#u16) .UntilClose =
      ok true :=
  (Http1Rfc.SendHead.response_head_connection inst k ctxGET (h0 bytes rows) names v11 200#u16
    .UntilClose (by rw [Http1Bridge.version_HTTP_11_eq]; rfl) (.inr at_least_11_v11)
    (fields_ok_empty bytes rows) (repeats_empty bytes rows inst k names)
    (response_codings_empty bytes rows) (response_length_empty bytes rows)
    response_body_empty (response_upgrade_empty bytes rows inst k)
    (response_dates_empty bytes rows)).trans (response_connection_empty bytes rows inst k)

/-- `written_section` over no rows. -/
theorem written_section_zero (rows : Slice http1.lines.Row) :
    http1.head.written_section rows 0#usize = ok (http1.head.Section.EMPTY, rows) :=
  Http1Rfc.SendHead.written_section_zero rows

/-- `head` of `HTTP/1.1 200` with no field lines, answering GET, the body
running to the close: taken, with the empty line written after the line. -/
theorem head_empty (e : http1.encoder.Encoder http1.send.Known 4#usize) (o : Slice U8)
    (hst : e.state = .Head) (hc : e.count = 0#usize) (hreq : e.request = false)
    (hs : e.status = 200#u16) (hv : e.version = v11) (hf : e.filled.val + 2 ≤ o.val.length)
    (hsec : (core.num.Usize.wrapping_sub e.filled e.start_end).val ≤ e.limits.max_header.val) :
    ∃ w eb ob, http1.encoder.Encoder.head KnownInst e o (.Response ctxGET) .UntilClose =
      ok (.Ok w, eb, ob) ∧ eb.state = .UntilClose := by
  have hsec' := hsec
  simp at hsec'
  obtain ⟨s3, hp, -⟩ := Http1Bridge.part_spec o 0#usize e.filled
  obtain ⟨n, hn⟩ := build_empty e.head_names s3
    e.rows.list.deref
  obtain ⟨w, ob, hw, -, -⟩ := Http1Bridge.Encoder.write_fit o e.filled
    (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])) (by simpa using hf)
  have hasked : http1.head.asked methodGET = ok .Other := by
    rw [Http1Bridge.Head.asked_spec]
    have h1 : Http1ChunkLine.specBytes [71#u8, 69#u8, 84#u8] ≠ str "HEAD" := by decide
    have h2 : Http1ChunkLine.specBytes [71#u8, 69#u8, 84#u8] ≠ str "CONNECT" := by decide
    simp only [methodGET, slice_val, Http1Bridge.sb]
    rw [if_f h1, if_f h2]
  have hro := fun (e' : http1.encoder.Encoder http1.send.Known 4#usize)
      (bytes : Slice U8) (rows : Slice http1.lines.Row) (h1 : e'.status = 200#u16)
      (h2 : e'.version = v11) => response_ok_empty KnownInst e' bytes rows h1 h2
  have hrh := fun (names : http1.send.Names) (bytes : Slice U8)
      (rows : Slice http1.lines.Row) =>
    response_head_empty bytes rows KnownInst e.knowledge names
  have hcm : ctxGET.method = methodGET := rfl
  have hhc : ctxGET.has_clock = false := rfl
  have hfacts : http1.encoder.Encoder.response_facts KnownInst
      { e with
        state := .Head,
        rows := e.rows,
        head_names := n }
      (h0 s3 e.rows.list.deref)
      n ctxGET .UntilClose =
      ok ⟨true, e.status != 205#u16, false, false, false⟩ := by
    rw [Http1Rfc.SendHead.response_facts_eq]
    simp [hcm, hasked, h0_section, hro, hs, hv, hreq, hrh, hhc]
  obtain ⟨eb, heb, hebs⟩ :=
    Http1Rfc.SendHead.head_empty_ok KnownInst hst hc hp hn hfacts rfl hw hsec (Or.inr rfl)
  exact ⟨w, eb, ob, heb, hebs⟩


/-- A fresh encoder writes `HTTP/1.1 200 OK` in 64 octets of room: a response
head with nothing listed yet. -/
theorem status_200 :
    ∃ (e0 e1 : http1.encoder.Encoder http1.send.Known 4#usize) (o1 : Slice U8),
      e0.limits = limits64 ∧ e0.need_content = false ∧
      http1.encoder.Encoder.status_line KnownInst e0 room64 v11 200#u16 reasonOK =
        ok (.Ok (), e1, o1) ∧
      e1.state = .Head ∧ e1.count = 0#usize ∧ e1.request = false ∧ e1.status = 200#u16 ∧
      e1.version = v11 ∧ e1.filled.val = 17 ∧ o1.val.length = 64 ∧ e1.limits = limits64 ∧
      e1.need_content = false ∧ e1.start_end.val = 15 := by
  obtain ⟨e, -, -, hl, hst, -, -, -, -, hn, -⟩ :=
    Http1Bridge.Encoder.new_spec (LINES := 4#usize) KnownInst () limits64
  have hv : (Http1Bridge.Encoder.versionOf v11 == http11 ||
      Http1Bridge.Encoder.versionOf v11 == http10) = true := by decide
  obtain ⟨L, r, e1, o1, hr, hL, -, -, -, hok⟩ :=
    Http1Bridge.Encoder.status_line_spec KnownInst e hst room64 v11 200#u16 reasonOK hv
      (by decide)
  have hLl : L.length = 15 := by
    have := congrArg List.length hL
    rw [Http1ChunkLine.specBytes_length] at this
    rw [this, reasonOK, slice_val]; decide
  have hroom : room64.val.length = 64 := by rw [room64, slice_val]; simp
  have hp : Ref.parseStatusLine (specBytes L) =
      some (StatusLine.mk (Http1Bridge.Encoder.versionOf v11) (200#u16 : U16).val
        (specBytes reasonOK.val)) := by
    rw [hL, Http1Bridge.Encoder.parse_render _ (Http1Bridge.Encoder.sendable_valid v11 hv)
      (by decide)]
    rw [reasonOK, slice_val]
    decide
  obtain ⟨w, hr1, hw, ho, he⟩ := hok (by omega) hp
  refine ⟨e, e1, o1, hl, hn, by rw [hr, hr1], ?_⟩
  subst he
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp only; omega, ?_, hl, hn, ?_⟩
  · rw [ho, Http1Bridge.Encoder.overwrite_length, hroom]
  · show (core.num.Usize.wrapping_sub w 2#usize).val = 15
    have h2 : (2#usize : Usize).val = 2 := rfl
    rw [Http1Bridge.wsub_val _ _ (by omega), h2]
    omega

/-- `head_empty` after `status_200`. -/
theorem head_200 :
    ∃ (e0 e1 : http1.encoder.Encoder http1.send.Known 4#usize) (o1 : Slice U8),
      e0.limits = limits64 ∧
      http1.encoder.Encoder.status_line KnownInst e0 room64 v11 200#u16 reasonOK =
        ok (.Ok (), e1, o1) ∧ e1.need_content = false ∧
      ∃ w eb ob, http1.encoder.Encoder.head KnownInst e1 o1 (.Response ctxGET) .UntilClose =
        ok (.Ok w, eb, ob) := by
  obtain ⟨e0, e1, o1, hl, -, hs, hst, hc, hreq, hst2, hv, hf, ho, hlim, hn, hse⟩ := status_200
  obtain ⟨w, eb, ob, hh, -⟩ := head_empty e1 o1 hst hc hreq hst2 hv (by omega)
    (by rw [Http1Bridge.wsub_val _ _ (by omega), hf, hse, hlim]; simp [limits64])
  exact ⟨e0, e1, o1, hl, hs, hn, w, eb, ob, hh⟩

/-- `finish` between chunks of a message that owes no content writes the last
chunk and the empty line. -/
theorem finish_chunked (e : http1.encoder.Encoder http1.send.Known 4#usize)
    (hst : e.state = .Chunked) (hn : e.need_content = false) :
    ∃ w o, http1.encoder.Encoder.finish KnownInst e room64 = ok (.Ok w, { e with state := .Idle }, o) ∧
      o.val.take w.val = [48#u8, 13#u8, 10#u8, 13#u8, 10#u8] := by
  obtain ⟨w, rs, hw, hwv, hrs⟩ := Http1Bridge.Encoder.write_fit room64 0#usize
    (Array.to_slice (Array.make 5#usize [48#u8, 13#u8, 10#u8, 13#u8, 10#u8]))
    (by simp [room64, slice_val])
  refine ⟨w, rs, Http1Bridge.Encoder.finish_eq_chunked_ok KnownInst e room64 (Or.inl hn) hst w rs hw,
    ?_⟩
  exact (Http1Rfc.SendBody.write_take hw).1

end Http1Rfc.Witness

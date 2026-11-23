import Http1RfcSendFull
import Http1RfcSendBodyWitness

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
    http1.field.list inst sec rows 0#usize m sender = ok (true, m) := by
  have hr : Http1Bridge.Field.Reads sec rows ⟨0#usize, 0#usize, 0#usize⟩ [] :=
    ⟨le_refl _, by simp, [], Http1Bridge.Field.Tail.last, by
      simp [Http1Bridge.Field.seg, Http1Bridge.range, Http1ChunkLine.specBytes]⟩
  unfold http1.field.list http1.field.Cursor.new http1.field.Cursor.line
  simp only [↓reduceIte, bind_ok]
  rw [http1.field.list_loop]
  obtain ⟨c', hows, -, -, hr'⟩ := Http1Bridge.Field.ows_spec hr
  have hp := Http1Bridge.Field.peek_spec hr'
  simp only [List.dropWhile_nil, List.head?_nil] at hp
  simp [hows, hp, Http1Bridge.Field.code, Http1Bridge.Field.end_eq, Http1Bridge.Field.list_loop_stop,
    startsWs]


/-- The headers of a head with no field lines. -/
def h0 (bytes : Slice U8) (rows : Slice http1.lines.Row) : http1.send.Headers :=
  { bytes, rows, count := 0#usize, «section» := http1.head.Section.EMPTY }

theorem first_empty (known : U8) (hk : known.val < 8) :
    http1.head.first_of http1.head.Section.EMPTY known = ok 0#usize := by
  rw [Http1Bridge.Head.first_of_spec]
  have h8 : known.val < (8#usize : Usize).val := hk
  simp only [http1.head.Section.EMPTY, Std.Array.repeat_val, List.getElem?_replicate, h8,
    ↓reduceIte, Option.getD_some]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

theorem lines_empty (known : U8) (hk : known.val < 8) :
    http1.head.lines_of http1.head.Section.EMPTY known = ok 0#usize := by
  rw [Http1Bridge.Head.lines_of_spec]
  have h8 : known.val < (8#usize : Usize).val := hk
  simp only [http1.head.Section.EMPTY, Std.Array.repeat_val, List.getElem?_replicate, h8,
    ↓reduceIte, Option.getD_some]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

theorem headers_new_empty (bytes : Slice U8) (rows : Slice http1.lines.Row) :
    http1.send.Headers.new bytes rows 0#usize http1.head.Section.EMPTY = ok (h0 bytes rows) := by
  unfold http1.send.Headers.new
  rfl

theorem build_empty {L : Usize} (names : http1.send.Names L) (bytes : Slice U8)
    (rows : Slice http1.lines.Row) : ∃ n, http1.send.Names.build names (h0 bytes rows) = ok n := by
  unfold http1.send.Names.build
  simp only [h0, UScalar.le_equiv]
  rw [if_t (by simp)]
  rw [http1.send.Names.build_loop0]
  simp only [lt_irrefl, ↓reduceIte, bind_ok]
  rw [http1.send.Names.build_loop1]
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
      .UntilClose = ok true := by
  obtain ⟨c, hc, hcv⟩ := connection_empty bytes rows true
  obtain ⟨x, hx, hxv, -⟩ := expect_empty bytes rows true
  unfold http1.encoder.Encoder.response_ok http1.encoder.Encoder.lists
  rw [first_empty _ (by rw [Http1Rfc.CONNECTION_val]; decide), bind_ok, hc, bind_ok,
    first_empty _ (by rw [Http1Rfc.EXPECT_val]; decide), bind_ok, hx, bind_ok, hcv, hxv]
  simp only [Bool.and_self]
  rw [lines_empty _ (by rw [Http1Rfc.TRANSFER_ENCODING_val]; decide), bind_ok,
    lines_empty _ (by simp [http1.field.CONTENT_LENGTH]), bind_ok]
  simp only [bind_ok, hs, hv, at_least_11_v11]
  unfold http1.head.bodiless http1.encoder.framed_as http1.head.framing
  rw [first_empty _ (by simp [http1.field.CONTENT_LENGTH]),
    first_empty _ (by rw [Http1Rfc.TRANSFER_ENCODING_val]; decide)]
  unfold http1.field.content_length
  simp [http1.encoder.same_kind]


variable (bytes : Slice U8) (rows : Slice http1.lines.Row)

theorem h0_section : (h0 bytes rows).section = http1.head.Section.EMPTY := rfl

theorem fields_ok_empty : http1.send.fields_ok (h0 bytes rows) = ok true := by
  unfold http1.send.fields_ok
  rw [http1.send.fields_ok_loop]
  simp [h0]

theorem repeats_empty {K : Type} {L : Usize} (inst : http1.send.Knowledge K) (k : K)
    (names : http1.send.Names L) : http1.send.repeats inst k (h0 bytes rows) names = ok true := by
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
    http1.send.Headers.option (h0 bytes rows) nm = ok false := by
  unfold http1.send.Headers.option
  rw [h0_section, first_empty _ (by rw [Http1Rfc.CONNECTION_val]; decide)]
  simp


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
    ok 0#usize := lines_empty _ (by simp [http1.field.CONTENT_LENGTH])
theorem lines_up : http1.head.lines_of http1.head.Section.EMPTY http1.field.UPGRADE =
    ok 0#usize := lines_empty _ (by rw [Http1Rfc.UPGRADE_val]; decide)
theorem lines_te : http1.head.lines_of http1.head.Section.EMPTY http1.field.TRANSFER_ENCODING =
    ok 0#usize := lines_empty _ (by rw [Http1Rfc.TRANSFER_ENCODING_val]; decide)

theorem response_codings_empty :
    http1.send.response_codings ctxGET (h0 bytes rows) v11 200#u16 = ok true := by
  unfold http1.send.response_codings
  simp only [http1.send.Headers.lines, h0_section, lines_cl, combined_empty, bind_ok, lift]
  simp [ctxGET, Http1Bridge.exact_spec, methodGET, slice_val]


theorem response_length_empty :
    http1.send.response_length ctxGET (h0 bytes rows) 200#u16 = ok true := by
  unfold http1.send.response_length
  simp only [http1.send.Headers.lines, h0_section, lines_cl, combined_empty, bind_ok, lift]
  simp [ctxGET, Http1Bridge.exact_spec, methodGET, slice_val]

theorem response_body_empty :
    http1.send.response_body ctxGET 200#u16 .UntilClose = ok true := by
  unfold http1.send.response_body
  simp [ctxGET, Http1Bridge.exact_spec, methodGET, slice_val, lift]

theorem response_upgrade_empty {K : Type} (inst : http1.send.Knowledge K) (k : K) :
    http1.send.response_upgrade inst k ctxGET (h0 bytes rows) 200#u16 = ok true := by
  unfold http1.send.response_upgrade
  simp only [combined_empty, bind_ok, lift]
  simp

theorem response_dates_empty :
    http1.send.response_dates ctxGET (h0 bytes rows) 200#u16 = ok true := by
  unfold http1.send.response_dates
  simp only [count_of_empty, bind_ok, lift]
  simp [ctxGET]

theorem connection_options_empty {K : Type} (inst : http1.send.Knowledge K) (k : K) :
    http1.send.connection_options inst k (h0 bytes rows) = ok true := by
  unfold http1.send.connection_options http1.send.connection_fields
    http1.send.Headers.option_end_to_end
  rw [http1.send.connection_fields_loop, h0_section,
    first_empty _ (by rw [Http1Rfc.CONNECTION_val]; decide)]
  simp [h0]

theorem response_connection_empty {K : Type} (inst : http1.send.Knowledge K) (k : K) :
    http1.send.response_connection inst k ctxGET (h0 bytes rows) 200#u16 = ok true := by
  unfold http1.send.response_connection
  simp only [http1.send.Headers.lines, h0_section, lines_up, option_empty, bind_ok, lift,
    connection_options_empty]
  simp [ctxGET]


theorem response_head_empty {K : Type} {L : Usize} (inst : http1.send.Knowledge K) (k : K)
    (names : http1.send.Names L) :
    http1.send.response_head inst k ctxGET (h0 bytes rows) names (v11, 200#u16) .UntilClose =
      ok true := by
  unfold http1.send.response_head
  have heq : http1.start.Version.Insts.CoreCmpPartialEqVersion.eq v11 http1.start.Version.HTTP_11 =
      ok true := by
    unfold http1.start.Version.Insts.CoreCmpPartialEqVersion.eq
    simp [v11, http1.start.Version.HTTP_11]
  have hrv : ctxGET.request_version = v11 := rfl
  have hcd : ctxGET.client_needs_downgrade = false := rfl
  simp [heq, fields_ok_empty, repeats_empty, Http1Bridge.is_10_spec, hrv, hcd,
    at_least_11_v11, response_codings_empty, response_length_empty, response_body_empty,
    response_upgrade_empty, response_connection_empty, response_dates_empty]

/-- `written_section` over no rows. -/
theorem written_section_zero (rows : Slice http1.lines.Row) :
    http1.head.written_section rows 0#usize = ok (http1.head.Section.EMPTY, rows) := by
  unfold http1.head.written_section
  rw [http1.head.written_section_loop]
  simp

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
    (Std.Array.to_slice (Std.Array.from_slice e.rows (Std.Array.to_slice e.rows)))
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
  have hrh := fun (names : http1.send.Names 4#usize) (bytes : Slice U8)
      (rows : Slice http1.lines.Row) =>
    response_head_empty bytes rows KnownInst e.knowledge names
  have hcm : ctxGET.method = methodGET := rfl
  have hhc : ctxGET.has_clock = false := rfl
  unfold http1.encoder.Encoder.head
  simp [hst, lift, Std.Array.to_slice_mut, hc, written_section_zero, hp, headers_new_empty, hn,
    http1.encoder.Encoder.head_facts, http1.encoder.Encoder.response_facts, hasked, hro, hs, hv,
    hreq, hrh, hw, hcm, h0_section, hhc, not_lt.mpr hsec']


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

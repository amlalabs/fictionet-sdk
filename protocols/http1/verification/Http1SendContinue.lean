import Http1SendHeadBytes
import Http1RfcSendFullWitness

/-! # `Encoder::head` takes the automatic 100 (RFC 9110 10.1.1, RFC 9112 2.1, 4, 5)

The HTTP/1 engine writes the automatic `100 (Continue)` as a status-line
followed by a head with no field lines. `continue_head` proves that, for every
key type, every line count, every knowledge instance, and every encoder between
messages, the two calls succeed, the head is the octets `HTTP/1.1 100 CRLF`
then the empty line, and the encoder is left between messages again. The
argument is generic in the request context, so it holds for every method and
every request flag the context carries (with an HTTP/1.1-or-later request). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec
open Http1Rfc.Witness
set_option autoImplicit false

namespace Http1Rfc.SendContinue

/-- `asked` is a value for every method. -/
theorem asked_ok (m : Slice U8) : ∃ a, http1.head.asked m = ok a :=
  ⟨_, Http1Bridge.Head.asked_spec m⟩

/-- A 100 response is bodiless, for every `Asked`. -/
theorem bodiless_100 (a : http1.head.Asked) :
    http1.head.bodiless a 100#u16 = ok (some http1.head.BodyKind.None) := by
  cases a <;> simp (config := { decide := true }) [http1.head.bodiless]

/-- The status-line `HTTP/1.1 100` with no reason, from between messages, in a
room of 17 or more octets: the call takes it, the head starts, the octets are
`HTTP/1.1 100 ` and CRLF, and the head is 15 octets long. -/
theorem status_line_100 {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (hidle : e.state = .Idle) (out : Slice U8)
    (hroom : 17 ≤ out.val.length) (empty : Slice U8) (hempty : empty.val = []) :
    ∃ (e1 : http1.encoder.Encoder K LINES) (o1 : Slice U8),
      http1.encoder.Encoder.status_line inst e out http1.start.Version.HTTP_11 100#u16 empty =
        ok (.Ok (), e1, o1) ∧
      e1.state = .Head ∧ e1.count = 0#usize ∧ e1.request = false ∧ e1.status = 100#u16 ∧
      e1.version = http1.start.Version.HTTP_11 ∧ e1.filled.val = 15 ∧
      o1.val.length = out.val.length ∧
      Http1ChunkLine.specBytes (o1.val.take 15) = Http1Spec.str "HTTP/1.1 100 " ++ Http1Spec.CRLF ∧
      e1.start_end.val = 13 ∧ e1.limits = e.limits := by
  have hv : (Http1Bridge.Encoder.versionOf http1.start.Version.HTTP_11 == http11 ||
      Http1Bridge.Encoder.versionOf http1.start.Version.HTTP_11 == http10) = true := by
    decide +kernel
  obtain ⟨L, r, e1, o1, hr, hL, -, -, -, hok⟩ :=
    Http1Bridge.Encoder.status_line_spec inst e hidle out http1.start.Version.HTTP_11 100#u16
      empty hv (by decide)
  have hrender : Http1ChunkLine.specBytes L = Http1Spec.str "HTTP/1.1 100 " := by
    rw [hL, hempty]
    decide +kernel
  have hLl : L.length = 13 := by
    rw [← Http1ChunkLine.specBytes_length, hrender]
    decide +kernel
  have hp : Ref.parseStatusLine (Http1ChunkLine.specBytes L) =
      some (StatusLine.mk (Http1Bridge.Encoder.versionOf http1.start.Version.HTTP_11)
        (100#u16 : U16).val (Http1ChunkLine.specBytes empty.val)) := by
    rw [hL, Http1Bridge.Encoder.parse_render _ (Http1Bridge.Encoder.sendable_valid _ hv)
      (by show (100#u16 : U16).val < 1000; decide +kernel), hempty]
    decide +kernel
  obtain ⟨w, hr1, hw, ho, he⟩ := hok (by omega) hp
  refine ⟨e1, o1, by rw [hr, hr1], by rw [he], by rw [he], by rw [he], by rw [he], by rw [he],
    ?_, by rw [ho, Http1Bridge.Encoder.overwrite_length], ?_, ?_, by rw [he]⟩
  · rw [he]
    show w.val = 15
    omega
  · have hA : (L ++ [13#u8, 10#u8]).length = 15 := by simp [hLl]
    have hT := Http1Rfc.take_overwrite out.val 0 (L ++ [13#u8, 10#u8]) (by rw [hA]; omega)
    rw [hA] at hT
    simp only [Nat.zero_add, List.take_zero, List.nil_append] at hT
    rw [ho, hT, Http1ChunkLine.specBytes_append, hrender]
    decide +kernel
  · rw [he]
    show (core.num.Usize.wrapping_sub w 2#usize).val = 13
    have h2 : (2#usize : Usize).val = 2 := rfl
    rw [Http1Bridge.wsub_val _ _ (by omega), h2]
    omega

/-- The head's `lists` check over a head with no field lines. -/
theorem lists_empty {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (bytes : Slice U8) (rows : Slice http1.lines.Row) :
    http1.encoder.Encoder.lists inst e bytes rows http1.head.Section.EMPTY = ok true := by
  obtain ⟨c, hc, hcv⟩ := connection_empty bytes rows true
  obtain ⟨x, hx, hxv, -⟩ := expect_empty bytes rows true
  unfold http1.encoder.Encoder.lists
  rw [first_empty _ (by rw [Http1Rfc.CONNECTION_val]; decide), bind_ok, hc, bind_ok,
    first_empty _ (by rw [Http1Rfc.EXPECT_val]; decide), bind_ok, hx, bind_ok, hcv, hxv]
  rfl

/-- `response_ok` for a 100 with no field lines: it holds for every `Asked`. -/
theorem response_ok_100 {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (bytes : Slice U8) (rows : Slice http1.lines.Row)
    (sec : http1.head.Section) (hsec : sec = http1.head.Section.EMPTY)
    (hs : e.status = 100#u16) (a : http1.head.Asked) :
    http1.encoder.Encoder.response_ok inst e bytes rows sec a .None = ok true := by
  subst hsec
  unfold http1.encoder.Encoder.response_ok
  simp only [lists_empty, bind_ok, lines_te, lines_cl, ↓reduceIte]
  cases a <;> simp (config := { decide := true }) [hs, Http1Bridge.at_least_11_spec, bodiless_100,
    http1.encoder.same_kind]

theorem codings_100 (ctx : http1.send.ServerSendCtx) (version : http1.start.Version)
    (bytes : Slice U8) (rows : Slice http1.lines.Row) :
    http1.send.response_codings ctx (h0 bytes rows) version 100#u16 = ok true := by
  unfold http1.send.response_codings
  simp (config := { decide := true }) [http1.send.Headers.lines, h0_section, lines_cl,
    combined_empty, Http1Bridge.exact_spec, lift]

theorem length_100 (ctx : http1.send.ServerSendCtx) (bytes : Slice U8)
    (rows : Slice http1.lines.Row) :
    http1.send.response_length ctx (h0 bytes rows) 100#u16 = ok true := by
  unfold http1.send.response_length
  simp (config := { decide := true }) [http1.send.Headers.lines, h0_section, lines_cl,
    combined_empty, Http1Bridge.exact_spec, lift]

theorem body_100 (ctx : http1.send.ServerSendCtx) :
    http1.send.response_body ctx 100#u16 .None = ok true := by
  unfold http1.send.response_body
  simp (config := { decide := true }) [Http1Bridge.exact_spec, lift]

theorem upgrade_100 {K : Type} (inst : http1.send.Knowledge K) (k : K)
    (ctx : http1.send.ServerSendCtx) (bytes : Slice U8) (rows : Slice http1.lines.Row) :
    http1.send.response_upgrade inst k ctx (h0 bytes rows) 100#u16 = ok true := by
  unfold http1.send.response_upgrade
  simp (config := { decide := true }) [combined_empty, lift]

theorem connection_100 {K : Type} (inst : http1.send.Knowledge K) (k : K)
    (ctx : http1.send.ServerSendCtx) (bytes : Slice U8) (rows : Slice http1.lines.Row) :
    http1.send.response_connection inst k ctx (h0 bytes rows) 100#u16 = ok true := by
  unfold http1.send.response_connection
  simp (config := { decide := true }) [http1.send.Headers.lines, h0_section, lines_up,
    option_empty, connection_options_empty, bind_ok, lift]

theorem dates_equal_empty (bytes : Slice U8) (rows : Slice http1.lines.Row) (now : Slice U8) :
    http1.send.dates_equal (h0 bytes rows) now = ok true := by
  unfold http1.send.dates_equal
  rw [http1.send.dates_equal_loop]
  simp [h0]

theorem dates_100 (ctx : http1.send.ServerSendCtx) (bytes : Slice U8)
    (rows : Slice http1.lines.Row) :
    http1.send.response_dates ctx (h0 bytes rows) 100#u16 = ok true := by
  unfold http1.send.response_dates
  simp only [count_of_empty, bind_ok, lift]
  cases hc : ctx.clock_now with
  | none => simp (config := { decide := true })
  | some now => simp (config := { decide := true }) [dates_equal_empty]

/-- `response_head` for a 1.1 status line of 100 with no field lines, for a
request of HTTP/1.1 or later. -/
theorem response_head_100 {K : Type} {L : Usize} (inst : http1.send.Knowledge K) (k : K)
    (ctx : http1.send.ServerSendCtx)
    (hver : http1.start.Version.at_least_11 ctx.request_version = ok true)
    (bytes : Slice U8) (rows : Slice http1.lines.Row) (names : http1.send.Names L) :
    http1.send.response_head inst k ctx (h0 bytes rows) names
      (http1.start.Version.HTTP_11, 100#u16) .None = ok true := by
  have heq : http1.start.Version.Insts.CoreCmpPartialEqVersion.eq http1.start.Version.HTTP_11
      http1.start.Version.HTTP_11 = ok true := by
    unfold http1.start.Version.Insts.CoreCmpPartialEqVersion.eq
    simp [http1.start.Version.HTTP_11]
  unfold http1.send.response_head
  simp (config := { decide := true }) [heq, fields_ok_empty, repeats_empty,
    Http1Bridge.is_10_spec, hver, codings_100, length_100, body_100, upgrade_100,
    connection_100, dates_100]

/-- The facts of a 100 response: the check of `response_facts` passes for every
method, every knowledge instance and every request context of HTTP/1.1 or later. -/
theorem facts_100 {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (bytes : Slice U8) (rows : Slice http1.lines.Row)
    (names : http1.send.Names LINES) (ctx : http1.send.ServerSendCtx)
    (hver : http1.start.Version.at_least_11 ctx.request_version = ok true)
    (hs : e.status = 100#u16) (hv : e.version = http1.start.Version.HTTP_11)
    (hreq : e.request = false) :
    http1.encoder.Encoder.response_facts inst e (h0 bytes rows) names ctx .None =
      ok ⟨true, e.status != 205#u16, false, false, ctx.has_clock⟩ := by
  obtain ⟨a, ha⟩ := asked_ok ctx.method
  have hok := response_ok_100 inst e (h0 bytes rows).bytes (h0 bytes rows).rows
    (h0 bytes rows).section (h0_section bytes rows) hs a
  have hhead := response_head_100 inst e.knowledge ctx hver bytes rows names
  unfold http1.encoder.Encoder.response_facts
  rw [ha, bind_ok, hok, bind_ok, hv, hs, hhead, bind_ok, hreq]
  simp

/-- `head` of a 100 response, from a head that is open with the status-line
written: it takes the head and leaves the encoder between messages. -/
theorem head_100 {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (o : Slice U8)
    (hst : e.state = .Head) (hc : e.count = 0#usize) (hreq : e.request = false)
    (hs : e.status = 100#u16) (hv : e.version = http1.start.Version.HTTP_11)
    (hf : e.filled.val + 2 ≤ o.val.length) (ctx : http1.send.ServerSendCtx)
    (hver : http1.start.Version.at_least_11 ctx.request_version = ok true)
    (hsec : (core.num.Usize.wrapping_sub e.filled e.start_end).val ≤ e.limits.max_header.val) :
    ∃ w eb ob, http1.encoder.Encoder.head inst e o (.Response ctx) .None = ok (.Ok w, eb, ob) ∧
      w.val = e.filled.val + 2 ∧ eb.state = .Idle := by
  have hsec' := hsec
  simp at hsec'
  obtain ⟨s3, hp, -⟩ := Http1Bridge.part_spec o 0#usize e.filled
  obtain ⟨n, hn⟩ := build_empty e.head_names s3
    (Std.Array.to_slice (Std.Array.from_slice e.rows (Std.Array.to_slice e.rows)))
  obtain ⟨w, ob, hw, hwv, -⟩ := Http1Bridge.Encoder.write_fit o e.filled
    (Array.to_slice (Array.make 2#usize [13#u8, 10#u8])) (by simpa using hf)
  have hall : ∃ eb, http1.encoder.Encoder.head inst e o (.Response ctx) .None =
      ok (.Ok w, eb, ob) ∧ eb.state = .Idle := by
    unfold http1.encoder.Encoder.head
    simp [hst, lift, Std.Array.to_slice_mut, hc, written_section_zero, hp, headers_new_empty, hn,
      http1.encoder.Encoder.head_facts, facts_100 inst, hver, hs, hv, hreq, hw, not_lt.mpr hsec']
  obtain ⟨eb, heb, hebs⟩ := hall
  exact ⟨w, eb, ob, heb, hwv, hebs⟩

/-- RFC 9110 10.1.1, RFC 9112 2.1, 4, 5: the automatic `100 (Continue)` the
engine writes. A status-line `HTTP/1.1 100` with no reason, then `head` with no
field lines and body kind `None`, for any request context of HTTP/1.1 or later
(`ctx`). `head` takes it, the octets it adds are the status-line, CRLF, and the
empty line (`HTTP/1.1 100 `, CRLF, CRLF, 17 octets), and the encoder is between
messages again. The encoder's own header limit holds the 2-octet header
section (RFC 9110 2.3). -/
theorem continue_head {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
    (e : http1.encoder.Encoder K LINES) (hidle : e.state = .Idle)
    (out : Slice U8) (hroom : 17 ≤ out.val.length)
    (ctx : http1.send.ServerSendCtx)
    (hver : http1.start.Version.at_least_11 ctx.request_version = ok true)
    (hlim : 2 ≤ e.limits.max_header.val)
    (empty : Slice U8) (hempty : empty.val = []) :
    ∃ (e1 : http1.encoder.Encoder K LINES) (o1 : Slice U8)
      (e2 : http1.encoder.Encoder K LINES) (o2 : Slice U8) (w : Usize),
      http1.encoder.Encoder.status_line inst e out http1.start.Version.HTTP_11 100#u16 empty =
        ok (.Ok (), e1, o1) ∧
      http1.encoder.Encoder.head inst e1 o1 (.Response ctx) .None = ok (.Ok w, e2, o2) ∧
      w.val = 17 ∧
      Http1ChunkLine.specBytes (o2.val.take w.val) =
        Http1Spec.str "HTTP/1.1 100 " ++ Http1Spec.CRLF ++ Http1Spec.CRLF ∧
      e2.state = .Idle := by
  obtain ⟨e1, o1, hs1, hst1, hc1, hr1, hs1s, hv1, hf1, hlen1, htake, hse1, hl1⟩ :=
    status_line_100 inst e hidle out hroom empty hempty
  have hf : e1.filled.val + 2 ≤ o1.val.length := by omega
  obtain ⟨w, eb, ob, hh, hwv, hebs⟩ := head_100 inst e1 o1 hst1 hc1 hr1 hs1s hv1 hf ctx hver
    (by rw [Http1Bridge.wsub_val _ _ (by omega), hf1, hse1, hl1]; omega)
  have hb := Http1Rfc.SendHeadBytes.head_ok_bytes inst hh
  refine ⟨e1, o1, eb, ob, w, hs1, hh, by omega, ?_, hebs⟩
  rw [hb.1, hf1, Http1ChunkLine.specBytes_append, htake]
  decide +kernel

#print axioms continue_head

end Http1Rfc.SendContinue

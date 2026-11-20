import TcpEngineRefines.Events.Flush
import TcpEngineRefines.Events.ResetReply

/-! # ABORT and a refused request (RFC 9293 sections 3.10.5 and 3.10.2)

- `tell_mid`, `fail_mid`, `emit_mid`: one notice, error or segment staged
  in the middle of an event (`push_fx_mid`).
- `reject_mid`: `reject` is `TcpSpec.reject`. The retained SYN draws its
  reset (`reset_reply_spec`), the connection is flushed to CLOSED, and the
  application hears "refused" and the reset.
- `abort_core`: the `.reset` command (ABORT), Mid -> Mid against
  `TcpSpec.stepCore`. CLOSED answers "connection does not exist"; PENDING
  rejects; LISTEN and SYN-SENT flush and report the reset; CLOSING,
  LAST-ACK and TIME-WAIT flush and answer "ok" and "closed"; every other
  state sends `<SEQ=SND.NXT><CTL=RST>`, flushes and reports the reset.

The retained SYN's payload is exact: `Body.retainedExact` (audit D6).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- One notice, staged. -/
theorem tell_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (n : types.Notice B) (room : fx.length < 24) :
    ∃ s', rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s n = ok s' ∧
      s'.tcb = s.tcb ∧ Mid W s' a t rel (fx ++ [notice W.view n]) :=
  push_fx_mid W mid (.Notice n) room (by intro p h; cases h)

/-- One error, staged. -/
theorem fail_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (e : types.Error) (room : fx.length < 24) :
    ∃ s', rules.TcpConnection.fail W.asRef W.asMut W.clone W.services s e = ok s' ∧
      s'.tcb = s.tcb ∧ Mid W s' a t rel (fx ++ [.error (error e)]) :=
  push_fx_mid W mid (.Notice (.Error e)) room (by intro p h; cases h)

/-- One segment, staged. -/
theorem emit_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (g : types.Segment B) (room : fx.length < 24) (built : Built W.view g) :
    ∃ s', rules.TcpConnection.emit W.asRef W.asMut W.clone W.services s g = ok s' ∧
      s'.tcb = s.tcb ∧ Mid W s' a t rel (fx ++ [.segment (segment W.view g)]) :=
  push_fx_mid W mid (.Segment g) room (by intro p h; cases h; exact built)

/-! ## The reset ABORT sends -/

/-- `<SEQ=i><CTL=RST>`, as `message` builds it. -/
def rstSegment (i : U32) : types.Segment B :=
  { seq := i, ack := 0#u32, flags := fictionet_proto_tcp.tcp.flags.RST,
    window := UScalar.cast .U16 (0#u64 &&& 65535#u64), urgent := 0#u16,
    options := absentOptions, payload := emptyPayload }

theorem rst_segment_built (W : World B S) (i : U32) :
    Built W.view (rstSegment (B := B) i) := by
  simp [Built, Raw, PayloadExact, rstSegment, absentOptions, emptyPayload, emptyShort,
    payloadOctets, payload, OctetsProofs.length, octets]

theorem rst_message (W : World B S) (i : U32) :
    rules.message W.asRef i none fictionet_proto_tcp.tcp.flags.RST none 0#u64 absentOptions
      emptyPayload = ok (rstSegment (B := B) i) := by
  rw [message_rst]
  rfl

/-- RFC 9293 section 3.10.5: `<SEQ=i><CTL=RST>` with no options or text. -/
theorem rst_segment_view (W : World B S) (i : U32) :
    segment W.view (rstSegment (B := B) i) = TcpSpec.message (seq := seq i) (rst := true) := by
  simp only [segment, rstSegment, flags_rst, half_zero, payload_empty_view, absent_options,
    TcpSpec.message]
  simp [half, seq]

/-! ## Refusing a pending request -/

/-- `reject` with no SYN retained: flush, then "refused" and the reset. -/
theorem reject_none_eq (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (hs : s.retained_syn = none) :
    rules.TcpConnection.reject W.asRef W.asMut W.clone W.services s = (do
      let s1 ← rules.TcpConnection.flush W.asRef W.asMut W.clone W.services
        { s with retained_syn := none } .Closed
      let s2 ← match (none : Option (types.Segment B)) with
        | none => ok s1
        | some g => rules.TcpConnection.emit W.asRef W.asMut W.clone W.services s1 g
      let s3 ← rules.TcpConnection.fail W.asRef W.asMut W.clone W.services s2 .Refused
      rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s3 .Reset) := by
  unfold rules.TcpConnection.reject
  rw [hs]
  conv_lhs => simp only [bind_ok]
  rfl

/-- `reject` with a SYN retained: its reset reply, flush, the reply if
any, then "refused" and the reset. -/
theorem reject_some_eq (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (syn : types.Segment B)
    (hs : s.retained_syn = some syn) (o : Option (types.Segment B))
    (ho : rules.reset_reply W.asRef syn = ok o) :
    rules.TcpConnection.reject W.asRef W.asMut W.clone W.services s = (do
      let s1 ← rules.TcpConnection.flush W.asRef W.asMut W.clone W.services
        { s with retained_syn := some syn } .Closed
      let s2 ← match o with
        | none => ok s1
        | some g => rules.TcpConnection.emit W.asRef W.asMut W.clone W.services s1 g
      let s3 ← rules.TcpConnection.fail W.asRef W.asMut W.clone W.services s2 .Refused
      rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s3 .Reset) := by
  unfold rules.TcpConnection.reject
  rw [hs]
  simp only [ho, bind_ok]
  rfl


/-- RFC 9293 section 3.10.2 (`TcpSpec.reject`): the retained SYN draws its
reset, the connection is flushed to CLOSED, and the application hears
"refused" and the reset. -/
theorem reject_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) :
    ∃ s', rules.TcpConnection.reject W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.reject t).1 [] (TcpSpec.reject t).2 := by
  have hret := mid.body.retained
  unfold TcpSpec.reject
  cases hs : s.retained_syn with
  | none =>
    rw [hs] at hret
    simp only [Option.map_none] at hret
    rw [hret]
    have mid' : Mid W { s with retained_syn := none } a t [] [] := by rw [← hs]; exact mid
    obtain ⟨s1, h1, m1⟩ := flush_mid W mid' rcvBound
    obtain ⟨s2, h2, -, m2⟩ := fail_mid W m1 .Refused (by simp)
    obtain ⟨s3, h3, -, m3⟩ := tell_mid W m2 .Reset (by simp)
    exact ⟨s3, by rw [reject_none_eq W s hs]; simp only [h1, h2, h3, bind_ok], by simpa [error, notice] using m3⟩
  | some syn =>
    rw [hs] at hret
    simp only [Option.map_some] at hret
    rw [hret]
    have mid' : Mid W { s with retained_syn := some syn } a t [] [] := by rw [← hs]; exact mid
    obtain ⟨s1, h1, m1⟩ := flush_mid W mid' rcvBound
    obtain ⟨o, ho, hov⟩ := reset_reply_spec W syn (mid.body.retainedExact syn hs)
    have hfx : (Option.toList (some (segment W.view syn))).flatMap TcpSpec.resetReply =
        (o.map fun x => effect W.view (.Segment x)).toList := by
      rw [hov]; simp
    rw [hfx]
    cases o with
    | none =>
      obtain ⟨s2, h2, -, m2⟩ := fail_mid W m1 .Refused (by simp)
      obtain ⟨s3, h3, -, m3⟩ := tell_mid W m2 .Reset (by simp)
      exact ⟨s3, by rw [reject_some_eq W s syn hs _ ho]; simp only [h1, h2, h3, bind_ok], by simpa [error, notice] using m3⟩
    | some g =>
      obtain ⟨s2, h2, -, m2⟩ := emit_mid W m1 g (by simp)
        (reset_reply_built W syn g ho)
      obtain ⟨s3, h3, -, m3⟩ := fail_mid W m2 .Refused (by simp)
      obtain ⟨s4, h4, -, m4⟩ := tell_mid W m3 .Reset (by simp)
      exact ⟨s4, by rw [reject_some_eq W s syn hs _ ho]; simp only [h1, h2, h3, h4, bind_ok],
        by simpa [error, notice, effect] using m4⟩

/-! ## ABORT -/

/-- Flush to CLOSED, then stage two effects. -/
theorem flush_then_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) (x y : types.Notice B) :
    ∃ s', (do
        let s1 ← rules.TcpConnection.flush W.asRef W.asMut W.clone W.services s .Closed
        let s2 ← rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s1 x
        rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s2 y) = ok s' ∧
      Mid W s' a (TcpSpec.flush t) [] [notice W.view x, notice W.view y] := by
  obtain ⟨s1, h1, m1⟩ := flush_mid W mid rcvBound
  obtain ⟨s2, h2, -, m2⟩ := tell_mid W m1 x (by simp)
  obtain ⟨s3, h3, -, m3⟩ := tell_mid W m2 y (by simp)
  exact ⟨s3, by simp only [h1, h2, h3, bind_ok], by simpa using m3⟩

/-- RFC 9293 section 3.10.5 (`TcpSpec.abort`). -/
theorem abort_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) :
    ∃ s', rules.TcpConnection.abort W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.abort t).1 [] (TcpSpec.abort t).2 := by
  have r := mid.body.tcb
  have hst := r.state
  obtain ⟨i, hi, hiv⟩ := wire_spos _ _ r.sndNext
  -- The synchronized states: the reset, then flush, then two notices.
  have sync : ∃ s', (do
        let i ← control.wire s.tcb.snd_next
        let o ← types.Options.absent
        let p ← types.Payload.empty W.asRef
        let rst ← rules.message W.asRef i none fictionet_proto_tcp.tcp.flags.RST none 0#u64 o p
        let s1 ← rules.TcpConnection.flush W.asRef W.asMut W.clone W.services s .Closed
        let s2 ← rules.TcpConnection.emit W.asRef W.asMut W.clone W.services s1 rst
        let s3 ← rules.TcpConnection.fail W.asRef W.asMut W.clone W.services s2 .Reset
        rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s3 .Reset) = ok s' ∧
      Mid W s' a (TcpSpec.flush t) []
        [.segment (TcpSpec.message (seq := TcpSpec.wireSeq t.sndNext) (rst := true)),
          .error .reset, .reset] := by
    obtain ⟨s1, h1, m1⟩ := flush_mid W mid rcvBound
    obtain ⟨s2, h2, -, m2⟩ := emit_mid W m1 (rstSegment i) (by simp) (rst_segment_built W i)
    obtain ⟨s3, h3, -, m3⟩ := fail_mid W m2 .Reset (by simp)
    obtain ⟨s4, h4, -, m4⟩ := tell_mid W m3 .Reset (by simp)
    refine ⟨s4, ?_, ?_⟩
    · simp only [hi, absent_eq, empty_eq, rst_message, h1, h2, h3, h4, bind_ok]
    · rw [rst_segment_view, hiv] at m4
      simpa [error, notice] using m4
  unfold rules.TcpConnection.abort TcpSpec.abort
  cases hs : s.tcb.state <;> rw [hs] at hst <;> simp only [state] at hst <;> rw [← hst] <;>
    simp only []
  · obtain ⟨s1, h1, -, m1⟩ := fail_mid W mid .Nonexistent (by simp)
    exact ⟨s1, h1, by simpa [error] using m1⟩
  · exact reject_mid W mid rcvBound
  · obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound (.Error .Reset) .Reset
    exact ⟨s', by simpa [rules.TcpConnection.fail] using h, by simpa [notice, error] using m⟩
  · obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound (.Error .Reset) .Reset
    exact ⟨s', by simpa [rules.TcpConnection.fail] using h, by simpa [notice, error] using m⟩
  all_goals first
    | exact sync
    | (obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound .Ok .Closed
       exact ⟨s', h, by simpa [notice] using m⟩)

/-- The `.reset` command (ABORT, RFC 9293 section 3.10.5), Mid -> Mid
against `TcpSpec.stepCore`. -/
theorem abort_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s .Abort =
        ok ((TcpSpec.stepCore t c .reset).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c .reset).1 (TcpSpec.releasedBy t c .reset)
        (TcpSpec.stepCore t c .reset).2.1 := by
  obtain ⟨s', h, m⟩ := abort_mid W mid rcvBound
  refine ⟨s', ?_, ?_⟩
  · simp only [rules.TcpConnection.command_core, h, bind_ok, TcpSpec.stepCore, TcpSpec.quiet]
  · simp only [TcpSpec.stepCore, TcpSpec.quiet, TcpSpec.releasedBy]
    exact m

#print axioms reject_mid
#print axioms abort_mid
#print axioms abort_core

end TcpEngineRefines

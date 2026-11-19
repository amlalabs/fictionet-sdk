import Http3EngineRefines.SlotRuns

/-! # Witness run for decoder-stream instructions

`decoder_run`: a client with its control stream open sees the server open
stream `3` and type it as the peer's decoder stream (RFC 9204 section 4.2).
A Stream Cancellation on it is taken through `handle` and leaves the spec
state as it was (section 4.4.2). The same instruction on the client's own
control stream `2`, which the reader does not read, has no spec step, and
`handle` refuses it with the engine unchanged. `example_decoder_run` runs it
on the supported example client.

`decoder_error_run` continues it: from the same state, a Section
Acknowledgment (RFC 9204 section 4.4.1: no section awaits one) and an Insert
Count Increment of 1 (section 4.4.3: nothing was inserted) are each taken
through `handle` and close the connection with
H3_QPACK_DECODER_STREAM_ERROR (section 4.4, RFC 9204 section 6): the
successor is closed and its only command is that close.
`example_decoder_error_run` runs it on the supported example client.

Not witnessed: an instruction that changes the QPACK state (acknowledging an
outstanding section, advancing the Known Received Count, or a Stream
Cancellation that releases one). The engine sends no field section and
inserts nothing yet (`Unfilled.qpack`); brief step 3d's run adds them. Also
not witnessed, and not reachable: an instruction on a decoder-typed stream
other than the peer's decoder stream (H3_FRAME_UNEXPECTED in
`live_decoder`). `peerPrefix` closes the connection with
H3_STREAM_CREATION_ERROR when a second decoder stream is typed, so every
live decoder-typed row the reader reads is the peer's decoder stream. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- A refusal with no spec step: from a related state, an event the spec
cannot step on is refused (`Invalid` for a world event, `Pending`
otherwise) with the engine unchanged. -/
theorem refused_no_step {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER} {a : Http3Engine.Connection}
    (h : Rel c s a) {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event} (he : EventRel ev e)
    (none_ : ¬ ∃ a', Http3Engine.Step c a e a') :
    Http3.handle s ev = ok (.Err (if Output.world e then .Invalid else .Pending), s) := by
  obtain ⟨o, ho, hp⟩ := prepare_prepared h he
  unfold Http3.handle
  rw [ho, bind_ok]
  cases o with
  | none => cases hw : Output.world e <;> simp [world_spec he, hw]
  | some p =>
    obtain ⟨t, ch⟩ := p
    obtain ⟨a', st, _⟩ := hp
    exact absurd ⟨a', st⟩ none_

/-- The client after the server typed stream `3` as its decoder stream. -/
def clientDecoderTyped (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { Http3Engine.putStream (clientPeer c n) 3 { prefixRow with kind := .decoder } with peerDecoder := some 3 }

theorem client_decoder_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    Http3Engine.peerPrefix c (clientPeer c n) 3 3 false = clientDecoderTyped c n := by
  simp [Http3Engine.peerPrefix, clientPeer, clientDecoderTyped, Http3Engine.putStream, controlSent,
    controlOpened, Http3Engine.initial, prefixRow]

theorem quiet_client_decoder (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Quiet (clientDecoderTyped c n) :=
  let q := quiet_put (quiet_put (quiet_sent c n 2) 3 prefixRow) 3 { prefixRow with kind := .decoder }
  ⟨q.closed, q.restart, q.lower, q.upper, q.deferred, q.feedback, q.outstanding, q.pushes, q.sentGoaway⟩

/-- A Stream Cancellation on the peer's decoder stream leaves the state as
it was. -/
theorem cancel_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (x : Nat) :
    Http3Engine.receiveDecoder (clientDecoderTyped c n) 3 (.streamCancel x) = clientDecoderTyped c n := by
  simp [Http3Engine.receiveDecoder, Http3Engine.applyDecoder, clientDecoderTyped, clientPeer,
    Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial]

theorem decoder_typed_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated)
    (pending : (controlSent c n 2).earlyPending = false) :
    Http3Engine.Step c (clientPeer c n) (.prefix 3 3 false) (clientDecoderTyped c n) := by
  rw [← client_decoder_eq n]
  refine Or.inl ⟨(quiet_put (quiet_sent c n 2) 3 prefixRow).closed, ?_, _, _,
    .core _ (.prefix _ 3 3 false (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
      ⟨prefixRow, ?_, rfl, rfl⟩), Or.inl rfl, ?_⟩
  · simp only [Http3Engine.InputReady, (quiet_put (quiet_sent c n 2) 3 prefixRow).restart]
    exact Or.inr (by simpa [clientPeer, Http3Engine.putStream] using pending)
  · simp [clientPeer, Http3Engine.putStream]
  · rw [client_decoder_eq n]; exact (close_quiet (quiet_client_decoder c n).closed).symm

theorem cancel_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated)
    (pending : (controlSent c n 2).earlyPending = false) (x : Nat) :
    Http3Engine.Step c (clientDecoderTyped c n) (.decoder 3 (.streamCancel x)) (clientDecoderTyped c n) := by
  have q := quiet_client_decoder c n
  have cs := Http3Engine.CoreStep.decoder (c := c) (clientDecoderTyped c n) 3 (.streamCancel x)
    ⟨{ prefixRow with kind := .decoder }, by simp [clientDecoderTyped, Http3Engine.putStream], rfl, rfl⟩
  rw [cancel_eq] at cs
  refine Or.inl ⟨q.closed, ?_, _, _, .core _ cs, Or.inl rfl, (close_quiet q.closed).symm⟩
  simp only [Http3Engine.InputReady, q.restart]
  exact Or.inr (by simpa [clientDecoderTyped, clientPeer, Http3Engine.putStream] using pending)

/-- The local control stream `2` is not read: a decoder instruction on it
has no step. -/
theorem control_no_decoder (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (x : Nat) :
    ¬ ∃ a', Http3Engine.Step c (clientDecoderTyped c n) (.decoder 2 (.streamCancel x)) a' := by
  exact no_step (fun a' hc => by
      cases hc with
      | decoder _ _ source =>
        obtain ⟨r, hr, hro, _⟩ := source
        simp [clientDecoderTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened] at hr
        subst hr
        simp [controlRow] at hro) (by simp) (by simp)

/-- The decoder run (see the module header). -/
theorem decoder_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (client : c.role = .client) (early : n.earlyAttempted = false)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s4 s6 s7, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64] s4 ∧
      Takes s4 [.PeerOpen 3#u64, .Prefix 3#u64 3#u64 false] s6 ∧ Rel c s6 (clientDecoderTyped c n) ∧
      (clientDecoderTyped c n).peerDecoder = some 3 ∧
      Http3.handle s6 (.Decoder 3#u64 (.StreamCancel 0#u64)) = ok (.Ok (), s7) ∧
      Rel c s7 (clientDecoderTyped c n) ∧
      Http3.handle s7 (.Decoder 2#u64 (.StreamCancel 0#u64)) = ok (.Err .Pending, s7) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .peerOpen 3, .prefix 3 3 false,
          .decoder 3 (.streamCancel 0)] (clientDecoderTyped c n) := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := ROWS) (LOWER := LOWER) (UPPER := UPPER) hc n setup attempted
    accepted remembered
  rw [started] at ho
  simp only [ok.injEq] at ho
  subst ho
  obtain ⟨_, _, _, scalar⟩ := hs
  obtain ⟨_, s4, _, _, _, t4, _, rel4, run4⟩ := control_run hc n setup attempted accepted remembered s started
    2#u64 (by simp [client]) (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
  have q4 := quiet_sent c n 2
  have pending : (controlSent c n 2).earlyPending = false := by
    simp [controlSent, controlOpened, Http3Engine.initial, early]
  have credit3 : Http3Engine.PeerOpenCredit c (controlSent c n 2) 3 := by
    simp [Http3Engine.PeerOpenCredit, Http3Engine.peerRowCount, Http3Engine.localStreamId, controlSent,
      controlOpened, client]
    exact Nat.lt_of_lt_of_le (by decide) scalar.1
  have provider3 : Http3Engine.ProviderPeerStream c 3 := by
    simp [Http3Engine.ProviderPeerStream, Http3Engine.ProviderStreamId, Http3Engine.VarInt,
      Http3Spec.varintMax, Wire.Varint.max, client]
  have q5 : Quiet (clientPeer c n) := quiet_put q4 3 prefixRow
  have st5 : Http3Engine.Step c (controlSent c n 2) (.peerOpen 3) (clientPeer c n) := by
    rw [← client_peer_eq n client]
    exact peer_step q4 (by rw [client_peer_eq n client]; exact q5.closed) (Or.inr pending) provider3
      (by simp [controlSent, controlOpened]) credit3
  have un5 : ∀ a', Http3Engine.Step c (controlSent c n 2) (.peerOpen 3) a' → a' = clientPeer c n := by
    rw [← client_peer_eq n client]; exact peer_unique q4 (by rw [client_peer_eq n client]; exact q5)
  obtain ⟨s5, h5, rel5⟩ := take rel4 (ev := .PeerOpen 3#u64) rfl st5 un5 (fun _ => quiet_bounded q5 _)
  have q6 := quiet_client_decoder c n
  have st6 := decoder_typed_step n pending
  have un6 : ∀ a', Http3Engine.Step c (clientPeer c n) (.prefix 3 3 false) a' → a' = clientDecoderTyped c n :=
    quiet_unique q5 q6 (fun m hm => by cases hm; exact client_decoder_eq n) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)
  obtain ⟨s6, h6, rel6⟩ := take rel5 (ev := .Prefix 3#u64 3#u64 false) rfl st6 un6 (fun _ => quiet_bounded q6 _)
  have st7 := cancel_step n pending 0
  have un7 : ∀ a', Http3Engine.Step c (clientDecoderTyped c n) (.decoder 3 (.streamCancel 0)) a' →
      a' = clientDecoderTyped c n :=
    quiet_unique q6 q6 (fun m hm => by cases hm; exact cancel_eq c n 0) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)
  obtain ⟨s7, h7, rel7⟩ := take rel6 (ev := .Decoder 3#u64 (.StreamCancel 0#u64)) rfl st7 un7
    (fun _ => quiet_bounded q6 _)
  have refused := refused_no_step rel7 (ev := .Decoder 2#u64 (.StreamCancel 0#u64))
    (e := .decoder 2 (.streamCancel 0)) rfl (control_no_decoder c n 0)
  have hw : Output.world (.decoder 2 (.streamCancel 0)) = false := rfl
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at refused
  exact ⟨s4, s6, s7, t4, .cons _ _ _ _ _ h5 (.cons _ _ _ _ _ h6 (.nil _)), rel6, rfl, h7, rel7, refused,
    run_append run4 (.cons _ _ _ _ _ st5 (.cons _ _ _ _ _ st6 (.cons _ _ _ _ _ st7 (.nil _))))⟩

/-- The decoder run on the supported example client. -/
theorem example_decoder_run : ∃ (s s4 s6 s7 : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
      .Drain 2#u64 0#u64] s4 ∧
    Takes s4 [.PeerOpen 3#u64, .Prefix 3#u64 3#u64 false] s6 ∧
    Rel Http3Engine.Examples.config s6 (clientDecoderTyped Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    Http3.handle s6 (.Decoder 3#u64 (.StreamCancel 0#u64)) = ok (.Ok (), s7) ∧
    Rel Http3Engine.Examples.config s7 (clientDecoderTyped Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    Http3.handle s7 (.Decoder 2#u64 (.StreamCancel 0#u64)) = ok (.Err .Pending, s7) := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨s4, s6, s7, t4, t6, rel6, _, h7, rel7, refused, _⟩ := decoder_run exampleConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl rfl s hs
  exact ⟨s, s4, s6, s7, hs, t4, t6, rel6, h7, rel7, refused⟩

/-- A decoder instruction from a source the spec reads, taken through
`handle` when its successor fits: the engine steps to a state related to
`receiveDecoder a w (decoderInstr i)`. -/
theorem decoder_taken {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER} {a : Http3Engine.Connection}
    (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (i : fictionet_engine_http3.DecoderInstruction)
    (source : Http3Engine.ParserSource a w.val .decoder)
    (ready : Http3Engine.InputReady c a (.decoder w.val (decoderInstr i)))
    (quiet : (Http3Engine.receiveDecoder a w.val (decoderInstr i)).closed = false ∨
      (Http3Engine.receiveDecoder a w.val (decoderInstr i)).streams = a.streams)
    (bounded : Output.Bounded (capacity s.config) (Http3Engine.receiveDecoder a w.val (decoderInstr i))) :
    ∃ s', Http3.handle s (.Decoder w i) = ok (.Ok (), s') ∧
      Rel c s' (Http3Engine.receiveDecoder a w.val (decoderInstr i)) ∧
      Http3Engine.Step c a (.decoder w.val (decoderInstr i)) (Http3Engine.receiveDecoder a w.val (decoderInstr i)) := by
  have step := step_core h.toCore closed ready (Http3Engine.CoreStep.decoder a w.val (decoderInstr i) source) quiet
  obtain ⟨o, ho, hpre, hto⟩ := live_decoder h closed w i ready
  cases o with
  | none => exact absurd ⟨_, step⟩ hpre
  | some p =>
    obtain ⟨t, ch⟩ := p
    obtain ⟨_, charge, commit⟩ := hto _ rfl
    have he : EventRel (.Decoder w i) (.decoder w.val (decoderInstr i)) := rfl
    obtain ⟨s', hs', rel⟩ := handle_taken h closed he trivial ready ho charge commit bounded
    exact ⟨s', hs', rel, step⟩

/-- The client after a decoder-stream error on the peer's decoder stream. -/
def clientDecoderClosed (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.connectionError (clientDecoderTyped c n) .decoderStream

/-- A Section Acknowledgment on the peer's decoder stream: no section awaits
one, so H3_QPACK_DECODER_STREAM_ERROR. -/
theorem ack_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (x : U64) :
    Http3Engine.receiveDecoder (clientDecoderTyped c n) (3#u64 : U64).val (decoderInstr (.SectionAck x)) =
      clientDecoderClosed c n := by
  simp [Http3Engine.receiveDecoder, Http3Engine.applyDecoder, clientDecoderTyped, clientPeer,
    Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, decoderInstr, clientDecoderClosed]

/-- An Insert Count Increment on the peer's decoder stream: nothing was
inserted, so H3_QPACK_DECODER_STREAM_ERROR. -/
theorem increment_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (x : U64) :
    Http3Engine.receiveDecoder (clientDecoderTyped c n) (3#u64 : U64).val
      (decoderInstr (.InsertCountIncrement x)) = clientDecoderClosed c n := by
  simp only [Http3Engine.receiveDecoder, decoderInstr]
  have named : (clientDecoderTyped c n).peerDecoder = some (3#u64 : U64).val := rfl
  simp only [named, ne_eq, not_true_eq_false, ↓reduceIte]
  have none_ : Http3Engine.applyDecoder (clientDecoderTyped c n).qpack (.insertCountIncrement x.val) = none := by
    simp [Http3Engine.applyDecoder, clientDecoderTyped, clientPeer, Http3Engine.putStream, controlSent,
      controlOpened, Http3Engine.initial]
    omega
  rw [none_]
  rfl

theorem decoder_closed_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (clientDecoderClosed c n).closed = true ∧ (clientDecoderClosed c n).lower = [.close .decoderStream] ∧
    (clientDecoderClosed c n).streams = (clientDecoderTyped c n).streams ∧
    ((clientDecoderClosed c n).upper.map Output.upper).sum = 1 := by
  have q := quiet_client_decoder c n
  simp [clientDecoderClosed, Http3Engine.connectionError, Http3Engine.emit, q.lower, q.upper, Output.upper]

theorem decoder_closed_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (clientDecoderClosed c n) := by
  have q := quiet_client_decoder c n
  obtain ⟨-, hl, -, up⟩ := decoder_closed_facts c n
  have hd : Output.deferred (clientDecoderClosed c n) = 0 := by
    simp [Output.deferred, clientDecoderClosed, Http3Engine.connectionError, Http3Engine.emit, q.deferred,
      q.feedback]
  have ho : (clientDecoderClosed c n).qpack.outstanding = [] := by
    simp [clientDecoderClosed, Http3Engine.connectionError, Http3Engine.emit, q.outstanding]
  have m : Output.mandatoryCharge [Http3Engine.Lower.close .decoderStream] = 1 := rfl
  have ap : Output.applicationCharge [Http3Engine.Lower.close .decoderStream] = 0 := rfl
  have fl := floor.1
  have fu := floor.2.1
  have fi := floor.2.2.1
  unfold Output.startupCharge at fl
  unfold Output.receiveCharge at fu
  unfold Output.receiveItems at fi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl, ap]; exact Nat.zero_le _
  · rw [hl, m, hd]; omega
  · rw [up]; omega
  · refine ⟨by rw [ho]; simp [Http3Engine.outstandingStorage], ?_, ?_⟩
    · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
    · simp [clientDecoderClosed, Http3Engine.connectionError, Http3Engine.emit, q.upper]
      omega

/-- The decoder error runs (see the module header). -/
theorem decoder_error_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (client : c.role = .client) (early : n.earlyAttempted = false)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s4 s6 s7 s8 s9, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64] s4 ∧ Takes s4 [.PeerOpen 3#u64, .Prefix 3#u64 3#u64 false] s6 ∧
      Http3.handle s6 (.Decoder 3#u64 (.StreamCancel 0#u64)) = ok (.Ok (), s7) ∧ Rel c s7 (clientDecoderTyped c n) ∧
      Http3.handle s7 (.Decoder 3#u64 (.SectionAck 0#u64)) = ok (.Ok (), s8) ∧
      Rel c s8 (clientDecoderClosed c n) ∧
      Http3.handle s7 (.Decoder 3#u64 (.InsertCountIncrement 1#u64)) = ok (.Ok (), s9) ∧
      Rel c s9 (clientDecoderClosed c n) ∧
      (clientDecoderClosed c n).closed = true ∧ (clientDecoderClosed c n).lower = [.close .decoderStream] ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .peerOpen 3, .prefix 3 3 false,
          .decoder 3 (.streamCancel 0), .decoder 3 (.sectionAck 0)] (clientDecoderClosed c n) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .peerOpen 3, .prefix 3 3 false,
          .decoder 3 (.streamCancel 0), .decoder 3 (.insertCountIncrement 1)] (clientDecoderClosed c n) := by
  obtain ⟨s4, s6, s7, t4, t6, _, _, h7, rel7, _, run7⟩ :=
    decoder_run hc n setup attempted accepted remembered client early s started
  have q := quiet_client_decoder c n
  have pending : (clientDecoderTyped c n).earlyPending = false := by
    simp [clientDecoderTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened,
      Http3Engine.initial, early]
  have source : Http3Engine.ParserSource (clientDecoderTyped c n) (3#u64 : U64).val .decoder :=
    ⟨{ prefixRow with kind := .decoder }, by simp [clientDecoderTyped, Http3Engine.putStream], rfl, rfl⟩
  have ready : ∀ i, Http3Engine.InputReady c (clientDecoderTyped c n) (.decoder (3#u64 : U64).val i) := by
    intro i
    simp only [Http3Engine.InputReady, q.restart]
    exact Or.inr pending
  obtain ⟨mc, ml, ms, _⟩ := decoder_closed_facts c n
  obtain ⟨s8, h8, rel8, st8⟩ := decoder_taken rel7 q.closed 3#u64 (.SectionAck 0#u64) source (ready _)
    (by rw [ack_eq]; exact Or.inr ms) (by rw [ack_eq]; exact decoder_closed_bounded n rel7.floor)
  rw [ack_eq] at rel8 st8
  obtain ⟨s9, h9, rel9, st9⟩ := decoder_taken rel7 q.closed 3#u64 (.InsertCountIncrement 1#u64) source (ready _)
    (by rw [increment_eq]; exact Or.inr ms) (by rw [increment_eq]; exact decoder_closed_bounded n rel7.floor)
  rw [increment_eq] at rel9 st9
  have l1 := run_append run7 (.cons _ _ _ _ _ st8 (.nil _))
  have l2 := run_append run7 (.cons _ _ _ _ _ st9 (.nil _))
  exact ⟨s4, s6, s7, s8, s9, t4, t6, h7, rel7, h8, rel8, h9, rel9, mc, ml, l1, l2⟩

/-- The decoder error runs on the supported example client. -/
theorem example_decoder_error_run : ∃ (s s7 s8 s9 : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Rel Http3Engine.Examples.config s7
      (clientDecoderTyped Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    Http3.handle s7 (.Decoder 3#u64 (.SectionAck 0#u64)) = ok (.Ok (), s8) ∧
    Rel Http3Engine.Examples.config s8
      (clientDecoderClosed Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    Http3.handle s7 (.Decoder 3#u64 (.InsertCountIncrement 1#u64)) = ok (.Ok (), s9) ∧
    Rel Http3Engine.Examples.config s9
      (clientDecoderClosed Http3Engine.Examples.config Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨_, _, s7, s8, s9, _, _, _, rel7, h8, rel8, h9, rel9, _⟩ := decoder_error_run exampleConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl rfl s hs
  exact ⟨s, s7, s8, s9, hs, rel7, h8, rel8, h9, rel9⟩

#print axioms refused_no_step
#print axioms decoder_run
#print axioms example_decoder_run
#print axioms decoder_taken
#print axioms decoder_error_run
#print axioms example_decoder_error_run

end Http3EngineRefines

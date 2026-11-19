import Http3EngineRefines.SectionRuns
import Http3EngineRefines.Encoder

/-! # Witness run for encoder-stream instructions

`encoder_run`: a client that advertised a dynamic table sees the server open
stream `3` and type it as the peer's encoder stream (RFC 9204 section 4.2).
Set Dynamic Table Capacity `k`, for any `k` up to the advertised maximum, is
taken through `handle`: the decoder's table capacity becomes `k` (section
4.3.1) and nothing is sent. The same instruction on the client's own control
stream `2`, which the reader does not read, has no spec step, and `handle`
refuses it with the engine unchanged. From the typed state, a Duplicate
(section 4.3.4) names no entry of the empty table and closes the connection
with QPACK_ENCODER_STREAM_ERROR. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- The client after the server typed stream `3` as its encoder stream. -/
def clientEncoderTyped (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { Http3Engine.putStream (clientPeer c n) 3 { prefixRow with kind := .encoder } with peerEncoder := some 3 }

theorem client_encoder_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    Http3Engine.peerPrefix c (clientPeer c n) 3 2 false = clientEncoderTyped c n := by
  simp [Http3Engine.peerPrefix, clientPeer, clientEncoderTyped, Http3Engine.putStream, controlSent,
    controlOpened, Http3Engine.initial, prefixRow]

theorem quiet_client_encoder (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Quiet (clientEncoderTyped c n) :=
  let q := quiet_put (quiet_put (quiet_sent c n 2) 3 prefixRow) 3 { prefixRow with kind := .encoder }
  ⟨q.closed, q.restart, q.lower, q.upper, q.deferred, q.feedback, q.outstanding, q.pushes, q.sentGoaway⟩

theorem encoder_typed_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated)
    (pending : (controlSent c n 2).earlyPending = false) :
    Http3Engine.Step c (clientPeer c n) (.prefix 3 2 false) (clientEncoderTyped c n) := by
  rw [← client_encoder_eq n]
  refine Or.inl ⟨(quiet_put (quiet_sent c n 2) 3 prefixRow).closed, ?_, _, _,
    .core _ (.prefix _ 3 2 false (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
      ⟨prefixRow, ?_, rfl, rfl⟩), Or.inl rfl, ?_⟩
  · simp only [Http3Engine.InputReady, (quiet_put (quiet_sent c n 2) 3 prefixRow).restart]
    exact Or.inr (by simpa [clientPeer, Http3Engine.putStream] using pending)
  · simp [clientPeer, Http3Engine.putStream]
  · rw [client_encoder_eq n]; exact (close_quiet (quiet_client_encoder c n).closed).symm

/-- After Set Dynamic Table Capacity `k`. -/
def clientSized (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (k : Nat) : Http3Engine.Connection :=
  capacitySet (clientEncoderTyped c n) k

theorem sized_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {k : Nat}
    (pos : (Http3Engine.settingsValues c.localSettings).table ≠ 0)
    (le : k ≤ (Http3Engine.settingsValues c.localSettings).table) :
    Http3Engine.receiveEncoder c (clientEncoderTyped c n) 3 (.setCapacity k) = clientSized c n k := by
  simp [Http3Engine.receiveEncoder, Http3Engine.applyEncoder, clientEncoderTyped, clientSized, capacitySet,
    pos, le, Http3Engine.putStream]

theorem quiet_sized (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (k : Nat) :
    Quiet (clientSized c n k) :=
  let q := quiet_client_encoder c n
  ⟨q.closed, q.restart, q.lower, q.upper, q.deferred, q.feedback, q.outstanding, q.pushes, q.sentGoaway⟩

theorem encoder_source (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Http3Engine.ParserSource (clientEncoderTyped c n) 3 .encoder :=
  ⟨{ prefixRow with kind := .encoder }, by simp [clientEncoderTyped, Http3Engine.putStream], rfl, rfl⟩

theorem encoder_ready {c : Http3Engine.Config} (n : Http3Engine.Negotiated)
    (pending : (controlSent c n 2).earlyPending = false) (i : Http3Engine.EncoderInstr) :
    Http3Engine.InputReady c (clientEncoderTyped c n) (.encoder 3 i) := by
  simp only [Http3Engine.InputReady, (quiet_client_encoder c n).restart]
  exact Or.inr (by simpa [clientEncoderTyped, clientPeer, Http3Engine.putStream] using pending)

/-- The local control stream `2` is not read: an encoder instruction on it
has no step. -/
theorem control_no_encoder (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (k : Nat)
    (i : Http3Engine.EncoderInstr) :
    ¬ ∃ a', Http3Engine.Step c (clientSized c n k) (.encoder 2 i) a' := by
  exact no_step (fun a' hc => by
      cases hc with
      | encoder _ _ source =>
        obtain ⟨r, hr, hro, _⟩ := source
        simp [clientSized, capacitySet, clientEncoderTyped, clientPeer, Http3Engine.putStream, controlSent,
          controlOpened] at hr
        subst hr
        simp [controlRow] at hro) (by simp) (by simp)

/-- The encoder run (see the module header). -/
theorem encoder_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (client : c.role = .client) (early : n.earlyAttempted = false)
    (pos : cfg.table_capacity_bytes.val ≠ 0) (k : U64) (le : k.val ≤ cfg.table_capacity_bytes.val)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s4 s6 s7 s8, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64] s4 ∧
      Takes s4 [.PeerOpen 3#u64, .Prefix 3#u64 2#u64 false] s6 ∧ Rel c s6 (clientEncoderTyped c n) ∧
      (clientEncoderTyped c n).peerEncoder = some 3 ∧
      Http3.handle s6 (.Encoder 3#u64 (.SetCapacity k)) = ok (.Ok (), s7) ∧
      Rel c s7 (clientSized c n k.val) ∧ (clientSized c n k.val).qpack.decoding.capacity = k.val ∧
      (clientSized c n k.val).lower = [] ∧
      Http3.handle s7 (.Encoder 2#u64 (.SetCapacity k)) = ok (.Err .Pending, s7) ∧
      Http3.handle s6 (.Encoder 3#u64 (.Duplicate 0#u64)) = ok (.Ok (), s8) ∧
      Rel c s8 (Http3Engine.connectionError (clientEncoderTyped c n) .encoderStream) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .peerOpen 3, .prefix 3 2 false,
          .encoder 3 (.setCapacity k.val)] (clientSized c n k.val) := by
  have ht : (Http3Engine.settingsValues c.localSettings).table = cfg.table_capacity_bytes.val := hc.table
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
  have q6 := quiet_client_encoder c n
  have st6 := encoder_typed_step n pending
  have un6 : ∀ a', Http3Engine.Step c (clientPeer c n) (.prefix 3 2 false) a' → a' = clientEncoderTyped c n :=
    quiet_unique q5 q6 (fun m hm => by cases hm; exact client_encoder_eq n) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)
  obtain ⟨s6, h6, rel6⟩ := take rel5 (ev := .Prefix 3#u64 2#u64 false) rfl st6 un6 (fun _ => quiet_bounded q6 _)
  -- Set Dynamic Table Capacity k
  have q7 := quiet_sized c n k.val
  have e7 := sized_eq (c := c) n (k := k.val) (by rw [ht]; exact pos) (by rw [ht]; exact le)
  have cs7 : Http3Engine.CoreStep c (clientEncoderTyped c n) (.encoder 3 (.setCapacity k.val))
      (clientSized c n k.val) := by
    rw [← e7]; exact .encoder _ 3 _ (encoder_source c n)
  have st7 : Http3Engine.Step c (clientEncoderTyped c n) (.encoder 3 (.setCapacity k.val)) (clientSized c n k.val) :=
    Or.inl ⟨q6.closed, encoder_ready n pending _, _, _, .core _ cs7, Or.inl rfl, (close_quiet q7.closed).symm⟩
  have un7 : ∀ a', Http3Engine.Step c (clientEncoderTyped c n) (.encoder 3 (.setCapacity k.val)) a' →
      a' = clientSized c n k.val :=
    quiet_unique q6 q7 (fun m hm => by cases hm; exact e7) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  obtain ⟨s7, h7, rel7⟩ := take rel6 (ev := .Encoder 3#u64 (.SetCapacity k)) rfl st7 un7
    (fun _ => quiet_bounded q7 _)
  -- Duplicate 0 names no entry
  have e8 : Http3Engine.receiveEncoder c (clientEncoderTyped c n) 3 (.duplicate 0) =
      Http3Engine.connectionError (clientEncoderTyped c n) .encoderStream := by
    simp [Http3Engine.receiveEncoder, Http3Engine.applyEncoder, clientEncoderTyped, Http3Engine.nameReference,
      Http3Engine.putStream, clientPeer, controlSent, controlOpened, Http3Engine.initial, ht, pos]
  have cs8 : Http3Engine.CoreStep c (clientEncoderTyped c n) (.encoder 3 (.duplicate 0))
      (Http3Engine.connectionError (clientEncoderTyped c n) .encoderStream) := by
    rw [← e8]; exact .encoder _ 3 _ (encoder_source c n)
  have ready8 := encoder_ready (c := c) n pending (.duplicate 0)
  obtain ⟨o8, ho8, hp8, hto8⟩ := live_encoder rel6 q6.closed 3#u64 (.Duplicate 0#u64) ready8
  obtain ⟨s8, h8, rel8⟩ : ∃ s8, Http3.handle s6 (.Encoder 3#u64 (.Duplicate 0#u64)) = ok (.Ok (), s8) ∧
      Rel c s8 (Http3Engine.connectionError (clientEncoderTyped c n) .encoderStream) := by
    cases o8 with
    | none =>
      exact absurd ⟨_, step_core rel6.toCore q6.closed ready8 cs8
        (Or.inr (by simp [Http3Engine.connectionError, Http3Engine.emit]))⟩ hp8
    | some p =>
      obtain ⟨_, charge, commit⟩ := hto8 _ rfl
      have e8' : Http3Engine.receiveEncoder c (clientEncoderTyped c n) (3#u64).val
          (encoderInstr (.Duplicate 0#u64)) = Http3Engine.connectionError (clientEncoderTyped c n) .encoderStream :=
        e8
      rw [e8'] at charge commit
      exact handle_taken (ev := .Encoder 3#u64 (.Duplicate 0#u64)) (e := .encoder 3 (.duplicate 0))
        rel6 q6.closed rfl trivial ready8 ho8 charge commit
        (quiet_error_bounded q6 _ rel6.floor)
  have refused := refused_no_step rel7 (ev := .Encoder 2#u64 (.SetCapacity k))
    (e := .encoder 2 (.setCapacity k.val)) rfl (control_no_encoder c n k.val _)
  have hw : Output.world (.encoder 2 (.setCapacity k.val)) = false := rfl
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at refused
  exact ⟨s4, s6, s7, s8, t4, .cons _ _ _ _ _ h5 (.cons _ _ _ _ _ h6 (.nil _)), rel6, rfl, h7, rel7,
    by simp [clientSized, capacitySet, Http3Engine.Table.resize], q7.lower, refused, h8, rel8,
    run_append run4 (.cons _ _ _ _ _ st5 (.cons _ _ _ _ _ st6 (.cons _ _ _ _ _ st7 (.nil _))))⟩

/-- The example client with a dynamic table of 34 octets (one entry, RFC
9204 section 3.2.1), beside the example's reserved setting and field
section limit. Three settings make the startup charge 11, so the mandatory
capacity is 12 and the command queue 13. -/
def tableClientConfig : Http3Engine.Config :=
  { Http3Engine.Examples.config with localSettings := [⟨0x21, 0⟩, ⟨6, 16384⟩, ⟨1, 34⟩] }

def exampleTableClientConfig : fictionet_engine_http3.Config :=
  { exampleConfig with
    decoder_required := true
    settings_count := 3#u64
    capacity := { exampleConfig.capacity with mandatory := 12#u64 }
    table_capacity_bytes := 34#u64 }

theorem exampleTableClientConfig_rel : ConfigRel exampleTableClientConfig tableClientConfig where
  role := rfl
  decoder := by decide
  settings := rfl
  fieldMax := by decide
  maxBidirectional := rfl
  bidirectionalCredit := rfl
  maxUnidirectional := rfl
  unidirectionalCredit := rfl
  pushWait := rfl
  idleTimeout := rfl
  rememberedPushes := rfl
  unknownBytes := rfl
  localStreams := rfl
  idempotent := by simp [Http3Engine.Examples.config, tableClientConfig, exampleTableClientConfig, exampleConfig]
  table := by decide
  blocked := by decide

theorem example_table_client_new : ∃ s : Engine 1030#usize 13#usize 16#usize,
    Http3.new 1030#usize 13#usize 16#usize exampleTableClientConfig noSetup = ok (some s) := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := 1030#usize) (LOWER := 13#usize) (UPPER := 16#usize)
    exampleTableClientConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered
  cases o with
  | some s => exact ⟨s, ho⟩
  | none =>
    exfalso
    apply hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ScalarValid, tableClientConfig, Http3Engine.Examples.config]
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨?_, ?_, ?_, by decide, by decide⟩
      · simp [Output.startupCharge, capacity, exampleTableClientConfig, exampleConfig, tableClientConfig,
          Http3Engine.Examples.config]
      · simp only [Output.receiveCharge, capacity, exampleTableClientConfig, exampleConfig]
        decide
      · simp only [Output.receiveItems, capacity, exampleTableClientConfig, exampleConfig]
        decide
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩

/-- The encoder run on the example table client: Set Dynamic Table Capacity
34 makes the decoder's capacity 34; Duplicate 0 closes. -/
theorem example_encoder_run : ∃ (s s4 s6 s7 s8 : Engine 1030#usize 13#usize 16#usize),
    Http3.new 1030#usize 13#usize 16#usize exampleTableClientConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
      .Drain 2#u64 0#u64] s4 ∧
    Takes s4 [.PeerOpen 3#u64, .Prefix 3#u64 2#u64 false] s6 ∧
    Http3.handle s6 (.Encoder 3#u64 (.SetCapacity 34#u64)) = ok (.Ok (), s7) ∧
    Rel tableClientConfig s7 (clientSized tableClientConfig Http3Engine.Examples.negotiated 34) ∧
    (clientSized tableClientConfig Http3Engine.Examples.negotiated 34).qpack.decoding.capacity = 34 ∧
    Http3.handle s6 (.Encoder 3#u64 (.Duplicate 0#u64)) = ok (.Ok (), s8) ∧
    Rel tableClientConfig s8
      (Http3Engine.connectionError (clientEncoderTyped tableClientConfig Http3Engine.Examples.negotiated)
        .encoderStream) := by
  obtain ⟨s, hs⟩ := example_table_client_new
  obtain ⟨s4, s6, s7, s8, t4, t6, _, _, h7, rel7, cap7, _, _, h8, rel8, _⟩ := encoder_run
    exampleTableClientConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl rfl
    (by decide) 34#u64 (by decide) s hs
  exact ⟨s, s4, s6, s7, s8, hs, t4, t6, h7, rel7, cap7, h8, rel8⟩

#print axioms encoder_run
#print axioms example_encoder_run

end Http3EngineRefines

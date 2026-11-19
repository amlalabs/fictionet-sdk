import Http3EngineRefines.FrameRuns
import Http3EngineRefines.DataChunk

/-! # Witness run: DATA as the first frame on the peer's control stream

`client_data_run`: from the engine `new` returns, through `handle`, a client
types the server's control stream `3` and then takes five octets of DATA
payload on it before any SETTINGS. The connection closes with
H3_MISSING_SETTINGS (RFC 9114 sections 6.2.1 and 7.2.1): the engine ends
related to `clientMissing`, and the spec's `Run` from `initial` ends there
too, through `dataChunk`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- A DATA chunk `handle` takes: from a related live state, a chunk the
spec steps on whose successor keeps the connection open or the rows
unchanged and fits the capacity. -/
theorem data_taken {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER} {a : Http3Engine.Connection}
    (h : Rel c s a) (closed : a.closed = false) (w n : U64) (bytes : Http3Engine.Bytes)
    (hlen : bytes.length = n.val) (ready : Http3Engine.InputReady c a (.dataChunk w.val bytes))
    (core : Http3Engine.CoreStep c a (.dataChunk w.val bytes)
      (Http3Engine.receiveFrame c a w.val (.data bytes) false false false))
    (quiet : (Http3Engine.receiveFrame c a w.val (.data bytes) false false false).closed = false ∨
      (Http3Engine.receiveFrame c a w.val (.data bytes) false false false).streams = a.streams)
    (bounded : Output.Bounded (capacity s.config)
      (Http3Engine.receiveFrame c a w.val (.data bytes) false false false)) :
    ∃ s', Http3.handle s (.DataChunk w n) = ok (.Ok (), s') ∧
      Rel c s' (Http3Engine.receiveFrame c a w.val (.data bytes) false false false) ∧
      Http3Engine.Step c a (.dataChunk w.val bytes)
        (Http3Engine.receiveFrame c a w.val (.data bytes) false false false) := by
  have step := step_core h.toCore closed ready core quiet
  obtain ⟨o, ho, hpre, hto⟩ := live_data_chunk h closed w n bytes hlen ready
  cases o with
  | none => exact absurd ⟨_, step⟩ hpre
  | some p =>
    obtain ⟨t, ch⟩ := p
    obtain ⟨_, charge, commit⟩ := hto _ rfl
    have he : EventRel (.DataChunk w n) (.dataChunk w.val bytes) := ⟨bytes, hlen, rfl⟩
    obtain ⟨s', hs', rel⟩ := handle_taken h closed he trivial ready ho charge commit bounded
    exact ⟨s', hs', rel, step⟩

/-- Five octets of DATA payload. -/
def dataPayload : Http3Engine.Bytes := List.replicate 5 0

theorem u5 : (5#u64 : U64).val = 5 := by simp

/-- DATA before SETTINGS on the client's view of the server's control
stream is H3_MISSING_SETTINGS. -/
theorem client_data_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Http3Engine.receiveFrame c (clientTyped c n) 3 (.data dataPayload) false false false = clientMissing c n := by
  rw [data_control dataPayload (client_typed_row c n) rfl rfl]
  simp [peerControlRow, prefixRow, clientMissing]

/-- DATA as the first frame on the control stream closes the connection
with H3_MISSING_SETTINGS. -/
theorem client_data_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (client : c.role = .client) (early : n.earlyAttempted = false)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s6 s7, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s6 ∧ Rel c s6 (clientTyped c n) ∧
      Http3.handle s6 (.DataChunk 3#u64 5#u64) = ok (.Ok (), s7) ∧
      Rel c s7 (clientMissing c n) ∧ (clientMissing c n).closed = true ∧
      (clientMissing c n).lower = [.close .missingSettings] ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .peerOpen 3, .prefix 3 0 false,
          .dataChunk 3 dataPayload]
        (clientMissing c n) := by
  obtain ⟨_, s6, _, _, _, _, t6, run6, rel6, _⟩ :=
    client_run hc n setup attempted accepted remembered client early s started
  have q6 := quiet_client_typed c n
  have pending : (clientTyped c n).earlyPending = false := by
    simp [clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, early]
  have ready6 : Http3Engine.InputReady c (clientTyped c n) (.dataChunk (3#u64).val dataPayload) := by
    simp [Http3Engine.InputReady, q6.restart, pending]
  have hvar : Http3Engine.VarInt dataPayload.length := by
    simp [dataPayload, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]
  have dready : Http3Engine.DataReady (clientTyped c n) (3#u64).val := fun r hr => by
    rw [u3, client_typed_row] at hr; cases hr
    refine ⟨by simp [peerControlRow, prefixRow], fun p hp => ?_⟩
    simp [peerControlRow] at hp
  have core := Http3Engine.CoreStep.dataChunk (c := c) (clientTyped c n) (3#u64).val dataPayload hvar
    ⟨_, by rw [u3]; exact client_typed_row c n, rfl, Or.inl rfl⟩ dready
  obtain ⟨mc, ml, ms, _⟩ := client_missing_facts c n
  obtain ⟨s7, h7, rel7, st7⟩ := data_taken rel6 q6.closed 3#u64 5#u64 dataPayload (by simp [dataPayload])
    ready6 core
    (by rw [u3, client_data_eq]; exact Or.inr ms)
    (by rw [u3, client_data_eq]; exact client_missing_bounded n rel6.floor)
  rw [u3, client_data_eq] at rel7 st7
  exact ⟨s6, s7, t6, rel6, h7, rel7, mc, ml, run_append run6 (.cons _ _ _ _ _ st7 (.nil _))⟩

/-- The example client closes with H3_MISSING_SETTINGS on DATA before
SETTINGS. -/
theorem example_client_data_run : ∃ (s s6 s7 : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
      .Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s6 ∧
    Http3.handle s6 (.DataChunk 3#u64 5#u64) = ok (.Ok (), s7) ∧
    Rel Http3Engine.Examples.config s7 (clientMissing Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    (clientMissing Http3Engine.Examples.config Http3Engine.Examples.negotiated).lower = [.close .missingSettings] := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨s6, s7, t, _, h7, rel7, _, ml, _⟩ := client_data_run exampleConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl rfl s hs
  exact ⟨s, s6, s7, hs, t, h7, rel7, ml⟩

#print axioms client_data_run
#print axioms example_client_data_run

end Http3EngineRefines

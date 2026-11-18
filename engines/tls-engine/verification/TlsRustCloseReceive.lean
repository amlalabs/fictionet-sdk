import TlsRustDelivery

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control delivery read record transport write
open fictionet_core.piece (Piece)
open TlsRust.Delivery (Endpoint classify_close deliver_close receive_content_defers)
open TlsEngine (Config Codec Crypto State Deliver ReceiveRecord Good recordChecks contentChecks
  Step Transition ReadsRecords)

namespace TlsRust.CloseReceive

def effect (payload : Piece B → Tls.Bytes) : Received B → TlsEngine.Effect
  | .Application piece => .application (payload piece) false
  | .EarlyApplication piece => .application (payload piece) true
  | .PeerAlert description => .peerAlert (byte description)
  | .CleanEnd => .cleanEnd

def closed (c : State) : State :=
  { c with readClosed := true, incomingFragment := [] }

def effects : List TlsEngine.Effect := [.peerAlert 0, .cleanEnd]

private theorem good_content (w : Codec) (cfg : Config) (c : State) (level : UInt8)
    (noFragment : c.incomingFragment = []) :
    Good (contentChecks w cfg c 21 [level, 0]) := by
  simp [Good, contentChecks, noFragment, TlsEngine.decodeAlert]

private theorem deliver_unique (w : Codec) (k : Crypto) (cfg : Config) (c d : State)
    (level : UInt8) (out : List TlsEngine.Effect) (noFragment : c.incomingFragment = [])
    (delivery : Deliver w k cfg c 21 [level, 0] d out) :
    d = closed c ∧ out = effects := by
  have good := good_content w cfg c level noFragment
  have noFault := (TlsEngine.fault_eq_none _).mpr good
  cases delivery with
  | canceledData _ _ _ nonAlert => exact (nonAlert rfl).elim
  | closure => exact ⟨rfl, rfl⟩
  | canceled _ a _ decoded canceled =>
    have exactAlert : a = ⟨level, 0⟩ := by simpa [TlsEngine.decodeAlert] using decoded.symm
    subst a
    exact ((by decide : (0 : UInt8) ≠ 90) canceled).elim
  | fatal _ a _ decoded nonClose _ =>
    have exactAlert : a = ⟨level, 0⟩ := by simpa [TlsEngine.decodeAlert] using decoded.symm
    subst a
    exact (nonClose rfl).elim
  | rejected _ _ _ _ _ _ rejected _ =>
    rw [noFault] at rejected
    contradiction

private theorem record_checks (cfg : Config) (c : State) (version : UInt16) (level : UInt8)
    (unprotected : (TlsEngine.readTraffic cfg c).epoch = .plaintext) :
    Good (recordChecks cfg c ⟨21, version, [level, 0]⟩) := by
  simp [Good, recordChecks, unprotected]

private theorem record_unique (w : Codec) (k : Crypto) (cfg : Config) (c d : State)
    (version : UInt16) (level : UInt8) (out : List TlsEngine.Effect)
    (unprotected : (TlsEngine.readTraffic cfg c).epoch = .plaintext)
    (noFragment : c.incomingFragment = [])
    (sequence : (TlsEngine.readTraffic cfg c).sequence < 2 ^ 64)
    (received : ReceiveRecord w k cfg c ⟨21, version, [level, 0]⟩ d out) :
    d = closed c ∧ out = effects := by
  have noFault := (TlsEngine.fault_eq_none _).mpr (record_checks cfg c version level unprotected)
  cases received with
  | plain _ _ _ _ _ _ delivery => exact deliver_unique w k cfg _ _ level _ noFragment delivery
  | badHeader _ _ _ _ bad _ _ =>
    rw [noFault] at bad
    contradiction
  | skip _ skip _ _ _ => exact ((by decide : (21 : UInt8) ≠ 23) skip.2.2.2.2.2.1).elim
  | skipExceeded _ _ _ skip _ _ _ _ =>
    exact ((by decide : (21 : UInt8) ≠ 23) skip.2.2.2.2.2.1).elim
  | exhausted _ _ _ exhausted _ => exact (Nat.not_le_of_gt sequence exhausted).elim
  | ccs => exact ((by decide : (21 : UInt8) ≠ 20) (by assumption)).elim
  | encrypted | badMac | handshakeAlert | badHandshakeAlert | badInner =>
    exact ((by decide : (21 : UInt8) ≠ 23) (by assumption)).elim

private theorem no_room (w : Codec) (k : Crypto) (cfg : Config) (spec : TlsEngine.Endpoint)
    (wire : Tls.Bytes) (version : UInt16) (level : UInt8)
    (decoded : TlsEngine.decodeRecord wire = .ok ⟨21, version, [level, 0]⟩)
    (unprotected : (TlsEngine.readTraffic cfg spec.connection).epoch = .plaintext)
    (sequence : (TlsEngine.readTraffic cfg spec.connection).sequence < 2 ^ 64)
    (noFragment : spec.connection.incomingFragment = [])
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (full : ¬ spec.output.length + 2 ≤ cfg.outputLimit) :
    ∀ target, ¬ Transition w k cfg spec (.input (.record wire)) .silent target := by
  intro target step
  cases step with
  | input _ _ _ _ _ moved capacity =>
    cases moved with
    | ignored _ inactive => simp_all
    | malformedRecord _ _ _ _ _ _ _ failed _ => rw [decoded] at failed; contradiction
    | receive _ _ raw _ _ _ _ parsed taken =>
      have same := Except.ok.inj (parsed.symm.trans decoded)
      subst raw
      obtain ⟨rfl, rfl⟩ := record_unique w k cfg _ _ version level _ unprotected noFragment sequence taken
      exact full (by simpa [closed, active, effects] using capacity)

variable {A B S P : Type} {T N : Usize}
  {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A (Receive S)) → tickets.Tickets P T → State → Prop}
  {view : Piece B → Tls.Bytes} {cfg : Config}
  {rust : Endpoint B A S P T N} {spec : TlsEngine.Endpoint}

/-- From a staged cleartext close_notify, public receive takes exactly the
spec closure when both effects fit. Without room no spec record step is
enabled, and the call returns the original owner and unchanged endpoint.
The payload and raw frame equations are the admission-stage obligations. -/
theorem plaintext_close_step (w : Codec) (k : Crypto) (inst : Aead A)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (rep : Control.Related octets rest (effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : ReadsRecords cfg spec.connection)
    (wire : Piece B) (visible : Slice U8) (scratch : RecordScratch) (ready : RecordPreview B)
    (previewed : TransportSessionConnectionBWriteAReadPTOutputN.preview_record inst reader rust wire scratch =
      ok (.Ready ready, rust)) (owner : ready.original = wire)
    (version : UInt16) (level : U8) (payload : Slice U8)
    (decoded : TlsEngine.decodeRecord (bytes visible) = .ok ⟨21, version, [byte level, 0]⟩)
    (peeked : ready.payload = ok payload) (shape : payload.val = [level, 0#u8])
    (kind : ready.content.kind = 21#u8) (key : ready.content.opened_with = .Plaintext)
    (unprotected : (TlsEngine.readTraffic cfg spec.connection).epoch = .plaintext)
    (sequence : (TlsEngine.readTraffic cfg spec.connection).sequence < 2 ^ 64)
    (noFragment : spec.connection.incomingFragment = [])
    (fragment : (alloc.vec.Vec.deref session.state.state.state.state.receiver.fragments.buffer).val = [])
    (retained : rest session.state.state session.tickets spec.connection →
      rest session.state.state session.tickets (closed spec.connection)) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
        reader writer inst rust wire scratch = ok (result, next) ∧
      match result with
      | .Taken _ => ∃ target, Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets rest (effect view) cfg next target
      | .Blocked returned _ => returned = wire ∧ next = rust ∧
          ∀ target, ¬ Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Handshake _ => False := by
  have live := rep.2.2.1.2
  simp only [opened] at live
  have classified := classify_close session.state.state.state.state session.state.progress
    ready.content.opened_with payload level shape fragment
  rw [← kind] at classified
  have outputRoom := Control.output_room rep 2#usize
  by_cases fits : spec.output.length + 2 ≤ cfg.outputLimit
  · obtain ⟨capacity, enough, ⟨clock, _⟩, items, pending, listed, cursor⟩ := rep
    have room : items.length + 2 ≤ N.val := by
      rw [capacity, listed, List.length_map] at fits
      exact fits
    have committed : ReadAReceive.commit inst session.state.state.state ready.content.opened_with =
        ok session.state.state.state := by rw [key]; rfl
    obtain ⟨next, ran, shut, now, cursorSame, queued⟩ := deliver_close (reader := reader) (writer := writer)
      ready session opened payload peeked classified _ committed items pending room (by simpa [fits] using outputRoom)
    refine ⟨.Taken ready.scratch, next, ?_, ⟨closed spec.connection, spec.output ++ effects⟩, ?_, ?_⟩
    · simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, previewed, ran]
    · have delivery : Deliver w k cfg spec.connection 21 [byte level, 0] (closed spec.connection) effects :=
        .closure _ _ ⟨byte level, 0⟩ (good_content w cfg _ _ noFragment) rfl rfl
      have receive : ReceiveRecord w k cfg spec.connection ⟨21, version, [byte level, 0]⟩
          (closed spec.connection) effects :=
        .plain _ _ _ _ (by change (21 : UInt8) ≠ 20; decide)
          (record_checks cfg _ _ _ unprotected) unprotected delivery
      have taken := Step.receive (w := w) (k := k) (cfg := cfg) spec.connection (closed spec.connection)
        (bytes visible) _ effects live.1 live.2.1 reading decoded receive
      simpa [closed, live.1] using
        (Transition.input _ _ spec.output _ _ taken (by simpa [closed, live.1, effects] using fits))
    · refine ⟨capacity, enough, ⟨by simpa [closed, now] using clock, ?_⟩, _, queued, ?_, ?_⟩
      · rw [shut]
        obtain ⟨side, first, client, server, closedWrite, exp, restHolds⟩ := live.2.2
        exact ⟨live.1, rfl, side, first, client, server, closedWrite, exp, retained restHolds⟩
      · simp [listed, TransportProofs.effect, Control.output, effect, effects, byte]
      · simpa [closed, cursorSame] using cursor
  · have ran := receive_content_defers (writer := writer) wire scratch ready previewed owner
      session opened payload peeked .Close classified (by intro h; cases h)
      2#usize rfl (by simpa [fits] using outputRoom)
    exact ⟨.Blocked wire ready.scratch, rust, ran, rfl, rfl,
      no_room w k cfg spec _ version (byte level) decoded unprotected sequence noFragment live.1 live.2.1 fits⟩

#print axioms plaintext_close_step

end TlsRust.CloseReceive

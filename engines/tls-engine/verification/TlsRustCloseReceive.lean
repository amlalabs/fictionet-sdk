import TlsRustDelivery

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control delivery read record transport write
open fictionet_core.piece (Piece)
open TlsRust.Delivery (Endpoint classify_close deliver_close receive_content_defers)
open TlsRust.RecordIntake (deliveryState)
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

/-- A well-formed close_notify with no buffered handshake bytes has one
delivery result, with the read half closed and the notifications ordered. -/
theorem close_delivery_exact (w : Codec) (k : Crypto) (cfg : Config) (c d : State)
    (level : UInt8) (out : List TlsEngine.Effect) (noFragment : c.incomingFragment = [])
    (delivery : Deliver w k cfg c 21 [level, 0] d out) :
    d = closed c ∧ out = effects := by
  have good := good_content w cfg c level noFragment
  have noFault := (TlsEngine.fault_eq_none _).mpr good
  cases delivery with
  | canceledData _ _ _ nonAlert => exact (nonAlert rfl).elim
  | canceledRejected _ _ _ _ _ _ nonAlert => exact (nonAlert rfl).elim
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
  | plain _ _ _ _ _ _ delivery => exact close_delivery_exact w k cfg _ _ level _ noFragment delivery
  | badHeader _ _ _ _ bad _ _ =>
    rw [noFault] at bad
    contradiction
  | skip _ skip _ _ _ => exact ((by decide : (21 : UInt8) ≠ 23) skip.2.2.2.2.2.1).elim
  | skipExceeded _ _ _ skip _ _ _ _ =>
    exact ((by decide : (21 : UInt8) ≠ 23) skip.2.2.2.2.2.1).elim
  | exhausted _ _ _ exhausted _ => exact (Nat.not_le_of_gt sequence exhausted).elim
  | ccs => exact ((by decide : (21 : UInt8) ≠ 20) (by assumption)).elim
  | encrypted | badMac | badInner =>
    exact ((by decide : (21 : UInt8) ≠ 23) (by assumption)).elim

/-- A checked plaintext record has precisely the receive results of
delivering its fragment. -/
theorem plaintext_receive_iff (w : Codec) (k : Crypto) (cfg : Config) (c d : State)
    (raw : Tls.TLSPlaintext) (out : List TlsEngine.Effect)
    (nonCcs : raw.ctype ≠ 20) (good : Good (recordChecks cfg c raw))
    (unprotected : (TlsEngine.readTraffic cfg c).epoch = .plaintext)
    (sequence : (TlsEngine.readTraffic cfg c).sequence < 2 ^ 64) :
    ReceiveRecord w k cfg c raw d out ↔ Deliver w k cfg c raw.ctype raw.fragment d out := by
  have noFault := (TlsEngine.fault_eq_none _).mpr good
  have notApp : raw.ctype ≠ 23 :=
    good (((TlsEngine.readTraffic cfg c).epoch = .plaintext → raw.ctype ≠ 23), 10)
      (by simp [recordChecks]) unprotected
  constructor
  · intro received
    cases received
    case ccs => exact (nonCcs (by assumption)).elim
    case plain => assumption
    case encrypted => exact (notApp (by assumption)).elim
    case badHeader =>
      obtain ⟨_, bad⟩ : ∃ a, TlsEngine.fault (recordChecks cfg c raw) = some a := ⟨_, by assumption⟩
      rw [noFault] at bad
      contradiction
    case badMac => exact (notApp (by assumption)).elim
    case badInner => exact (notApp (by assumption)).elim
    case skip =>
      have skip : TlsEngine.Skippable cfg c raw := by assumption
      exact (notApp skip.2.2.2.2.2.1).elim
    case skipExceeded =>
      have skip : TlsEngine.Skippable cfg c raw := by assumption
      exact (notApp skip.2.2.2.2.2.1).elim
    case exhausted =>
      have ended : 2 ^ 64 ≤ (TlsEngine.readTraffic cfg c).sequence := by assumption
      exact (Nat.not_le_of_gt sequence ended).elim
  · exact fun delivered => .plain _ _ _ _ nonCcs good unprotected delivered

private theorem no_room (w : Codec) (k : Crypto) (cfg : Config) (spec : TlsEngine.Endpoint)
    (wire : Tls.Bytes) (raw : Tls.TLSPlaintext) (level : UInt8) (prepared : State)
    (decoded : TlsEngine.decodeRecord wire = .ok raw)
    (noFragment : prepared.incomingFragment = []) (stillActive : prepared.failed = false)
    (receive : ∀ d out, ReceiveRecord w k cfg spec.connection raw d out →
      Deliver w k cfg prepared 21 [level, 0] d out)
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (full : ¬ spec.output.length + 2 ≤ cfg.outputLimit) :
    ∀ target, ¬ Transition w k cfg spec (.input (.record wire)) .silent target := by
  intro target step
  cases step with
  | input _ _ _ _ _ moved capacity =>
    cases moved with
    | ignored _ inactive => simp_all
    | malformedRecord _ _ _ _ _ _ _ failed _ => rw [decoded] at failed; contradiction
    | receive _ _ parsedRaw _ _ _ _ parsed taken =>
      have same := Except.ok.inj (parsed.symm.trans decoded)
      subst parsedRaw
      obtain ⟨rfl, rfl⟩ := close_delivery_exact w k cfg prepared _ level _ noFragment (receive _ _ taken)
      exact full (by simpa [TlsEngine.queueAfter, closed, stillActive, effects] using capacity)

/-- Preparing a delivery advances only the selected read state and ends
the rejected early-data skip window when a protected record opens. -/
theorem prepared_read_state (cfg : Config) (c : State) (key : OpenedWith) :
    ∃ read early ended, deliveryState cfg c key = { c with read := read, earlyRead := early, earlySkipEnded := ended } := by
  cases key with
  | Plaintext => exact ⟨_, _, _, rfl⟩
  | Regular | Early =>
    simp only [deliveryState, TlsEngine.bumpRead]
    split <;> exact ⟨_, _, _, rfl⟩

variable {A B S P : Type} {T N : Usize}
  {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A (Receive S)) → tickets.Tickets P T → State → Prop}
  {view : Piece B → Tls.Bytes} {cfg : Config}
  {rust : Endpoint B A S P T N} {spec : TlsEngine.Endpoint}

/-- Public receive closes the read half only when both notification
effects fit. The decoded, authenticated record determines the delivery
prestate and its consumed nonce. Without room the original input and
endpoint are returned and there is no spec transition. -/
theorem close_step_after_open (w : Codec) (k : Crypto) (inst : Aead A)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (rep : Control.Related octets rest (effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : ReadsRecords cfg spec.connection)
    (wire : Piece B) (visible : Slice U8) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust))
    (restored : ¬ spec.output.length + 2 ≤ cfg.outputLimit →
      TransportSessionConnectionBWriteAReadPTOutputN.restore (Receive S) P (Received B) T N
        inst reader writer ready.wire ready.saved = ok wire)
    (raw : Tls.TLSPlaintext) (level : U8) (payload : Slice U8)
    (decoded : TlsEngine.decodeRecord (bytes visible) = .ok raw)
    (peeked : ready.payload reader = ok payload) (shape : payload.val = [level, 0#u8])
    (kind : ready.content.kind = 21#u8)
    (receive : ∀ d out, ReceiveRecord w k cfg spec.connection raw d out ↔
      Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with) 21 [byte level, 0] d out)
    (advanced : Read A (Receive S))
    (committed : ReadAReceive.commit inst session.state.state.state ready.content.opened_with = ok advanced)
    (noFragment : spec.connection.incomingFragment = [])
    (fragment : (alloc.vec.Vec.deref session.state.state.state.state.receiver.fragments.buffer).val = [])
    (retained : rest session.state.state session.tickets spec.connection →
      rest { session.state.state with state := advanced } session.tickets
        (closed (deliveryState cfg spec.connection ready.content.opened_with))) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
        reader writer inst rust wire = ok (result, next) ∧
      match result with
      | .Taken => ∃ target, Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets rest (effect view) cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧
          ∀ target, ¬ Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Handshake _ => False := by
  have live := rep.2.2.1.2
  simp only [opened] at live
  let prepared := deliveryState cfg spec.connection ready.content.opened_with
  obtain ⟨_, _, _, specRead⟩ := prepared_read_state cfg spec.connection ready.content.opened_with
  change prepared = _ at specRead
  have stillActive : prepared.failed = false := by simpa only [specRead] using live.1
  have emptyFragment : prepared.incomingFragment = [] := by simpa only [specRead] using noFragment
  have classified := classify_close session.state.state.state.state session.state.progress
    ready.content.opened_with payload level shape fragment
  rw [← kind] at classified
  have outputRoom := Control.output_room rep 2#usize
  by_cases fits : spec.output.length + 2 ≤ cfg.outputLimit
  · obtain ⟨capacity, enough, ⟨clock, _⟩, items, pending, listed, cursor⟩ := rep
    have room : items.length + 2 ≤ N.val := by
      rw [capacity, listed, List.length_map] at fits
      exact fits
    obtain ⟨next, ran, shut, now, cursorSame, queued⟩ := deliver_close (reader := reader) (writer := writer)
      ready session opened payload peeked classified _ committed items pending room (by simpa [fits] using outputRoom)
    refine ⟨.Taken, next, ?_, ⟨closed prepared, spec.output ++ effects⟩, ?_, ?_⟩
    · simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged, ran]
    · have delivery : Deliver w k cfg prepared 21 [byte level, 0] (closed prepared) effects :=
        .closure _ _ ⟨byte level, 0⟩ (good_content w cfg _ _ emptyFragment) rfl rfl
      have taken := Step.receive (w := w) (k := k) (cfg := cfg) spec.connection (closed prepared)
        (bytes visible) _ effects live.1 live.2.1 reading decoded ((receive _ _).mpr delivery)
      simpa [TlsEngine.queueAfter, closed, stillActive] using
        (Transition.input _ _ spec.output _ _ taken
          (by simpa [TlsEngine.queueAfter, closed, stillActive, effects] using fits))
    · refine ⟨capacity, enough, ⟨by simpa only [closed, now, specRead] using clock, ?_⟩, _, queued, ?_, ?_⟩
      · rw [shut]
        obtain ⟨side, first, client, server, closedWrite, reply, exp, restHolds⟩ := live.2.2
        refine ⟨stillActive, rfl, side, ?_, ?_, ?_, ?_, ?_, ?_, retained restHolds⟩
        · simpa only [closed, specRead] using first
        · simpa only [closed, specRead] using client
        · simpa only [closed, specRead] using server
        · simpa only [closed, specRead] using closedWrite
        · simpa only [closed, specRead, Control.HelloOwed] using reply
        · simpa only [closed, specRead, Control.ExportKeys] using exp
      · simp [listed, TransportProofs.effect, Control.output, effect, effects, byte]
      · simpa only [closed, specRead, cursorSame] using cursor
  · have ran := receive_content_defers (writer := writer) wire ready staged (restored fits)
      session opened payload peeked .Close classified 2#usize rfl (by decide) (by simpa [fits] using outputRoom)
    exact ⟨.Blocked wire, rust, ran, rfl, rfl,
      no_room w k cfg spec _ raw (byte level) prepared decoded emptyFragment stillActive
        (fun d out => (receive d out).mp) live.1 live.2.1 fits⟩

/-- From a staged cleartext close_notify, public receive takes exactly the
spec closure when both effects fit. Without room no spec record step is
enabled, and the call returns the original owner and unchanged endpoint.
The payload and raw frame equations are the admission-stage obligations. -/
theorem plaintext_close_step (w : Codec) (k : Crypto) (inst : Aead A)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (rep : Control.Related octets rest (effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (opened : rust.read = .Open session) (reading : ReadsRecords cfg spec.connection)
    (wire : Piece B) (visible : Slice U8) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust))
    (restored : ¬ spec.output.length + 2 ≤ cfg.outputLimit →
      TransportSessionConnectionBWriteAReadPTOutputN.restore (Receive S) P (Received B) T N
        inst reader writer ready.wire ready.saved = ok wire)
    (version : UInt16) (level : U8) (payload : Slice U8)
    (decoded : TlsEngine.decodeRecord (bytes visible) = .ok ⟨21, version, [byte level, 0]⟩)
    (peeked : ready.payload reader = ok payload) (shape : payload.val = [level, 0#u8])
    (kind : ready.content.kind = 21#u8) (key : ready.content.opened_with = .Plaintext)
    (unprotected : (TlsEngine.readTraffic cfg spec.connection).epoch = .plaintext)
    (sequence : (TlsEngine.readTraffic cfg spec.connection).sequence < 2 ^ 64)
    (noFragment : spec.connection.incomingFragment = [])
    (fragment : (alloc.vec.Vec.deref session.state.state.state.state.receiver.fragments.buffer).val = [])
    (retained : rest session.state.state session.tickets spec.connection →
      rest session.state.state session.tickets (closed spec.connection)) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
        reader writer inst rust wire = ok (result, next) ∧
      match result with
      | .Taken => ∃ target, Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets rest (effect view) cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧
          ∀ target, ¬ Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Handshake _ => False := by
  refine close_step_after_open w k inst reader writer rep session opened reading wire visible ready staged
    restored _ level payload decoded peeked shape kind ?_ session.state.state.state ?_ noFragment fragment ?_
  · intro d out
    simp only [key, deliveryState]
    constructor
    · intro taken
      obtain ⟨rfl, rfl⟩ := record_unique w k cfg _ _ version (byte level) _ unprotected noFragment sequence taken
      exact .closure _ _ ⟨byte level, 0⟩ (good_content w cfg _ _ noFragment) rfl rfl
    · exact fun delivered => .plain _ _ _ _ (by change (21 : UInt8) ≠ 20; decide)
        (record_checks cfg _ _ _ unprotected) unprotected delivered
  · rw [key]
    rfl
  · simpa only [key, deliveryState] using retained

#print axioms plaintext_close_step
#print axioms close_step_after_open

end TlsRust.CloseReceive

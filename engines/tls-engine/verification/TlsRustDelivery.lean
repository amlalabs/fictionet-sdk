import TlsRustAlerts
import TlsRustOwned

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control delivery read record
open TableProofs (ok_of_spec)
open TlsEngine (State Config Codec Crypto Deliver Effect Good fault contentChecks
  earlyAllowed earlyLimit appAllowed decodeAlert bump)

def TlsRust.RecordIntake.deliveryState (cfg : TlsEngine.Config) (c : TlsEngine.State) :
    OpenedWith → TlsEngine.State
  | .Plaintext => c
  | .Regular | .Early => TlsEngine.bumpRead cfg { c with earlySkipEnded := true }

namespace TlsRust.Delivery

variable {A B S : Type}

/-- The content checks read only these fields of the authenticated prestate. -/
structure ContentRep {B S : Type} (w : Codec) (cfg : Config)
    (rx : Receive S) (progress : Progress B) (c : State) : Prop where
  side : Control.Side.spec progress.side = cfg.side
  client : progress.client_finished = c.clientFinished
  server : progress.server_finished = c.serverFinished
  canceled : rx.read_canceled = c.readCanceled
  response : rx.auth_response_pending = c.response.isSome
  fragment : bytes (alloc.vec.Vec.deref rx.receiver.fragments.buffer) = c.incomingFragment
  received : rx.early_received_bytes.val = c.earlyReceived
  limit : rx.early_limit_bytes.val = earlyLimit w cfg c

/-- Interpretation of a content plan. Handshake delivery still has to run
the receiver's epoch check and consume the encoded messages. -/
def Meaning (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (kind : UInt8) (payload : Tls.Bytes) : delivery.Delivery → Prop
  | .Handshake => kind = 22 ∧ payload ≠ [] ∧ c.readCanceled = false
  | .Discard => Deliver w k cfg c kind payload c []
  | .Application => Deliver w k cfg c kind payload c [.application payload false]
  | .EarlyApplication count => Deliver w k cfg c kind payload
      { c with earlyReceived := count.val } [.application payload true]
  | .Close => Deliver w k cfg c kind payload { c with readClosed := true, incomingFragment := [] }
      [.peerAlert 0, .cleanEnd]
  | .Cancel => Deliver w k cfg c kind payload { c with readCanceled := true } [.peerAlert 90]
  | .PeerFatal description => Deliver w k cfg c kind payload (TlsEngine.erase c)
      [.peerAlert (byte description), .log (byte description), .failed (byte description), .closeWrite]
  | .Reject description =>
      ((c.readCanceled = false ∨ kind = 21) ∧
        fault (contentChecks w cfg c kind payload) = some (byte description)) ∨
      (c.readCanceled = true ∧ kind ≠ 21 ∧
        fault (TlsEngine.shapeChecks c kind payload) = some (byte description))

/-- A rejected content is delivered as the abort its first failed check
names: a content check, or after the peer's user_canceled a record-layer
check (decision 10; RFC 8446 sections 5.1, 5.4 and 6.1). -/
theorem Meaning.rejects {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {kind : UInt8}
    {payload : Tls.Bytes} {description : U8} {effects : List Effect}
    (rejected : Meaning w k cfg c kind payload (.Reject description))
    (abort : TlsEngine.Abort w k cfg c (byte description) d effects) :
    Deliver w k cfg c kind payload d effects := by
  rcases rejected with ⟨reading, failed⟩ | ⟨canceled, nonAlert, failed⟩
  · exact .rejected _ _ _ _ _ _ reading failed abort
  · exact .canceledRejected _ _ _ _ _ _ canceled nonAlert failed abort

/-- A rejected content has no delivery but an abort. -/
theorem Meaning.only_aborts {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {kind : UInt8}
    {payload : Tls.Bytes} {description : U8} {effects : List Effect}
    (rejected : Meaning w k cfg c kind payload (.Reject description))
    (delivery : Deliver w k cfg c kind payload d effects) :
    ∃ a, TlsEngine.Abort w k cfg c a d effects := by
  rcases rejected with ⟨reading, failed⟩ | ⟨canceled, nonAlert, failed⟩
  · have bad : ¬ Good (contentChecks w cfg c kind payload) := fun good => by
      rw [(TlsEngine.fault_eq_none _).mpr good] at failed
      cases failed
    cases delivery
    case handshake => exact (bad (by assumption)).elim
    case application => exact (bad (by assumption)).elim
    case canceledData =>
      have stopped : c.readCanceled = true := by assumption
      have other : kind ≠ 21 := by assumption
      rcases reading with reading | alert
      · rw [reading] at stopped
        cases stopped
      · exact (other alert).elim
    case canceledRejected => exact ⟨_, by assumption⟩
    case closure => exact (bad (by assumption)).elim
    case canceled => exact (bad (by assumption)).elim
    case fatal => exact (bad (by assumption)).elim
    case rejected => exact ⟨_, by assumption⟩
  · have bad : ¬ Good (TlsEngine.shapeChecks c kind payload) := fun good => by
      rw [(TlsEngine.fault_eq_none _).mpr good] at failed
      cases failed
    cases delivery
    case handshake =>
      have reading : c.readCanceled = false := by assumption
      rw [canceled] at reading
      cases reading
    case application =>
      have reading : c.readCanceled = false := by assumption
      rw [canceled] at reading
      cases reading
    case canceledData => exact (bad (by assumption)).elim
    case canceledRejected => exact ⟨_, by assumption⟩
    case closure => exact (nonAlert rfl).elim
    case canceled => exact (nonAlert rfl).elim
    case fatal => exact (nonAlert rfl).elim
    case rejected => exact ⟨_, by assumption⟩

private theorem byte_eq (a b : U8) : byte a = byte b ↔ a = b := by
  constructor
  · intro h
    exact UScalar.eq_of_val_eq (by simpa only [byte_toNat] using congrArg UInt8.toNat h)
  · rintro rfl; rfl

private theorem alert_two (payload : Slice U8) (size : payload.val.length = 2) :
    ∃ level desc, payload.val = [level, desc] ∧
      Slice.index_usize payload 1#usize = ok desc := by
  obtain ⟨level, desc, shape⟩ : ∃ level desc, payload.val = [level, desc] := by
    cases h : payload.val with
    | nil => simp [h] at size
    | cons a rest =>
      rcases rest with _ | ⟨b, rest⟩
      · simp [h] at size
      · have empty : rest = [] := by simpa [h] using size
        exact ⟨a, b, by simp [empty]⟩
  obtain ⟨value, ran, atIndex⟩ := ok_of_spec
    (Slice.index_usize_spec payload 1#usize (by simp [Slice.length, size]))
  exact ⟨level, desc, shape, by simpa [shape] using ran.trans (congrArg ok atIndex)⟩

theorem classify_close (rx : Receive S) (progress : Progress B) (opened : OpenedWith)
    (payload : Slice U8) (level : U8) (shape : payload.val = [level, 0#u8])
    (fragment : (alloc.vec.Vec.deref rx.receiver.fragments.buffer).val = []) :
    Receive.classify rx progress opened 21#u8 payload = ok .Close := by
  have atDescription : payload.index_usize 1#usize = ok 0#u8 := by
    simp [Slice.index_usize, shape]
  have len : Slice.len payload = 2#usize := UScalar.eq_of_val_eq (by simp [Slice.len, shape])
  simp [Receive.classify, handshake.Receiver.pending, handshake.Reassembly.pending,
    core.slice.Slice.is_empty, Slice.length, fragment, classify_alert, shape, len, atDescription]
  rfl

theorem classify_cancel (rx : Receive S) (progress : Progress B) (opened : OpenedWith)
    (payload : Slice U8) (level : U8) (shape : payload.val = [level, 90#u8])
    (fragment : (alloc.vec.Vec.deref rx.receiver.fragments.buffer).val = []) :
    Receive.classify rx progress opened 21#u8 payload = ok .Cancel := by
  have atDescription : payload.index_usize 1#usize = ok 90#u8 := by
    simp [Slice.index_usize, shape]
  have len : Slice.len payload = 2#usize := UScalar.eq_of_val_eq (by simp [Slice.len, shape])
  simp [Receive.classify, handshake.Receiver.pending, handshake.Reassembly.pending,
    core.slice.Slice.is_empty, Slice.length, fragment, classify_alert, shape, len, atDescription]
  rfl

private theorem alert_agrees (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (payload : Slice U8) (noFragment : c.incomingFragment = []) :
    classify_alert payload ⦃ plan => Meaning w k cfg c 21 (bytes payload) plan ⦄ := by
  by_cases empty : payload.val = []
  · simp [classify_alert, core.slice.Slice.is_empty, Slice.length, empty, Meaning,
      bytes, contentChecks, fault, byte]
  by_cases size : payload.val.length = 2
  · obtain ⟨level, desc, shape, indexed⟩ := alert_two payload size
    have good : Good (contentChecks w cfg c 21 (bytes payload)) := by
      simp [Good, contentChecks, bytes, shape, noFragment, decodeAlert]
    have decoded : decodeAlert (bytes payload) = some ⟨byte level, byte desc⟩ := by
      simp [bytes, shape, decodeAlert]
    simp only [classify_alert, core.slice.Slice.is_empty, Slice.length, List.length_eq_zero_iff,
      empty, decide_false, bind_ok, Bool.false_eq_true, ite_false]
    have len : Slice.len payload = 2#usize := UScalar.eq_of_val_eq size
    rw [len]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, indexed, bind_ok]
    split
    · exact (WP.spec_ok _).mpr (Deliver.closure c _ _ good decoded rfl)
    · exact (WP.spec_ok _).mpr (Deliver.canceled c _ _ good decoded rfl)
    · next nonClose nonCancel =>
      exact (WP.spec_ok _).mpr (Deliver.fatal c _ _ good decoded
        (fun eq => nonClose ((byte_eq desc 0#u8).mp eq))
        (fun eq => nonCancel ((byte_eq desc 90#u8).mp eq)))
  · have malformed : decodeAlert (bytes payload) = none := by
      cases h : payload.val with
      | nil => simp [bytes, h, decodeAlert]
      | cons a rest =>
        rcases rest with _ | ⟨b, _ | ⟨d, rest⟩⟩ <;> simp_all [decodeAlert, bytes]
    have len : Slice.len payload ≠ 2#usize := fun h => size (congrArg UScalar.val h)
    have nonempty : bytes payload ≠ [] := by simpa [bytes] using empty
    simp [classify_alert, core.slice.Slice.is_empty, Slice.length, empty, len, Meaning,
      fault, contentChecks, nonempty, noFragment, malformed, byte]

private theorem application_regular (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (rx : Receive S) (progress : Progress B) (payload : Slice U8)
    (rep : ContentRep w cfg rx progress c) (reading : c.readCanceled = false)
    (noFragment : c.incomingFragment = []) (notEarly : ¬ earlyAllowed cfg c false)
    (opened : OpenedWith) (ordinary : opened ≠ .Early) :
    Receive.classify_application rx progress opened (Slice.len payload) ⦃ plan =>
      Meaning w k cfg c 23 (bytes payload) plan ⦄ := by
  classical
  have allowance : Receive.application_allowed rx progress =
      ok (decide (appAllowed cfg c false)) := by
    cases side : progress.side <;>
      cases response : c.response <;>
      simp [Receive.application_allowed, side, ← rep.side, Control.Side.spec, appAllowed,
        rep.client, rep.server, rep.response, response]
  have normal : (do
      let allowed ← Receive.application_allowed rx progress
      if allowed then ok delivery.Delivery.Application else ok (delivery.Delivery.Reject 10#u8)) ⦃ plan =>
        Meaning w k cfg c 23 (bytes payload) plan ⦄ := by
    rw [allowance]
    by_cases app : appAllowed cfg c false
    · have good : Good (contentChecks w cfg c 23 (bytes payload)) := by
        simp [Good, contentChecks, noFragment, app, notEarly]
      simpa [app, Meaning, notEarly] using (Deliver.application c (bytes payload) good reading)
    · simp [app, Meaning, contentChecks, fault, noFragment, reading, notEarly, byte]
  cases opened with
  | Early => exact (ordinary rfl).elim
  | Plaintext | Regular =>
    simpa only [Receive.classify_application, bind_ok, Bool.false_eq_true, ite_false] using normal

private theorem application_early (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (rx : Receive S) (progress : Progress B) (payload : Slice U8)
    (rep : ContentRep w cfg rx progress c) (reading : c.readCanceled = false)
    (noFragment : c.incomingFragment = []) (early : earlyAllowed cfg c false)
    (bound : payload.length ≤ 16384) :
    Receive.classify_application rx progress .Early (Slice.len payload) ⦃ plan =>
      Meaning w k cfg c 23 (bytes payload) plan ⦄ := by
  have small : (Slice.len payload).val ≤ 16384 := bound
  have castFits : (Slice.len payload).val ≤ UScalar.max .U64 := by scalar_tac
  obtain ⟨width, cast, widthVal⟩ := ok_of_spec
    (UScalar.cast_inBounds_spec .U64 (Slice.len payload) castFits)
  have widthCast : UScalar.cast .U64 (Slice.len payload) = width := by
    simpa only [lift, Result.ok.injEq] using cast
  have len : width.val = (bytes payload).length := by simpa [bytes, Slice.len] using widthVal
  have calculated := U64.checked_add_bv_spec rx.early_received_bytes width
  have reject (over : earlyLimit w cfg c < c.earlyReceived + (bytes payload).length) :
      Meaning w k cfg c 23 (bytes payload) (.Reject 10#u8) := by
    simp [Meaning, fault, contentChecks, early, reading, noFragment, Nat.not_le_of_gt over, byte]
  cases sum : U64.checked_add rx.early_received_bytes width with
  | none =>
    have maximum : rx.early_limit_bytes.val ≤ U64.max := by scalar_tac
    simp only [sum, rep.received, len] at calculated
    simpa [Receive.classify_application, widthCast, lift, sum] using
      (WP.spec_ok _).mpr (reject (by rw [← rep.limit]; omega))
  | some total =>
    simp only [sum, rep.received, len] at calculated
    simp only [Receive.classify_application, widthCast, lift, bind_ok, sum, ite_true]
    split
    · next over =>
      have tooMuch : earlyLimit w cfg c < c.earlyReceived + (bytes payload).length := by
        simpa only [UScalar.lt_equiv, rep.limit, calculated.2.1] using over
      exact (WP.spec_ok _).mpr (reject tooMuch)
    · next fits =>
      have accepted : c.earlyReceived + (bytes payload).length ≤ earlyLimit w cfg c := by
        simpa only [UScalar.lt_equiv, rep.limit, calculated.2.1, Nat.not_lt] using fits
      have good : Good (contentChecks w cfg c 23 (bytes payload)) := by
        simp [Good, contentChecks, early, noFragment, accepted]
      exact (WP.spec_ok _).mpr (by
        simpa [Meaning, early, calculated.2.1] using Deliver.application c (bytes payload) good reading)

/-- Classify the exact authenticated payload. The classifier agrees with the
specification's application and alert effects, including the first failed
content check and the early-data budget. Handshake content proceeds to Consume. -/
theorem classify_agrees (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (rx : Receive S) (progress : Progress B) (opened : OpenedWith) (kind : U8) (payload : Slice U8)
    (rep : ContentRep w cfg rx progress c) (bound : payload.length ≤ 16384)
    (earlyKey : kind = 23#u8 → (opened = .Early ↔ earlyAllowed cfg c false)) :
    Receive.classify rx progress opened kind payload ⦃ plan =>
      Meaning w k cfg c (byte kind) (bytes payload) plan ⦄ := by
  have alertType : byte kind = 21 ↔ kind = 21#u8 := byte_eq kind 21#u8
  have handshakeType : byte kind = 22 ↔ kind = 22#u8 := byte_eq kind 22#u8
  have appType : byte kind = 23 ↔ kind = 23#u8 := byte_eq kind 23#u8
  have emptyFragment : (alloc.vec.Vec.deref rx.receiver.fragments.buffer).val = [] ↔
      c.incomingFragment = [] := by
    rw [← rep.fragment]
    exact (List.map_eq_nil_iff (f := byte)).symm
  by_cases discarded : c.readCanceled = true ∧ kind ≠ 21#u8
  · have nonAlert : byte kind ≠ 21 := fun eq => discarded.2 (alertType.mp eq)
    have selected : (rx.read_canceled && (kind != 21#u8)) = true := by
      simp [rep.canceled, discarded.1, discarded.2]
    have ignored (good : Good (TlsEngine.shapeChecks c (byte kind) (bytes payload))) :
        Meaning w k cfg c (byte kind) (bytes payload) .Discard :=
      Deliver.canceledData c _ _ discarded.1 nonAlert good
    have refused (bad : fault (TlsEngine.shapeChecks c (byte kind) (bytes payload)) = some 10) :
        Meaning w k cfg c (byte kind) (bytes payload) (.Reject 10#u8) :=
      Or.inr ⟨discarded.1, nonAlert, bad⟩
    simp only [Receive.classify, selected, ite_true, Receive.classify_canceled]
    by_cases kindHandshake : kind = 22#u8
    · subst kind
      by_cases empty : payload.val = []
      · have bad : fault (TlsEngine.shapeChecks c (byte 22#u8) (bytes payload)) = some 10 := by
          simp [fault, bytes, empty, byte]
        simpa [core.slice.Slice.is_empty, Slice.length, empty] using refused bad
      · have good : Good (TlsEngine.shapeChecks c (byte 22#u8) (bytes payload)) := by
          simp [Good, bytes, empty, byte]
        simpa [core.slice.Slice.is_empty, Slice.length, empty] using ignored good
    · simp only [kindHandshake, ite_false, handshake.Receiver.pending, handshake.Reassembly.pending,
        bind_ok, core.slice.Slice.is_empty, Slice.length, List.length_eq_zero_iff, emptyFragment,
        decide_eq_true_eq]
      by_cases kindApp : kind = 23#u8
      · subst kind
        by_cases noFragment : c.incomingFragment = []
        · have good : Good (TlsEngine.shapeChecks c (byte 23#u8) (bytes payload)) := by
            simp [Good, noFragment, byte]
          simpa [noFragment] using ignored good
        · have bad : fault (TlsEngine.shapeChecks c (byte 23#u8) (bytes payload)) = some 10 := by
            simp [fault, noFragment, byte]
          simpa [noFragment] using refused bad
      · have bad : fault (TlsEngine.shapeChecks c (byte kind) (bytes payload)) = some 10 := by
          simp [fault, alertType, handshakeType, appType, kindHandshake, kindApp, discarded.2]
        simpa [kindApp] using refused bad
  have reading : c.readCanceled = false ∨ byte kind = 21 := by
    by_cases kindAlert : kind = 21#u8
    · exact Or.inr (alertType.mpr kindAlert)
    · exact Or.inl (Bool.eq_false_iff.mpr (fun h => discarded ⟨h, kindAlert⟩))
  have checkContent : (rx.read_canceled && (kind != 21#u8)) = false := by
    simp [rep.canceled]
    intro canceled
    by_contra ne
    exact discarded ⟨canceled, ne⟩
  simp only [Receive.classify, checkContent, Bool.false_eq_true, ite_false]
  by_cases kindHandshake : kind = 22#u8
  · subst kind
    have active : c.readCanceled = false := reading.resolve_right (by decide)
    by_cases empty : payload.val = [] <;>
      simp [core.slice.Slice.is_empty, Slice.length, empty, Meaning, bytes, fault, contentChecks,
        byte, active]
  · simp only [kindHandshake, ite_false, handshake.Receiver.pending, handshake.Reassembly.pending,
      bind_ok, core.slice.Slice.is_empty, Slice.length, List.length_eq_zero_iff, emptyFragment,
      decide_eq_true_eq]
    by_cases noFragment : c.incomingFragment = []
    · rw [ite_eq_left noFragment]
      by_cases kindAlert : kind = 21#u8
      · subst kind
        exact alert_agrees w k cfg c payload noFragment
      by_cases kindApp : kind = 23#u8
      · subst kind
        have active : c.readCanceled = false := reading.resolve_right (by decide)
        by_cases early : earlyAllowed cfg c false
        · rw [(earlyKey rfl).mpr early]
          exact application_early w k cfg c rx progress payload rep active noFragment early bound
        · have ordinary : opened ≠ .Early := fun eq => early ((earlyKey rfl).mp eq)
          exact application_regular w k cfg c rx progress payload rep active noFragment early opened ordinary
      · have reject : Meaning w k cfg c (byte kind) (bytes payload) (.Reject 10#u8) :=
          Or.inl ⟨reading, by simp [fault, contentChecks, alertType, handshakeType, appType, kindHandshake,
            kindAlert, kindApp]; rfl⟩
        split
        · contradiction
        · contradiction
        · exact (WP.spec_ok _).mpr reject
    · rw [ite_eq_right noFragment]
      apply (WP.spec_ok _).mpr
      refine Or.inl ⟨reading, ?_⟩
      change fault (contentChecks w cfg c (byte kind) (bytes payload)) = some 10
      by_cases kindAlert : kind = 21#u8
      · subst kind
        change fault (contentChecks w cfg c 21 (bytes payload)) = some 10
        simp [contentChecks, fault, noFragment]
      by_cases kindApp : kind = 23#u8
      · subst kind
        change fault (contentChecks w cfg c 23 (bytes payload)) = some 10
        simp [contentChecks, fault, noFragment]
      simp [contentChecks, fault, alertType, handshakeType, appType, kindHandshake, kindAlert, kindApp]

/-- Successful opening consumes the exact installed nonce and preserves
the cipher, IV, budget, expansion and every other receive field before
applying the change to the rejected early-data skip window. -/
theorem advance_regular (inst : Aead A) (rx : Read A (Receive S)) (epoch : handshake.Epoch)
    (key : Traffic A) (installed : rx.key = .Protected epoch key)
    (available : key.exhausted = false) :
    ReadAReceive.advance_regular inst rx ⦃ next =>
      ∃ advanced, next = { rx with key := .Protected epoch advanced } ∧
        Sequence.count advanced = Sequence.count key + 1 ∧ advanced.aead = key.aead ∧
        advanced.iv = key.iv ∧ advanced.write_limit = key.write_limit ∧
        advanced.expansion = key.expansion ⦄ := by
  simp only [ReadAReceive.advance_regular, installed]
  obtain ⟨advanced, ran, count, cipher, iv, limit, expansion⟩ :=
    ok_of_spec (Sequence.advance_agrees inst key available)
  simp only [ran, bind_ok, WP.spec_ok]
  exact ⟨advanced, rfl, count, cipher, iv, limit, expansion⟩

def endSkip (rx : Read A (Receive S)) : Read A (Receive S) :=
  { rx with
    early := match rx.early with
      | .TrialAfterServerHello | .SkipBeforeServerHello => .Regular
      | other => other
    state := { rx.state with early_skip_ended := true } }

private theorem end_skip (inst : Aead A) (rx : Read A (Receive S)) :
    ReadAReceive.end_skip inst rx = ok (endSkip rx) := by
  cases mode : rx.early <;> simp [ReadAReceive.end_skip, endSkip, mode]

/-- Regular receive commits the selected sequence and closes the skip window. -/
theorem commit_regular (inst : Aead A) (rx : Read A (Receive S)) (epoch : handshake.Epoch)
    (key : Traffic A) (installed : rx.key = .Protected epoch key)
    (available : key.exhausted = false) :
    ∃ advanced,
      ReadAReceive.commit inst rx .Regular = ok (endSkip { rx with key := .Protected epoch advanced }) ∧
      Sequence.count advanced = Sequence.count key + 1 ∧ advanced.aead = key.aead ∧
      advanced.iv = key.iv ∧ advanced.write_limit = key.write_limit ∧
      advanced.expansion = key.expansion := by
  obtain ⟨_, ran, advanced, rfl, count, cipher, iv, limit, expansion⟩ :=
    ok_of_spec (advance_regular inst rx epoch key installed available)
  exact ⟨advanced, by simp [ReadAReceive.commit, ran, end_skip],
    count, cipher, iv, limit, expansion⟩

/-- An early record commits only its early traffic key and closes the skip
window. The regular traffic key is preserved even at nonce exhaustion. -/
theorem commit_early (inst : Aead A) (rx : Read A (Receive S))
    (key : Traffic A) (installed : rx.early_key = some key)
    (available : key.exhausted = false) :
    ∃ advanced,
      ReadAReceive.commit inst rx .Early = ok (endSkip { rx with early_key := some advanced }) ∧
      Sequence.count advanced = Sequence.count key + 1 ∧ advanced.aead = key.aead ∧
      advanced.iv = key.iv ∧ advanced.write_limit = key.write_limit ∧
      advanced.expansion = key.expansion := by
  obtain ⟨advanced, ran, count, cipher, iv, limit, expansion⟩ :=
    ok_of_spec (Sequence.advance_agrees inst key available)
  exact ⟨advanced, by simp [ReadAReceive.commit, installed, ran, end_skip],
    count, cipher, iv, limit, expansion⟩

theorem commit_plaintext (inst : Aead A) (rx : Read A (Receive S)) :
    ReadAReceive.commit inst rx .Plaintext = ok rx := rfl

abbrev Endpoint (B A S P : Type) (T N : Usize) :=
  Alerts.Endpoint B A (read.Read A (Receive S)) P (Received B) T N

section Endpoint

open transport write
open fictionet_core.piece (Piece)

variable {P : Type} {T N : Usize}
  {reader : core.convert.AsRef B (Slice U8)} {writer : core.convert.AsMut B (Slice U8)}
  {inst : Aead A} {rust : Endpoint B A S P T N}

private abbrev LiveSession (B A S P : Type) (T : Usize) :=
  Session (Connection B (Write A (Read A (Receive S)))) P T

/-- Room refusal restores the saved record and returns the original owner
with the endpoint unchanged. -/
theorem delivery_defers (ready : ReadyRecord B) (session : LiveSession B A S P T)
    (opened : rust.read = .Open session) (payload : Slice U8)
    (peeked : ready.payload reader = ok payload) (plan : delivery.Delivery)
    (classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok plan)
    (slots : Usize) (count : plan.slots = ok slots) (positive : 0 < slots.val)
    (noRoom : Transport.output_room rust slots = ok false) (original : Piece B)
    (deferred : read.TransportSessionConnectionBWriteAReadPTOutputN.restore (Receive S) P (Received B) T N
      inst reader writer ready.wire ready.saved = ok original) :
    TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver reader writer inst rust ready =
      ok (.Blocked original, rust) := by
  unfold TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver
  simp only [Transport.read_state, opened, bind_ok, ReadyRecord.impl.content, peeked, classified]
  cases plan <;> simp only [delivery.Delivery.slots, Result.ok.injEq] at count <;> subst slots
  all_goals simp at positive
  all_goals simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver_with_room,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.received,
      ReadyRecord.into_saved, delivery.Delivery.slots, noRoom, deferred]

/-- Room refusal after authentication and classification restores the exact
received record and preserves the endpoint. -/
theorem receive_content_defers (wire : Piece B) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer
      rust wire = ok (.Ready ready, rust))
    (deferred : read.TransportSessionConnectionBWriteAReadPTOutputN.restore (Receive S) P (Received B) T N
      inst reader writer ready.wire ready.saved = ok wire)
    (session : LiveSession B A S P T) (opened : rust.read = .Open session)
    (payload : Slice U8) (peeked : ready.payload reader = ok payload)
    (plan : delivery.Delivery)
    (classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok plan)
    (slots : Usize) (count : plan.slots = ok slots) (positive : 0 < slots.val)
    (noRoom : Transport.output_room rust slots = ok false) :
    TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content
      reader writer inst rust wire = ok (.Blocked wire, rust) := by
  have waits := delivery_defers (reader := reader) (writer := writer) (inst := inst)
    ready session opened payload peeked plan classified slots count positive noRoom wire deferred
  simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged, waits]

theorem restore_ready_saved (wire : Piece B) (ready : ReadyRecord B)
    (held : Owned.RangeBorrow reader writer wire) (edited : Slice U8)
    (width : edited.length = held.wire.length) (saved : alloc.vec.Vec U8)
    (snapshot : saved.val = held.wire.val) (readyWire : ready.wire = held.commit edited)
    (readySaved : ready.saved = some saved) :
    read.TransportSessionConnectionBWriteAReadPTOutputN.restore (Receive S) P (Received B) T N
      inst reader writer ready.wire ready.saved = ok wire := by
  rw [readyWire, readySaved]
  exact Owned.restore_saved inst held edited width saved snapshot

private theorem queue_received (rx : Endpoint B A S P T N)
    (live : Transport.failed rx = ok false)
    (items : List (transport.Effect (Output (Received B)))) (held : QueueProofs.Holds rx.output items)
    (space : items.length < N.val) (item : Received B) :
    ∃ q,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.push_received reader writer inst rx item =
        ok { rx with output := q } ∧
      QueueProofs.Holds q (items ++ [.Protocol (.Protocol item)]) := by
  obtain ⟨result, next, ran, good | full⟩ :=
    QueueProofs.push_spec rx.output _ held (.Protocol (.Protocol item))
  · obtain ⟨_, rfl, stays⟩ := good
    have room : rx.output.len.val < N.val := held.1.trans_lt space
    refine ⟨next, ?_, stays⟩
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.push_received,
      Transport.emit, live, fictionet_core.queue.Queue.impl.len, Nat.not_le_of_gt room, ran]
  · exact (Nat.not_le_of_gt space full.1).elim

private def withReader (rx : Endpoint B A S P T N) (session : LiveSession B A S P T)
    (read : Read A (Receive S)) : Endpoint B A S P T N :=
  { rx with read := .Open { session with state := { session.state with state :=
    { session.state.state with state := read } } } }

/-- An authenticated close with two slots commits the selected read
direction, preserves the write half and cursor, and appends exactly
peerAlert and cleanEnd in that order. -/
theorem deliver_close (ready : ReadyRecord B) (session : LiveSession B A S P T)
    (opened : rust.read = .Open session) (payload : Slice U8)
    (peeked : ready.payload reader = ok payload)
    (classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok .Close)
    (advanced : Read A (Receive S))
    (committed : ReadAReceive.commit inst session.state.state.state ready.content.opened_with = ok advanced)
    (items : List (transport.Effect (Output (Received B))))
    (held : QueueProofs.Holds rust.output items) (space : items.length + 2 ≤ N.val)
    (room : Transport.output_room rust 2#usize = ok true) :
    ∃ next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver reader writer inst rust ready =
        ok (.Taken, next) ∧
      next.read = .Closed { session with state := { session.state with state :=
        { session.state.state with state := advanced } } } ∧
      next.now_ms = rust.now_ms ∧ next.outgoing = rust.outgoing ∧
      QueueProofs.Holds next.output
        (items ++ [.Protocol (.Protocol (.PeerAlert 0#u8)), .Protocol (.Protocol .CleanEnd)]) := by
  let live := withReader rust session advanced
  let retained := { session with state := { session.state with state :=
    { session.state.state with state := advanced } } }
  let shut : Endpoint B A S P T N := { rust with read := .Closed retained }
  have close : Transport.close_read live = ok shut := by
    simp [Transport.close_read, withReader, live, shut, retained, core.mem.replace]
  obtain ⟨q, pushes, pushed⟩ := queue_received (reader := reader) (writer := writer) (inst := inst)
    shut (by rfl) items held (by omega) (.PeerAlert 0#u8)
  obtain ⟨out, completes, completed⟩ := queue_received (reader := reader) (writer := writer) (inst := inst)
    { shut with output := q } (by rfl) _ pushed (by simp; omega) .CleanEnd
  refine ⟨{ shut with output := out }, ?_, rfl, rfl, rfl, by simpa using completed⟩
  have tail : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_alert_or_discard
      reader writer inst live .Close = ok { shut with output := out } := by
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_alert_or_discard,
      close, pushes, completes]
  have commitRun : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery
      reader writer inst rust ready .Close = ok (.Taken, { shut with output := out }) := by
    dsimp only [live, withReader] at tail
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery,
      Transport.live_mut, opened, ReadyRecord.impl.content, committed, tail]
  simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver_with_room, Transport.read_state,
    opened, ReadyRecord.impl.content, peeked, classified, delivery.Delivery.slots, room, commitRun]

/-- A committed user_canceled alert appends exactly one effect and keeps
the read half open, with its cancellation flag set. -/
theorem deliver_cancel (ready : ReadyRecord B) (session : LiveSession B A S P T)
    (opened : rust.read = .Open session) (payload : Slice U8)
    (peeked : ready.payload reader = ok payload)
    (classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok .Cancel)
    (advanced : Read A (Receive S))
    (committed : ReadAReceive.commit inst session.state.state.state ready.content.opened_with = ok advanced)
    (items : List (transport.Effect (Output (Received B))))
    (held : QueueProofs.Holds rust.output items) (space : items.length < N.val)
    (room : Transport.output_room rust 1#usize = ok true) :
    let canceled := { advanced with state := { advanced.state with read_canceled := true } }
    ∃ next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver reader writer inst rust ready =
        ok (.Taken, next) ∧
      next.read = .Open { session with state := { session.state with state :=
        { session.state.state with state := canceled } } } ∧
      next.now_ms = rust.now_ms ∧ next.outgoing = rust.outgoing ∧
      QueueProofs.Holds next.output (items ++ [.Protocol (.Protocol (.PeerAlert 90#u8))]) := by
  dsimp only
  let live := withReader rust session advanced
  let canceled := withReader rust session { advanced with state := { advanced.state with read_canceled := true } }
  obtain ⟨q, pushed, exactQueue⟩ := queue_received (reader := reader) (writer := writer) (inst := inst)
    canceled (by rfl) items held space (.PeerAlert 90#u8)
  dsimp only [canceled, withReader] at pushed
  have alert : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_alert_or_discard
      reader writer inst live .Cancel = ok { canceled with output := q } := by
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_alert_or_discard,
      Transport.live_mut, live, canceled, withReader, pushed]
  have commitRun : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery
      reader writer inst rust ready .Cancel = ok (.Taken, { canceled with output := q }) := by
    dsimp only [live, withReader] at alert
    simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery,
      Transport.live_mut, opened, ReadyRecord.impl.content, committed, alert]
  refine ⟨{ canceled with output := q }, ?_, rfl, rfl, rfl, exactQueue⟩
  simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver_with_room, Transport.read_state,
    opened, ReadyRecord.impl.content, peeked, classified, delivery.Delivery.slots, room, commitRun]

end Endpoint

#print axioms classify_agrees
#print axioms commit_regular
#print axioms commit_early
#print axioms receive_content_defers
#print axioms restore_ready_saved
#print axioms deliver_close
#print axioms deliver_cancel

end TlsRust.Delivery

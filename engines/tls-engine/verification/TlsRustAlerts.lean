import TlsRustControl

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control transport record write

namespace TlsRust.Alerts

variable {B A S P E : Type} {T N : Usize}

abbrev Endpoint (B A S P E : Type) (T N : Usize) :=
  Transport (Session (Connection B (Write A S)) P T) (Output E) N

def plaintextAlert (level code : U8) : AlertRecord :=
  .Plaintext (Array.make 7#usize [21#u8, 3#u8, 3#u8, 0#u8, 2#u8, level, code])

theorem plaintext_wire (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (level code : U8) :
    Control.alertBytes (plaintextAlert level code) =
      w.recordBytes ⟨21, 0x0303, Tls.alertG.enc ⟨byte level, byte code⟩⟩ := by
  rw [services.recordBytes]
  simp [Control.alertBytes, plaintextAlert, Tls.tlsPlaintextG, Tls.alertG, Tls.u8, Tls.u16, Tls.be,
    List.range_succ, byte]

private def first (alert : FatalAlert) : List (Effect (Output E)) :=
  match alert with
  | .Wire record => [.Protocol (.Alert record)]
  | _ => []

private def closeAfter : FatalAlert → Bool
  | .Closed => false
  | _ => true

private def fatalEffects (code : U8) (alert : FatalAlert) : List (Effect (Output E)) :=
  first alert ++ [.Protocol (.Log code), .Failed code] ++
    if closeAfter alert then [.CloseWrite] else []

/-- A fatal alert replaces the FIFO and erases the live connection even
when the FIFO was full. A closed write half needs no second close marker. -/
private theorem finish_abort (inst : Aead A) (rust : Endpoint B A S P E T N)
    (space : 6 ≤ N.val) (code : U8) (alert : FatalAlert) :
    ∃ next, TransportSessionConnectionBWritePTOutputN.finish_abort inst rust code alert = ok next ∧
      next.read = .Failed ∧ next.now_ms = rust.now_ms ∧ QueueProofs.Holds next.output (fatalEffects code alert) := by
  obtain ⟨empty, created, emptyQueue⟩ := QueueProofs.new_spec (Effect (Output E)) N
  let initialEffects : Result (_ × Bool) := match alert with
    | .Closed => ok (empty, false)
    | .Exhausted => ok (empty, true)
    | .Wire wire => do
      let q ← Transport.push_terminal rust empty (.Protocol (.Alert wire))
      ok (q, true)
  have begin_ : ∃ q, initialEffects = ok (q, closeAfter alert) ∧ QueueProofs.Holds q (first alert) := by
    cases alert with
    | Closed => exact ⟨empty, rfl, emptyQueue⟩
    | Exhausted => exact ⟨empty, rfl, emptyQueue⟩
    | Wire wire =>
      obtain ⟨q, ran, held⟩ := TransportProofs.push_terminal rust empty [] emptyQueue
        (.Protocol (.Alert wire)) (by simp; omega)
      exact ⟨q, by simp [initialEffects, ran, closeAfter], by simpa [first] using held⟩
  obtain ⟨q, began, held⟩ := begin_
  have bound : (first (E := E) alert).length ≤ 1 := by cases alert <;> simp [first]
  obtain ⟨q₁, logged, logHeld⟩ := TransportProofs.push_terminal rust q _ held
    (.Protocol (.Log code)) (by omega)
  obtain ⟨q₂, failed, failHeld⟩ := TransportProofs.push_terminal rust q₁ _ logHeld
    (.Failed code) (by simp; omega)
  by_cases close : closeAfter alert = true
  · obtain ⟨q₃, closed, closeHeld⟩ := TransportProofs.push_terminal rust q₂ _ failHeld
      .CloseWrite (by simp; omega)
    refine ⟨{ rust with read := .Failed, output := q₃ }, ?_, rfl, rfl, ?_⟩
    · unfold TransportSessionConnectionBWritePTOutputN.finish_abort
      rw [created, bind_ok]
      change (initialEffects >>= _) = _
      simp [began, logged, failed, close, closed]
    · simpa [fatalEffects, close, List.append_assoc] using closeHeld
  · have noClose : closeAfter alert = false := by simpa using close
    refine ⟨{ rust with read := .Failed, output := q₂ }, ?_, rfl, rfl, ?_⟩
    · unfold TransportSessionConnectionBWritePTOutputN.finish_abort
      rw [created, bind_ok]
      change (initialEffects >>= _) = _
      simp [began, logged, failed, noClose]
    · simpa [fatalEffects, noClose, List.append_assoc] using failHeld

variable {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A S → tickets.Tickets P T → TlsEngine.State → Prop}
  {other : E → TlsEngine.Effect} {cfg : TlsEngine.Config}
  {rust : Endpoint B A S P E T N} {spec : TlsEngine.Endpoint}

/-- The closed branch needs no cipher. The open branch of this result
covers plaintext alert writes. Protected wire agreement is a separate law. -/
def PlainOrClosed (cfg : TlsEngine.Config) (rust : Endpoint B A S P E T N)
    (c : TlsEngine.State) : Prop :=
  match rust.read with
  | .Open s | .Closed s => c.writeClosed = false →
    s.state.state.key = .Plaintext ∧ (TlsEngine.recordTraffic cfg c 21).epoch = .plaintext
  | .Failed => True

private theorem fatal_plain_or_closed (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (inst : Aead A) (code : U8)
    (s : Connection B (Write A S)) (c : TlsEngine.State)
    (writeClosed : s.progress.write_closed = c.writeClosed)
    (plain : c.writeClosed = false → s.state.key = .Plaintext ∧
      (TlsEngine.recordTraffic cfg c 21).epoch = .plaintext) :
    ∃ alert, ConnectionBWrite.fatal_alert inst s code = ok (alert, s) ∧
      TlsEngine.Abort w k cfg c (byte code) (TlsEngine.erase c)
        ((fatalEffects (E := E) code alert).map (TransportProofs.effect (Control.output other))) := by
  cases closed : c.writeClosed with
  | true =>
    refine ⟨.Closed, by simp [ConnectionBWrite.fatal_alert, writeClosed, closed], ?_⟩
    exact TlsEngine.Abort.closed c (byte code) closed
  | false =>
    obtain ⟨key, epoch⟩ := plain closed
    refine ⟨.Wire (plaintextAlert 2#u8 code), ?_, ?_⟩
    · simp [ConnectionBWrite.fatal_alert, writeClosed, closed, key, WriteKey.alert, plaintextAlert]
      cases s with
      | mk p e state => cases state; simp_all
    · rw [show (fatalEffects (E := E) code (.Wire (plaintextAlert 2#u8 code))).map
          (TransportProofs.effect (Control.output other)) =
          [.wire (Control.alertBytes (plaintextAlert 2#u8 code)), .log (byte code),
            .failed (byte code), .closeWrite] by rfl, plaintext_wire w k services]
      apply TlsEngine.Abort.alert c { c with outgoingFragment := [] } _ _ closed
      apply TlsEngine.SendRecord.plain _ _ _ 0x0303
      · exact epoch
      · decide
      · simp [Tls.alertG]
      · exact Or.inl rfl
      · simp [TlsEngine.SendContentOk, Tls.alertG]

/-- Fatal termination is two-sided in closed or plaintext-write states.
An erased connection refuses with the exact state and FIFO unchanged. -/
theorem internal_failure_step_plain_or_closed (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (inst : Aead A)
    (rep : Control.Related octets rest other cfg rust spec)
    (plain : PlainOrClosed cfg rust spec.connection) :
    Control.InputResult (Control.Related octets rest other cfg) w k cfg rust spec .internalFailure
      (TransportSessionConnectionBWritePTOutputN.internal_failure inst rust) := by
  obtain ⟨cap, space, read, queue⟩ := rep
  obtain ⟨clock, live⟩ := read
  rcases spec with ⟨c, pending⟩
  cases h : rust.read with
  | Failed =>
    have erased : c = TlsEngine.erase c := by simpa [h] using live
    have failed : c.failed = true := congrArg TlsEngine.State.failed erased
    refine Or.inr ⟨?_, ?_⟩
    · simp [TransportSessionConnectionBWritePTOutputN.internal_failure,
        TransportSessionConnectionBWritePTOutputN.abort, Transport.live_mut, h]
    · intro target move
      cases move with
      | input c d _ _ _ step _ => cases step with
        | internalFailure _ _ running _ => simp [failed] at running
  | Open s | Closed s =>
    all_goals
      simp only [h] at live
      have closed : s.state.progress.write_closed = c.writeClosed := live.2.2.2.2.2.2.1
      have key : c.writeClosed = false → s.state.state.key = .Plaintext ∧
          (TlsEngine.recordTraffic cfg c 21).epoch = .plaintext := by
        simpa [PlainOrClosed, h] using plain
      obtain ⟨alert, selected, aborting⟩ := fatal_plain_or_closed (other := other)
        w k services inst 80#u8 s.state c closed key
      obtain ⟨next, terminated, dead, time, held⟩ := finish_abort inst rust space 80#u8 alert
      have fits : ((fatalEffects (E := E) 80#u8 alert).map
          (TransportProofs.effect (Control.output other))).length ≤ cfg.outputLimit := by
        cases alert <;> simp [fatalEffects, first, closeAfter, cap] <;> omega
      refine Or.inl ⟨next, ⟨TlsEngine.erase c,
        (fatalEffects 80#u8 alert).map (TransportProofs.effect (Control.output other))⟩, ?_, ?_, ?_⟩
      · have same (status : ReadState (Session (Connection B (Write A S)) P T))
            (readIs : rust.read = status) : { rust with read := status } = rust := by
          cases rust
          simp_all
        simp [TransportSessionConnectionBWritePTOutputN.internal_failure,
          TransportSessionConnectionBWritePTOutputN.abort, Transport.live_mut, h, selected, same _ h, terminated]
      · simpa [TlsEngine.erase, live.1] using TlsEngine.Transition.input c (TlsEngine.erase c)
          pending _ .internalFailure (.internalFailure c _ _ live.1 aborting)
          (by simpa [TlsEngine.erase, live.1] using fits)
      · exact ⟨cap, space, ⟨by simpa [TlsEngine.erase, time] using clock, by simp [dead, TlsEngine.erase]⟩,
          fatalEffects 80#u8 alert, held, rfl⟩

end TlsRust.Alerts

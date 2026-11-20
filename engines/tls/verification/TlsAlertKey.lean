import TlsEarlyWrite
import TlsKeyStabilityWrite

/-! # The key of every alert the engine sends

`SendRecord.refines` (TlsRecordRefinement.lean) shows that each record the
engine writes is a well-formed unprotected or protected record. It does not
show that the key is the one the protocol requires. RFC 8446 section 6:
"alert messages are encrypted as specified by the current connection
state", and `Tls.RecordKeyOk` fixes that key for every record a sender
writes, from what the sender has sent and received before it: its own
Finished, the ServerHello, a HelloRetryRequest, its EndOfEarlyData and the
server's answer to early data.

This file proves that the engine picks that key for its alerts
(`recordTraffic cfg c 21`: the abort alert of `Abort.alert` and the closure
alerts of `Step.close`, `Step.cancel` and `Step.cancelClose`):

* `AlertKeyKept` holds at every reachable state (`Reachable.alertKeyKept`):
  the write key is unprotected until the ServerHello, the handshake key
  from the ServerHello to this endpoint's own Finished, and an application
  key after it, and a client that sent its Finished holds no early write
  key.
* `reachable_alert_recordKeyOk`: at a reachable live state, the protocol
  name of the alert key satisfies `Tls.RecordKeyOk` at any position `j` of
  any sender trace whose prefix agrees with the state (`SendView`): the
  same own Finished, ServerHello, HelloRetryRequest, EndOfEarlyData and
  early-data answer, and the same number of own KeyUpdates.

In particular a client that aborts after receiving a ServerHello writes its
alert under its handshake key (or its early key while accepted early data
is still being sent), and a server after sending its ServerHello under its
handshake key: never unprotected. -/

namespace TlsEngine

noncomputable section

open Classical

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- RFC 8446 sections 4.4.4, 5.1 and 7.1: which key the ordinary write slot
holds. -/
def AlertKeyKept (cfg : Config) (c : State) : Prop :=
  (localFinished cfg c = false → c.serverHello = none → c.write.epoch = .plaintext) ∧
  (localFinished cfg c = false → c.serverHello.isSome → c.write.epoch = .handshake) ∧
  (localFinished cfg c = true → IsApp c.write.epoch) ∧
  (cfg.side = .client → c.clientFinished = true → c.earlyWrite = none)

theorem AlertKeyKept.start (cfg : Config) (now : Nat) :
    AlertKeyKept cfg ({ nowMs := now } : State) := by
  refine ⟨fun _ _ => rfl, fun _ h => (by cases h), fun h => ?_, fun _ h => (by cases h)⟩
  simp [localFinished] at h

theorem AlertKeyKept.erase (cfg : Config) (c : State) : AlertKeyKept cfg (erase c) := by
  refine ⟨fun _ _ => rfl, fun _ h => (by cases h), fun h => ?_, fun _ h => (by cases h)⟩
  simp [localFinished, TlsEngine.erase] at h

theorem AlertKeyKept.abort {c d : State} {a : UInt8} {effects : List Effect}
    (abort : Abort w k cfg c a d effects) : AlertKeyKept cfg d := by
  rw [abort.erased]
  exact AlertKeyKept.erase cfg c

/-- The invariant reads the write slots only through the epoch of the
ordinary key and whether the early key is absent. -/
theorem AlertKeyKept.slots {c : State} (t : Traffic) (e : Option Traffic)
    (epoch : t.epoch = c.write.epoch) (early : c.earlyWrite = none → e = none)
    (kept : AlertKeyKept cfg c) : AlertKeyKept cfg { c with write := t, earlyWrite := e } := by
  obtain ⟨a1, a2, a3, a4⟩ := kept
  refine ⟨fun f h => ?_, fun f h => ?_, fun f => ?_, fun s f => early (a4 s f)⟩
  · simpa [epoch] using a1 f h
  · simpa [epoch] using a2 f h
  · simpa [epoch] using a3 f

theorem AlertKeyKept.bumpWrite {c : State} (kind : UInt8) (kept : AlertKeyKept cfg c) :
    AlertKeyKept cfg (TlsEngine.bumpWrite cfg c kind) := by
  unfold TlsEngine.bumpWrite
  split
  · exact kept.slots c.write _ rfl (fun h => by simp [h])
  · exact kept.slots (bump c.write) c.earlyWrite (bump_epoch _) id

theorem AlertKeyKept.record {c d : State} {kind : UInt8} {bytes wire : Bytes}
    (kept : AlertKeyKept cfg c) (sent : SendRecord w k cfg c kind bytes d wire) :
    AlertKeyKept cfg d := by
  rcases sent.frame with rfl | rfl
  · exact kept
  · exact kept.bumpWrite kind

theorem SendRecord.write_epoch {c d : State} {kind : UInt8} {bytes wire : Bytes}
    (sent : SendRecord w k cfg c kind bytes d wire) : d.write.epoch = c.write.epoch := by
  rcases sent.frame with rfl | rfl
  · rfl
  · unfold TlsEngine.bumpWrite
    split
    · rfl
    · exact bump_epoch _

theorem AlertKeyKept.chunks {c d : State} {bytes : Bytes} {effects : List Effect}
    (kept : AlertKeyKept cfg c) (sent : SendChunks w k cfg c bytes d effects) :
    AlertKeyKept cfg d := by
  induction sent with
  | done => exact kept
  | more _ _ _ _ _ _ _ _ record _ ih => exact ih (kept.record record)

theorem SendChunks.write_epoch {c d : State} {bytes : Bytes} {effects : List Effect}
    (sent : SendChunks w k cfg c bytes d effects) : d.write.epoch = c.write.epoch := by
  induction sent with
  | done => rfl
  | more _ _ _ _ _ _ _ _ record _ ih => exact ih.trans record.write_epoch

/-! ## One committed message -/

section Commit

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (p : Phase)

private theorem ak_serverHello :
    (commitMessage w k cfg c s m p).serverHello = (applyMessage w k cfg c s m).serverHello :=
  commitMessage_proj (·.serverHello) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p

end Commit

set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- One committed message keeps `AlertKeyKept`. A ServerHello comes before
either Finished (`WindowShape`), so it installs the handshake key at an
endpoint that has not sent its own Finished. -/
theorem AlertKeyKept.commit {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (window : WindowShape c) (kept : AlertKeyKept cfg c) :
    AlertKeyKept cfg (commitMessage w k cfg c s m p) := by
  obtain ⟨a1, a2, a3, a4⟩ := kept
  obtain ⟨hBefore, hWindow, hConnected, _⟩ := window
  simp only [AlertKeyKept, localFinished, commitW_write, commitW_earlyWrite,
    commitR_serverFinished, commitR_clientFinished, ak_serverHello] at a1 a2 a3 a4 ⊢
  simp only [IsApp, BeforeServerFinished, InClientWindow] at a3 hBefore hWindow hConnected ⊢
  cases hside : cfg.side <;> cases m <;> cases s <;> cases hph : c.phase <;>
    simp [nextPhase, hph, hside] at order a1 a2 a3 a4 hBefore hWindow hConnected ⊢
  all_goals (try (obtain ⟨_, _, rfl⟩ := order)); (try (obtain ⟨_, rfl⟩ := order)); (try subst order)
  all_goals (try simp only [applyMessage, installApplication, installEarly, installHandshake,
    setTraffic, startResponse])
  all_goals ((repeat' split) <;> simp_all)
  -- What `simp_all` leaves holds `Side.client = cfg.side` and `Side.server = cfg.side`.
  all_goals exact absurd (‹Side.client = cfg.side›.trans ‹Side.server = cfg.side›.symm) (by decide)

/-! ## Every step -/

theorem AlertKeyKept.consume {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat}
    (kept : AlertKeyKept cfg c) (window : WindowShape c)
    (consumed : Consume w k cfg c bytes d effects work) : AlertKeyKept cfg d := by
  induction consumed with
  | empty c => exact kept
  | «prefix» c bytes _ _ => exact kept
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    exact ih (kept.commit ‹nextPhase _ _ _ _ = some _› window)
      (window.commit ‹nextPhase _ _ _ _ = some _›)
  | malformed _ _ _ _ _ _ _ _ abort => exact AlertKeyKept.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact AlertKeyKept.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact AlertKeyKept.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact AlertKeyKept.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact AlertKeyKept.abort abort

theorem AlertKeyKept.deliver {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (kept : AlertKeyKept cfg c) (window : WindowShape c)
    (delivered : Deliver w k cfg c kind bytes d effects) : AlertKeyKept cfg d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact kept.consume window consumed
  case fatal => exact AlertKeyKept.erase cfg c
  case rejected => exact AlertKeyKept.abort (by assumption)
  case canceledRejected => exact AlertKeyKept.abort (by assumption)
  all_goals exact kept

theorem AlertKeyKept.bumpRead {c : State} (kept : AlertKeyKept cfg c) :
    AlertKeyKept cfg (TlsEngine.bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact kept

theorem AlertKeyKept.receiveRecord {c d : State} {r : TLSPlaintext} {effects : List Effect}
    (kept : AlertKeyKept cfg c) (window : WindowShape c)
    (received : ReceiveRecord w k cfg c r d effects) : AlertKeyKept cfg d := by
  cases received
  case plain =>
    rename_i delivered
    exact kept.deliver window delivered
  case encrypted =>
    rename_i delivered
    exact AlertKeyKept.deliver
      (AlertKeyKept.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) kept)
      (WindowShape.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) window) delivered
  case badHeader => exact AlertKeyKept.abort (by assumption)
  case badMac => exact AlertKeyKept.abort (by assumption)
  case badInner => exact AlertKeyKept.abort (by assumption)
  case skipExceeded => exact AlertKeyKept.abort (by assumption)
  case exhausted => exact AlertKeyKept.abort (by assumption)
  all_goals exact kept

theorem AlertKeyKept.localFlight {c d : State} {messages : List Body} {effects : List Effect}
    (kept : AlertKeyKept cfg c) (window : WindowShape c)
    (flight : LocalFlight w k cfg c messages d effects) : AlertKeyKept cfg d := by
  induction flight with
  | last _ _ _ order => exact kept.commit order window
  | more _ _ _ _ _ _ _ order _ _ _ _ ih =>
    exact ih (kept.commit order window) (window.commit order)

/-- A flight's final state keeps the planned state's keys up to their
counters: the ordinary key's epoch, and no early key where the planned
state has none. -/
theorem AlertKeyKept.flightSent {c planned sent : State} (kept : AlertKeyKept cfg planned)
    (same : sent.write.epoch = c.write.epoch) :
    AlertKeyKept cfg (sentFlight c planned sent) := by
  unfold sentFlight
  refine kept.slots _ _ ?_ ?_
  · split
    · rename_i h
      rw [same, h]
    · rfl
  · intro none_
    simp [none_]

/-- Every engine step keeps `AlertKeyKept`. -/
theorem AlertKeyKept.step {c d : State} {input : Input} {effects : List Effect}
    (kept : AlertKeyKept cfg c) (window : WindowShape c)
    (step : Step w k cfg c input d effects) : AlertKeyKept cfg d := by
  cases step
  case receive =>
    rename_i received
    exact kept.receiveRecord window received
  case malformedRecord => exact AlertKeyKept.abort (by assumption)
  case send =>
    rename_i order _ _ _ chunks _ _ emit
    have same := chunks.same
    exact emit.preserve _ (fun _ _ h => h)
      ((kept.chunks chunks).commit ((nextPhase_same same _ _).trans order) (window.same same))
  case sendFlight =>
    rename_i flight chunks _ _ emit
    exact emit.preserve _ (fun _ _ h => h)
      ((kept.localFlight window flight).flightSent chunks.write_epoch)
  case abortNegotiation => exact AlertKeyKept.abort (by assumption)
  case invalidSelectedBinder => exact AlertKeyKept.abort (by assumption)
  case invalidSelectedBinderFlight => exact AlertKeyKept.abort (by assumption)
  case application => exact kept.record ‹SendRecord _ _ _ _ _ _ _ _›
  case earlyApplication =>
    have after := kept.record ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case close =>
    have after := kept.record ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case cancelClose =>
    have after := kept.record ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case cancel =>
    have after := kept.record ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case truncatedEnd => exact AlertKeyKept.erase cfg c
  case transportFailure => exact AlertKeyKept.erase cfg c
  case internalFailure => exact AlertKeyKept.abort (by assumption)
  all_goals exact kept

theorem Reachable.alertKeyKept {e : Endpoint} (reach : Reachable w k cfg e) :
    AlertKeyKept cfg e.connection := by
  induction reach with
  | initial => exact AlertKeyKept.start cfg _
  | step before transition ih =>
    cases transition
    case input => exact ih.step before.windowShape ‹Step _ _ _ _ _ _ _›
    all_goals exact ih

/-! ## The protocol's key for the alert -/

/-- What a sender trace says before position `j`, read off the engine state:
this endpoint's own Finished; for a server, its ServerHello; for a client,
the ServerHello and HelloRetryRequest it received, its EndOfEarlyData and
the EncryptedExtensions answer to early data; and the number of its own
KeyUpdates. `earlyOffered` is the protocol's flag: the client's first
ClientHello carried "early_data", which a client still offering it without
a HelloRetryRequest has (its only ClientHello is the first). -/
structure SendView (cfg : Config) (c : State) (earlyOffered : Bool) (tr : List Tls.SendEv)
    (j : Nat) (updates : Nat) : Prop where
  finished : Tls.SentBefore tr j (.msg Tls.HsType.finished) ↔ localFinished cfg c = true
  keyUpdates : Tls.keyUpdatesBefore tr j = updates
  serverHello : cfg.side = .server →
    (Tls.SentBefore tr j (.msg Tls.HsType.serverHello) ↔ c.serverHello.isSome)
  received : cfg.side = .client → (Tls.HappenedBefore tr j .recvServerHello ↔ c.serverHello.isSome)
  retry : cfg.side = .client → (Tls.HappenedBefore tr j .recvRetry ↔ c.retry.isSome)
  endOfEarlyData : cfg.side = .client →
    (Tls.SentBefore tr j (.msg Tls.HsType.endOfEarlyData) ↔ c.earlyEnded = true)
  accepted : cfg.side = .client →
    (Tls.HappenedBefore tr j (.recvEncryptedExtensions true) ↔ c.earlyAccepted = true)
  rejected : cfg.side = .client →
    Tls.HappenedBefore tr j (.recvEncryptedExtensions false) → c.earlyAccepted = false
  offered : cfg.side = .client → c.earlyOffered = true → c.retry = none → earlyOffered = true
  clientHello : cfg.side = .client → c.hello.isSome →
    Tls.SentBefore tr j (.msg Tls.HsType.clientHello)

theorem alertName_plaintext {t : Traffic} {u : Nat} (h : t.epoch = .plaintext) :
    trafficName t u = .plaintext := by simp [trafficName, h]

theorem alertName_handshake {t : Traffic} {u : Nat} (h : t.epoch = .handshake) :
    trafficName t u = .handshake := by simp [trafficName, h]

theorem alertName_early {t : Traffic} {u : Nat} (h : t.epoch = .early) :
    trafficName t u = .early := by simp [trafficName, h]

theorem alertName_app {t : Traffic} {u : Nat} (h : IsApp t.epoch) :
    trafficName t u = .application u := by
  obtain ⟨tag, h⟩ := h
  simp [trafficName, h]

/-- RFC 8446 sections 4.4.4 and 6: the protocol name of the key the engine
writes an alert under, at a reachable live state, is the key
`Tls.RecordKeyOk` requires of an alert at any position of a sender trace
that agrees with the state. -/
theorem reachable_alert_recordKeyOk {e : Endpoint} (reach : Reachable w k cfg e)
    {earlyOffered : Bool} {tr : List Tls.SendEv} {j u : Nat}
    (view : SendView cfg e.connection earlyOffered tr j u) :
    Tls.RecordKeyOk (fromServerOf cfg) earlyOffered tr j
      (trafficName (recordTraffic cfg e.connection 21) u) .alert := by
  have kept := reach.alertKeyKept
  have early := reach.earlyWriteKept
  have shape := reach.recordsShape
  obtain ⟨a1, a2, a3, a4⟩ := kept
  set c := e.connection
  simp only [Tls.RecordKeyOk]
  cases hside : cfg.side
  · -- A client: the handshake key after the ServerHello, the early key while
    -- accepted early data is still being sent (`Tls.ClientAlertKey`).
    have hfs : fromServerOf cfg = false := by simp [fromServerOf, hside]
    rw [hfs]
    have lf : localFinished cfg c = c.clientFinished := by simp [localFinished, hside]
    by_cases fin : c.clientFinished = true
    · -- After its Finished the client holds no early key: the ordinary key.
      have none_ := a4 hside fin
      have traffic : recordTraffic cfg c 21 = c.write := by
        simp [recordTraffic, writeTraffic, none_]
      left
      refine ⟨view.finished.mpr (lf.trans fin), ?_⟩
      rw [traffic, alertName_app (a3 (lf.trans fin)), view.keyUpdates]
    · have notFin : ¬ Tls.SentBefore tr j (.msg Tls.HsType.finished) := by
        intro h
        exact fin (lf.symm.trans (view.finished.mp h))
      have lfFalse : localFinished cfg c = false := by simpa [lf] using fin
      right; right
      refine ⟨notFin, rfl, ?_⟩
      simp only [Tls.ClientAlertKey]
      by_cases acc : c.earlyAccepted = true ∧ c.earlyEnded = false
      · -- Accepted early data, EndOfEarlyData not yet sent: the early key.
        obtain ⟨offered, retry, some_, _, _⟩ := (early hside).2.2.2.2.2.2 acc.1 acc.2
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp some_
        have epoch := ((shape hside).2.2.2.1 t ht).1
        have traffic : recordTraffic cfg c 21 = t := by
          simp [recordTraffic, writeTraffic, hside, acc.1, acc.2, offered, retry, ht]
        rw [traffic, alertName_early epoch]
        have noRetry : ¬ Tls.HappenedBefore tr j .recvRetry := by
          intro h
          have r := (view.retry hside).mp h
          simp [retry] at r
        have noEoed : ¬ Tls.SentBefore tr j (.msg Tls.HsType.endOfEarlyData) := by
          intro h
          simp [(view.endOfEarlyData hside).mp h] at acc
        have noReject : ¬ Tls.HappenedBefore tr j (.recvEncryptedExtensions false) := by
          intro h
          simp [view.rejected hside h] at acc
        have off := view.offered hside offered retry
        by_cases hello : Tls.HappenedBefore tr j .recvServerHello
        · exact Or.inr (Or.inr ⟨hello, rfl, off, noRetry, noEoed, noReject⟩)
        · exact Or.inl ⟨hello, Or.inr ⟨rfl, off, noRetry⟩⟩
      · -- Otherwise the ordinary key: unprotected before the ServerHello,
        -- the handshake key after it.
        have traffic : recordTraffic cfg c 21 = c.write := by
          by_cases a : c.earlyAccepted = true
          · have ended : c.earlyEnded = true := by simpa [a] using acc
            simp [recordTraffic, writeTraffic, hside, a, ended]
          · simp [recordTraffic, hside, a]
        rw [traffic]
        cases hsh : c.serverHello with
        | none =>
          have plain := a1 lfFalse hsh
          rw [alertName_plaintext plain]
          have hello : ¬ Tls.HappenedBefore tr j .recvServerHello := by
            intro h
            have r := (view.received hside).mp h
            simp [hsh] at r
          exact Or.inl ⟨hello, Or.inl rfl⟩
        | some _ =>
          have hs : c.serverHello.isSome := by simp [hsh]
          rw [alertName_handshake (a2 lfFalse hs)]
          have hello := (view.received hside).mpr hs
          refine Or.inr (Or.inl ⟨hello, rfl, ?_⟩)
          by_cases a : c.earlyAccepted = true
          · have ended : c.earlyEnded = true := by simpa [a] using acc
            exact Or.inr (Or.inr (Or.inl ((view.endOfEarlyData hside).mpr ended)))
          · refine Or.inr (Or.inr (Or.inr ?_))
            intro h
            exact a ((view.accepted hside).mp h)
  · -- A server: unprotected before its ServerHello, its handshake key after
    -- it, its application key after its Finished.
    have hfs : fromServerOf cfg = true := by simp [fromServerOf, hside]
    rw [hfs]
    have traffic : recordTraffic cfg c 21 = c.write := by simp [recordTraffic, hside]
    rw [traffic]
    by_cases fin : localFinished cfg c = true
    · left
      exact ⟨view.finished.mpr fin, by rw [alertName_app (a3 fin), view.keyUpdates]⟩
    · have notFin : ¬ Tls.SentBefore tr j (.msg Tls.HsType.finished) :=
        fun h => fin (view.finished.mp h)
      have lfFalse : localFinished cfg c = false := by simpa using fin
      right; left
      refine ⟨notFin, rfl, ?_⟩
      cases hsh : c.serverHello with
      | none =>
        refine Or.inl ⟨fun h => ?_, alertName_plaintext (a1 lfFalse hsh)⟩
        have := (view.serverHello hside).mp h
        simp [hsh] at this
      | some _ =>
        have hs : c.serverHello.isSome := by simp [hsh]
        exact Or.inr ⟨(view.serverHello hside).mpr hs, alertName_handshake (a2 lfFalse hs)⟩

/-- The alert of an abort is sealed at the state with its held queue
emptied (`Abort.alert`), which has the same keys and history. -/
theorem abort_alert_traffic (c : State) :
    recordTraffic cfg { c with outgoing := [] } 21 = recordTraffic cfg c 21 := rfl

/-! ## Application data -/

/-- RFC 8446 sections 2 and 4.4.4: application data after this endpoint's
own Finished (`Step.application`, `appAllowed`) goes under the application
key of the current generation, as `Tls.RecordKeyOk` requires. -/
theorem reachable_application_recordKeyOk {e : Endpoint} (reach : Reachable w k cfg e)
    (allowed : appAllowed cfg e.connection true) {earlyOffered : Bool}
    {tr : List Tls.SendEv} {j u : Nat} (view : SendView cfg e.connection earlyOffered tr j u) :
    Tls.RecordKeyOk (fromServerOf cfg) earlyOffered tr j
      (trafficName (recordTraffic cfg e.connection 23) u) .appData := by
  obtain ⟨_, _, a3, a4⟩ := reach.alertKeyKept
  set c := e.connection
  simp only [appAllowed, ↓reduceIte] at allowed
  have fin : localFinished cfg c = true := by
    have own := allowed.2.2
    unfold localFinished
    split <;> simp_all
  have traffic : recordTraffic cfg c 23 = c.write := by
    cases hside : cfg.side
    · have none_ := a4 hside (by simpa [localFinished, hside] using fin)
      simp [recordTraffic, writeTraffic, none_]
    · simp [recordTraffic, writeTraffic, hside]
  simp only [Tls.RecordKeyOk]
  left
  exact ⟨view.finished.mpr fin, by rw [traffic, alertName_app (a3 fin), view.keyUpdates]⟩

/-- RFC 8446 sections 2.3, 4.2.10 and 4.5: 0-RTT data (`Step.earlyApplication`,
`earlyAllowed`) goes under the client's early key, after its first
ClientHello offered early data, before any HelloRetryRequest and before its
EndOfEarlyData, as `Tls.RecordKeyOk` requires. -/
theorem reachable_early_application_recordKeyOk {e : Endpoint} (reach : Reachable w k cfg e)
    (allowed : earlyAllowed cfg e.connection true) {earlyOffered : Bool}
    {tr : List Tls.SendEv} {j u : Nat} (view : SendView cfg e.connection earlyOffered tr j u) :
    Tls.RecordKeyOk (fromServerOf cfg) earlyOffered tr j
      (trafficName (recordTraffic cfg e.connection 23) u) .appData := by
  obtain ⟨_, _, _, a4⟩ := reach.alertKeyKept
  set c := e.connection
  simp only [earlyAllowed, ↓reduceIte] at allowed
  obtain ⟨client, offered, retry, waiting, some_, _⟩ := allowed
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp some_
  have epoch := ((reach.recordsShape client).2.2.2.1 t ht).1
  have traffic : recordTraffic cfg c 23 = t := by
    simp [recordTraffic, writeTraffic, client, offered, retry, waiting, ht]
  have notFinished : c.clientFinished = false := by
    cases h : c.clientFinished
    · rfl
    · simp [a4 client h] at ht
  have hfs : fromServerOf cfg = false := by simp [fromServerOf, client]
  have hello : c.hello.isSome := by
    cases h : c.hello with
    | none =>
      have has := ((reach.earlyWriteKept client).1).mp offered
      exact absurd has (helloOf_none h)
    | some _ => rfl
  simp only [Tls.RecordKeyOk]
  right
  refine ⟨fun h => ?_, hfs, by rw [traffic, alertName_early epoch],
    view.offered client offered retry, view.clientHello client hello, fun h => ?_, fun h => ?_⟩
  · have f := view.finished.mp h
    simp [localFinished, client, notFinished] at f
  · have r := (view.retry client).mp h
    simp [retry] at r
  · have r := (view.endOfEarlyData client).mp h
    simp [waiting] at r

#print axioms Reachable.alertKeyKept
#print axioms reachable_alert_recordKeyOk
#print axioms reachable_application_recordKeyOk
#print axioms reachable_early_application_recordKeyOk

end

end TlsEngine

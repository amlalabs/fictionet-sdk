import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocAux
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredReads

/-! # The log stays correct across a timeout that counts for the probes of a closed window

`expiryEntries_ok`: after the expiry, of the probes' timer or of the retransmission timer, the advice to IP once R1
is reached (RFC 9293 section 3.8.3) and the first report of R1 to the user leave the log correct, and nothing owed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable (extendLast)
open TcpLayerTopTimersAuxRfc
open TcpLayerTopTimersTickEcnRfc (entries_extendLast)
open TcpLayerRetransmitTimeout (r1Reached firstR1 zeroWindow)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {Secret Bf Rn : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
  {offer : Nat → List (Option Bool)} {handed : Bool}

/-- A correct log at `now` that owes nothing and whose last reaction has ended. -/
structure LogAt (cfgOf : Secret → LocalConfig) (secret : Secret)
    (offer : Nat → List (Option Bool)) (handed : Bool) (now : Nat) (inc : Inc Msg) : Prop where
  ok : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handed
  pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
    (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt)
  times : ∀ y ∈ entries inc.log, y.time ≤ now
  reacted : NotInRxOrLossReaction (entries inc.log)

/-- `LogAt` after an entry that adds nothing to the protocol log. -/
theorem LogAt.of_snoc {inc : Inc Msg} {now : Nat} (kind : TimerAuxEntry)
    (isTimer : kind = .timerExpired ∨ kind = .negativeAdvice ∨ kind = .reportR1)
    (ok : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handed)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (times : ∀ y ∈ entries inc.log, y.time ≤ now)
    (reacted : (kind.toEntry (M := Msg) now).isReaction = true → NotInRxOrLossReaction (entries inc.log))
    (cond : ∀ net, TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now kind) :
    LogAt cfgOf secret offer handed now (extendLast inc (.entry (kind.toEntry now))) := by
  obtain ⟨net, hnet, own, trace⟩ := ok
  have same : proj (entries inc.log ++ [kind.toEntry now]) = proj (entries inc.log) := by
    rcases isTimer with rfl | rfl | rfl <;>
      simp [proj, List.filterMap_append, TimerAuxEntry.toEntry, Entry.event?]
  obtain ⟨trace', pending', reacted'⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened now kind trace pending times reacted
      (by rw [same]; exact trace.2.2.2.2.1) (cond net)
      (by rcases isTimer with rfl | rfl | rfl <;> trivial)
  have cookie := TcpLayerCookie.any_isRebuilt_snoc_entry inc.own (kind.toEntry now)
  refine ⟨⟨net, hnet, fun ev member => ?_, ?_⟩, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp (show ev ∈ inc.own ++ [Ev.entry (kind.toEntry now)] from member)
      with old | new
    · exact own ev old
    · obtain rfl := List.mem_singleton.mp new
      rcases isTimer with rfl | rfl | rfl <;> trivial
  · rw [entries_extendLast]
    exact trace'.cookie_eq cookie.symm
  · rw [entries_extendLast]
    change NoPendingEndpointObligations _ _ _ _ ((inc.own ++ [Ev.entry _]).any Ev.isRebuilt)
    rw [cookie]
    exact pending'
  · rw [entries_extendLast]
    intro y member
    rcases List.mem_append.mp member with old | new
    · exact times y old
    · obtain rfl := List.mem_singleton.mp new
      rcases isTimer with rfl | rfl | rfl <;> exact Nat.le_refl _
  · rw [entries_extendLast]
    exact reacted'

private theorem LogAt.snoc {inc : Inc Msg} {now : Nat} (log : LogAt cfgOf secret offer handed now inc)
    (kind : TimerAuxEntry) (isTimer : kind = .timerExpired ∨ kind = .negativeAdvice ∨ kind = .reportR1)
    (cond : ∀ net, TimerAuxCond net tcpEndpointConfig inc.agreed (entries inc.log) now kind) :
    LogAt cfgOf secret offer handed now (extendLast inc (.entry (kind.toEntry now))) :=
  .of_snoc kind isTimer log.ok log.pending log.times (fun _ => log.reacted) cond

/-- The entries of a timeout after its expiry. -/
theorem expiryEntries_ok {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : Nat} {expiry : Entry Msg}
    (is : Expiry inc.agreed (entries inc.log) now expiry)
    (expired : LogAt cfgOf secret offer handed now (extendLast inc (.entry expiry)))
    (waits : windowWaits inc.agreed (entries inc.log) = true) (stall : ProbeStall row inc.agreed (entries inc.log))
    (closed : zeroWindow row = true) (idle : row.send.max = row.send.una) :
    LogAt cfgOf secret offer handed now (TcpLayerTopFrame.Inc.appendOwn inc ((expiryEntries expiry now (r1Reached row)
      (firstR1 row && TcpLayerRetransmitTimeout.reportsOn row)).map Ev.entry)) := by
  cases hit : r1Reached row with
  | false =>
    rw [show firstR1 row = false by simp [firstR1, hit]]
    exact expired
  | true =>
    have advised := expired.snoc .negativeAdvice (.inr (.inl rfl)) fun _ => trivial
    cases firstR1 row && TcpLayerRetransmitTimeout.reportsOn row with
    | false =>
      rw [show TcpLayerTopFrame.Inc.appendOwn inc ((expiryEntries expiry now true false).map Ev.entry) =
        extendLast (extendLast inc (.entry expiry)) (.entry (.negativeAdvice now)) by
          simp [TcpLayerTopFrame.Inc.appendOwn, extendLast, expiryEntries]]
      exact advised
    | true =>
      obtain ⟨started, three⟩ := (stall.counted closed idle).2.mp hit
      have log : entries (extendLast (extendLast inc (.entry expiry))
          (.entry (TcpLayerTopTimersAuxRfc.TimerAuxEntry.toEntry now .negativeAdvice))).log =
          entries inc.log ++ expiryEntries expiry now true false := by
        rw [entries_extendLast, entries_extendLast]
        simp [expiryEntries, TcpLayerTopTimersAuxRfc.TimerAuxEntry.toEntry]
      have timers : ∀ e ∈ expiryEntries expiry now true false, TimerOnly e := fun e member => by
        simp only [expiryEntries, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at member
        rcases member with rfl | rfl
        · rcases is with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> trivial
        · trivial
      have reported := advised.snoc .reportR1 (.inr (.inr rfl)) fun _ => .inr (by
        change windowWaits inc.agreed _ = true ∧ windowProbesAnswered inc.agreed _ = false ∧
          decide (3 ≤ (windowProbes inc.agreed _).2.1) = true
        rw [log, windowWaits_append_timerOnly _ _ _ timers, windowProbesAnswered_append_timerOnly _ _ _ timers,
          windowProbes_expiryEntries, windowProbes_expiry _ _ is]
        simp only [started, ↓reduceIte]
        exact ⟨waits, windowProbesAnswered_of_some started, decide_eq_true three⟩)
      rw [show TcpLayerTopFrame.Inc.appendOwn inc ((expiryEntries expiry now true true).map Ev.entry) =
        extendLast (extendLast (extendLast inc (.entry expiry)) (.entry (.negativeAdvice now)))
          (.entry (.report now .excessiveRetransmission)) by
          simp [TcpLayerTopFrame.Inc.appendOwn, extendLast, expiryEntries]]
      exact reported

end TcpLayerTopTimersTickProbe

import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocAux
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredEntry
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiryEntries
import TcpLayer.Lemmas.Timers.Tick.Probe.NotR2

/-! # The log stays correct across a timeout of the probes' timer

`probeEntries_ok`: a record's last log stays correct, and owes nothing, when a row that
probes the peer's closed window counts a timeout below R2: the expiry, the advice to IP once
R1 is reached (RFC 9293 section 3.8.3) and the first report of R1 to the user. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable (extendLast)
open TcpLayerTopTimersAuxRfc
open TcpLayerTopTimersTickEcnRfc (entries_extendLast entries_time_le)
open TcpLayerRetransmitTimeout (r1Reached firstR1 since r2Due zeroWindow)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {Secret Bf Rn : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
  {offer : Nat → List (Option Bool)} {handed : Bool}

theorem probeEntries_ok {row : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handed)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (timeOrder : ∀ ev ∈ inc.log, ∀ t, ev.time = some t → t ≤ now.val)
    (waits : windowWaits inc.agreed (entries inc.log) = true)
    (stall : ProbeStall row inc.agreed (entries inc.log)) (timer : ProbeTimer row inc.agreed (entries inc.log))
    (closed : zeroWindow row = true) (idle : row.send.max = row.send.una)
    (setting : r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig (entries inc.log)) =
      if row.settings.r2_ms = seq.FAR then none
      else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val))
    (below : row.retrans.first_handoff = .None → ∃ el, seq.sub0 now (since row) = ok el ∧ r2Due row el = false)
    (notExpired : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false) :
    LogAt cfgOf secret offer handed now.val
      (TcpLayerTopFrame.Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)) := by
  obtain ⟨ok1, pending1⟩ := probe_expired_ok hok pending timeOrder
    (notR2_of_probe stall timer closed idle setting below) notExpired
  have log1 : LogAt cfgOf secret offer handed now.val
      (extendLast inc (.entry (.probeExpired now.val))) := by
    refine ⟨ok1, ?_, ?_, ?_⟩
    · change NoPendingEndpointObligations _ _ _ _ ((inc.own ++ [Ev.entry _]).any Ev.isRebuilt)
      rw [TcpLayerCookie.any_isRebuilt_snoc_entry]
      exact pending1
    · rw [entries_extendLast]
      intro y member
      rcases List.mem_append.mp member with old | new
      · exact entries_time_le timeOrder y old
      · obtain rfl := List.mem_singleton.mp new
        exact Nat.le_refl _
    · rw [entries_extendLast]
      exact notInRxOrLossReaction_snoc_barrier _ _ rfl (fun _ _ h => by cases h)
        (fun _ _ h => by cases h)
  cases handoff : row.retrans.first_handoff with
  | Deferred =>
    rw [rowProbeEntries_put_off handoff]
    exact log1
  | None =>
    rw [rowProbeEntries_counted handoff]
    exact expiryEntries_ok (.inl ⟨rfl, timer.counted handoff⟩) log1 waits stall closed idle

end TcpLayerTopTimersTickProbe

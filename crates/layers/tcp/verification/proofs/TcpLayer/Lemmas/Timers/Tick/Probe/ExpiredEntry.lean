import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk

/-! # The entry of an expiry of the probes' timer

`probe_expired_ok`: a record's last log stays correct, and owes nothing, when an expiry of
the timer of the closed window's probes (RFC 9293 §3.8.6.1) is added at a time when neither
R2 nor the user timeout is reached. -/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable (extendLast)
open TcpLayerTopTimersTickEcnRfc (entries_extendLast entries_time_le)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

theorem probe_expired_ok {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {inc : Inc Msg} {now : Nat} {offer : Nat → List (Option Bool)} {handed : Bool}
    (hok : inc.Ok cfgOf secret 0 tcpEndpointConfig offer handed)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (timeOrder : ∀ ev ∈ inc.log, ∀ t, ev.time = some t → t ≤ now)
    (notR2 : probePutOff inc.agreed (entries inc.log) = false → ∀ r2, (windowThresholds tcpEndpointConfig (entries inc.log)).2 = some r2 →
      windowProbesReached inc.agreed (entries inc.log ++ [.probeExpired now]) now r2 = true →
      windowProbesAnswered inc.agreed (entries inc.log) = true)
    (notExpired : userTimeoutExpiredAt inc.agreed (entries inc.log) now = false) :
    let expired := extendLast inc (.entry (.probeExpired now))
    expired.Ok cfgOf secret 0 tcpEndpointConfig offer handed ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries expired.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by
  dsimp only
  obtain ⟨net, hnet, own, trace⟩ := hok
  refine ⟨⟨net, hnet, ?_, ?_⟩, ?_⟩
  · intro ev member
    change ev ∈ inc.own ++ [Ev.entry (Entry.probeExpired now)] at member
    rcases List.mem_append.mp member with old | new
    · exact own ev old
    · obtain rfl := List.mem_singleton.mp new
      trivial
  · rw [entries_extendLast]
    refine TcpProtoSpec.EndpointTraceUntimed.cookie_eq
      (TcpLayerTopDataRfcTick.endpointTraceUntimed_snoc_timerOrAdvice
        (Or.inr (Or.inr (Or.inr ⟨now, rfl⟩))) trace pending (entries_time_le timeOrder) ?_ nofun)
      (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
    intro t same
    simp [Entry.ecnHoldExpiry?] at same
  · rw [entries_extendLast]
    exact TcpLayerTopDataReclaim.noPending_snoc_probeExpired pending notR2 notExpired

end TcpLayerTopTimersTickProbe

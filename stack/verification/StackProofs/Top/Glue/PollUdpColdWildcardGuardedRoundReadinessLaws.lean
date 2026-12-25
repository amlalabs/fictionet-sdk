import StackProofs.Top.Glue.PollUdpColdWildcardGuardedRoundReadinessRun
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeDevice

/-! # The laws of the resolving egress loop with two conditions

`ColdWildcardGuardedRoundFrom` is the round as the finite loop uses it: from a
fixed state `origin`, where the loop began, with the device writes before the
round and the ones the round made. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- One round reached from `origin` with the Link history `links`. The same
events and writes lead to the round's start and go on through the round. -/
def ColdWildcardGuardedRoundFrom
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (live : State → List PollLinkEv → Prop) (turnReady : Stack R MB → List PollLinkEv → Prop)
    (origin : State) (links : List PollLinkEv)
    (tcpIdle : Bool) (start : State) (before : Bool) (history : ColdWildcardResolvingHistory)
    (result : EgressAdvance State) (final : ColdWildcardResolvingHistory) (reports : List Ab) : Prop :=
  ∃ earlier earlierFrames added frames,
    EgressLinkDeviceLeg driver now (fun s h => live s h ∧ turnReady s.ifaceState.stack h)
      origin start links earlier earlierFrames ∧
    ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
      start before history (links ++ earlier) result final reports added frames

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {live : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → List PollLinkEv → Prop}
variable {turnReady : Stack R MB → List PollLinkEv → Prop}

/-- The laws of the finite loop from the turn laws. `live` is the weak condition.
The strong one adds `turnReady`, and no lower step and no stop has to keep it. -/
theorem ColdWildcardResolvingResumeLaws.of_turn_laws
    (laws : EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp live turnReady)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) (origin : State) (links : List PollLinkEv) :
    ColdWildcardResolvingResumeLaws driver now tcp udp isIp udpEmpty c₀ facts₀ n
      (fun s => EgressLinkDeviceReached driver now live origin s links)
      (fun s => EgressLinkDeviceReached driver now
        (fun s h => live s h ∧ turnReady s.ifaceState.stack h) origin s links)
      (ColdWildcardGuardedRoundFrom driver now tcp udp isIp udpEmpty c₀ facts₀ n live turnReady origin links)
      (ColdWildcardResolvingGuardedReports udp c₀ facts₀ n
        fun s => EgressLinkDeviceReached driver now live origin s links) := by
  refine .of_link_device (fun run => laws.drain run) laws.expire laws.textWaits laws.sweep ?_ ?_
  · intro idle start before result history run _ strong at_
    obtain ⟨earlier, earlierFrames, leg⟩ := strong.leg
    obtain ⟨final, reports, added, frames, round⟩ :=
      coldWildcard_guarded_round_readiness laws storage sendFacts run leg.atOut.1 leg.atOut.2 at_
    obtain ⟨⟨atOut, device⟩, atFinal, extend⟩ := round.reached
    rw [List.append_assoc] at atOut
    have writes := leg.device.append device
    refine ⟨final, reports, ⟨_, _, _, _, leg, round⟩, ?_, extend⟩
    cases result with
    | next mid changed =>
      exact ⟨⟨_, _, atOut.1, writes⟩, ⟨_, _, ⟨atOut.1, atOut.2 _ _ rfl⟩, writes⟩, atFinal⟩
    | stop => exact ⟨⟨_, _, atOut.1, writes⟩, atFinal⟩
  · intro start set history run reached at_
    obtain ⟨final, reports, pull⟩ := coldWildcardResolving_guarded_reports
      (driver := driver) (now := now) (tcp := tcp) (isIp := isIp) (.unconditional storage sendFacts) storage sendFacts run trivial at_
    have pull := pull.with_ready (ready := fun s => EgressLinkDeviceReached driver now live origin s links)
      fun clock run => reached.then fun _ atStart =>
        EgressLinkDeviceReached.withoutFrames rfl (laws.pull clock run atStart)
    obtain ⟨atOut, atFinal, extend⟩ := pull.reached
    exact ⟨final, reports, pull, atOut, atFinal, extend⟩

#print axioms ColdWildcardResolvingResumeLaws.of_turn_laws

end StackGlue.Poll

import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundRun

/-! # The laws a finite run of rounds and resumes needs, while cold wildcards wait

The resolving form of `ColdWildcardEgressGuardedLaws`, proved from the native
calls of one round. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- What each piece of the egress loop does to the whole-stack condition and the
resolving history. -/
structure ColdWildcardResolvingGuardedLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (ready : State → Prop) : Prop where
  lower : ∀ {start : State} {stack : Stack R MB} {dev : D} {before continues changed : Bool},
    LowerDrain driver now start.ifaceState.stack start.dev before stack dev continues changed →
    ready start → ready { start with ifaceState := { start.ifaceState with stack }, dev }
  round : ∀ idle {start : State} {before : Bool} {result : EgressAdvance State}
    {history : ColdWildcardResolvingHistory},
    egressRound isIp udpEmpty idle driver now tcp udp start before = ok result →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    match result with
    | .next next _ => history.ReachesGuarded ready udp c₀ facts₀ n next
    | .stop out _ _ => history.ReachesGuarded ready udp c₀ facts₀ n out
  pull : ∀ {start : State} {set : Sockets} {history : ColdWildcardResolvingHistory},
    udpPulled udp start = ok set →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    history.ReachesGuarded ready udp c₀ facts₀ n { start with sockets := set }
  textWaits : TextWaitsKept tcp ready
  finish : ∀ {start : State} {set : Sockets} {swept : Bool},
    sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
    ready start → ready { start with sockets := set }

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

theorem ColdWildcardResolvingGuardedNativeLaws.toIterationLaws
    (laws : ColdWildcardResolvingGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n ready)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ColdWildcardResolvingGuardedLaws driver now tcp udp isIp udpEmpty c₀ facts₀ n ready := by
  refine ⟨fun run startReady => (laws.lowerDrain run startReady).run.2, fun idle {_ _ result _} run r a => ?_,
    fun run r a => ?_, laws.textWaits, laws.finish⟩
  · obtain ⟨final, _, round⟩ := coldWildcardResolving_guarded_egress_round laws storage sendFacts run r a
    obtain ⟨atReady, at_, extend⟩ := round.reached
    cases result <;> exact ⟨atReady, ColdWildcardResolvingHistory.reaches_iff.mpr ⟨final, at_, extend⟩⟩
  · obtain ⟨final, _, pull⟩ := coldWildcardResolving_guarded_reports laws storage sendFacts run r a
    obtain ⟨atReady, at_, extend⟩ := pull.reached
    exact ⟨atReady, ColdWildcardResolvingHistory.reaches_iff.mpr ⟨final, at_, extend⟩⟩

#print axioms ColdWildcardResolvingGuardedNativeLaws.toIterationLaws

end StackGlue.Poll

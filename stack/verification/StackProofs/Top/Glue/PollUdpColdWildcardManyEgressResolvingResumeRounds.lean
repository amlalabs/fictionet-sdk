import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundRun
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundTurns
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeCalls

/-! # The laws of the egress loop from the guarded round and pull

The round and the pull before a resume are the native ones proved in
`PollUdpColdWildcardManyEgressResolvingGuardedRoundRun`, with their receipts. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready turnReady : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

/-- One condition at every native step. -/
theorem ColdWildcardResolvingGuardedNativeLaws.toResumeLaws
    (laws : ColdWildcardResolvingGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n ready)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ColdWildcardResolvingResumeLaws driver now tcp udp isIp udpEmpty c₀ facts₀ n ready ready
      (fun idle => ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty idle c₀ facts₀ n ready)
      (ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready) := by
  refine ⟨fun run start => ?_, laws.expire, fun idle start before result history run start_ _ at_ => ?_, fun run start at_ => ?_,
    laws.finish⟩
  · have next := (laws.lowerDrain run start).run.2
    exact ⟨next, fun _ => next⟩
  · obtain ⟨final, reports, round⟩ :=
      coldWildcardResolving_guarded_egress_round laws storage sendFacts run start_ at_
    obtain ⟨ready, atOut, extend⟩ := round.reached
    exact ⟨final, reports, round, (by cases result <;> first | exact ⟨ready, ready, atOut⟩ | exact ⟨ready, atOut⟩), extend⟩
  · obtain ⟨final, reports, pull⟩ :=
      coldWildcardResolving_guarded_pull_after_retry laws storage sendFacts run start at_
    obtain ⟨ready, atOut, extend⟩ := pull.reached
    exact ⟨final, reports, pull, ready, atOut, extend⟩

/-- `turnReady` is the stronger condition, needed inside a round only. The drain at the start of a phase
gives it when the scheduler goes on, and the pull before a resume and the final
sweep do without it. -/
theorem ColdWildcardResolvingResumeLaws.of_guarded_rounds
    (drain : ∀ {start : State} {stack : Stack R MB} {dev : D} {before continues changed : Bool},
      LowerDrain driver now start.ifaceState.stack start.dev before stack dev continues changed → ready start →
      ready { start with ifaceState := { start.ifaceState with stack }, dev } ∧
        (continues = true → turnReady { start with ifaceState := { start.ifaceState with stack }, dev }))
    (expire : ∀ {start : State} {ip : StackEffect.StackIp R MB},
      fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
      ready start → ready (start.withIp ip))
    (weaken : ∀ {state : State}, turnReady state → ready state)
    (rounds : ColdWildcardResolvingGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n turnReady)
    (pulls : ∀ {start : State} {after : UdpSockets} {tick : U64} {history : ColdWildcardResolvingHistory} {handed : Bool},
      Stack.impl.last_now start.ifaceState.stack = ok tick →
      sockets.udp.UdpSockets.pull_all udp start.sockets.udp tick = ok (handed, after) →
      ready start → history.At udp c₀ facts₀ n start.sockets →
      ready { start with sockets := { start.sockets with udp := after } })
    (finish : ∀ {start : State} {set : Sockets} {swept : Bool},
      sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
      ready start → ready { start with sockets := set })
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ColdWildcardResolvingResumeLaws driver now tcp udp isIp udpEmpty c₀ facts₀ n ready turnReady
      (fun idle => ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty idle c₀ facts₀ n turnReady)
      (ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready) := by
  have plain : ColdWildcardResolvingGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n fun _ : State => True :=
    { clock := fun _ _ => trivial
      lowerStep := fun _ _ => trivial
      expire := fun _ _ => trivial
      turn := fun run _ at_ => ColdWildcardResolvingGuardedTransportLaws.turn
        ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩ storage sendFacts run
        trivial at_
      pull := fun _ _ _ _ => trivial
      finish := fun _ _ => trivial }
  refine ⟨drain, expire, fun idle start before result history run _ start_ at_ => ?_,
    @fun start set history run start_ at_ => ?_, finish⟩
  · obtain ⟨final, reports, round⟩ :=
      coldWildcardResolving_guarded_egress_round rounds storage sendFacts run start_ at_
    obtain ⟨turn, atOut, extend⟩ := round.reached
    exact ⟨final, reports, round,
      (by cases result <;> first | exact ⟨weaken turn, turn, atOut⟩ | exact ⟨weaken turn, atOut⟩), extend⟩
  · obtain ⟨final, reports, pull⟩ :=
      coldWildcardResolving_guarded_pull_after_retry plain storage sendFacts run trivial at_
    have pull : ColdWildcardResolvingGuardedPull udp c₀ facts₀ n ready start history set final reports := by
      cases pull with
      | skipped udpNext _ at_ => exact .skipped udpNext start_ at_
      | pulled tcpNext clock drained frame done _ atOut =>
        exact .pulled tcpNext clock drained frame done (pulls clock drained start_ at_) atOut
    obtain ⟨ready, atOut, extend⟩ := pull.reached
    exact ⟨final, reports, pull, ready, atOut, extend⟩

#print axioms ColdWildcardResolvingGuardedNativeLaws.toResumeLaws
#print axioms ColdWildcardResolvingResumeLaws.of_guarded_rounds

end StackGlue.Poll

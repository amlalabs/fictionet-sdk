import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedSchedule
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun
import StackProofs.Top.Glue.PollEgressUdpLive

/-! # Exact native pull evidence for the indexed UDP scheduler

The transport wrapper's actual pull_all discharges a pending UDP report and
any refill. The native ordered trace gives the scheduler's exact history
extension at the returned sockets.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The scheduler's actual UDP pull, with its whole ordered report trace.
Either initial table stage is accepted and the output is the ordinary table
with no refusal pending. -/
theorem coldWildcardMany_egress_pull_all
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {before : Sockets} {after : UdpSockets} {tick : U64}
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp before.udp tick = ok (handed, after))
    {history : ColdWildcardEgressHistory} (initial : history.At udp c₀ facts₀ n before) :
    let mem := udp.fictionet_layer_udpmemoryMemoryInst
    after.count = n ∧ after.udp.send_error = none ∧
    ∃ q tagged b obs,
      b.u = after.udp ∧ b.refusal = none ∧ b.Table mem c₀ facts₀ n ∧
      ColdWildcardManyPullTrace mem c₀ facts₀ n tick
        ⟨before.udp.udp, history.events.ordinary, history.events.pulls, q, tagged,
          history.tracked, history.refusal, history.events.wildcards⟩ b obs ∧
      ColdWildcardManyPullTotals
        ⟨before.udp.udp, history.events.ordinary, history.events.pulls, q, tagged,
          history.tracked, history.refusal, history.events.wildcards⟩ b obs ∧
      history.Reaches udp c₀ facts₀ n { before with udp := after } := by
  intro mem
  obtain ⟨count, initial⟩ := initial
  have owing : ∃ q tagged, ColdWildcardManyOwingState mem c₀ facts₀ n before.udp.udp
      history.events.ordinary history.events.pulls q tagged history.tracked history.refusal := by
    rcases initial with initial | initial
    · obtain ⟨q, tagged, table⟩ := initial
      exact ⟨q, tagged, table.toOwing⟩
    · exact initial
  obtain ⟨q, tagged, owing⟩ := owing
  obtain ⟨quiet, b, obs, actual, noRefusal, table, trace, totals⟩ :=
    owing.pull_all udp storage sendFacts history.events.wildcards run
  have countAfter := (udp_pull_all_preserves_count run).trans count
  refine ⟨countAfter, quiet, q, tagged, b, obs, actual, noRefusal, table, trace, totals, ?_⟩
  obtain ⟨ordinaryAdded, ordinaryEq⟩ := totals.events
  let finalHistory : ColdWildcardEgressHistory := ⟨⟨b.l, b.h, b.wcLog⟩, b.tracked, b.refusal⟩
  let added : ColdWildcardEgressEvents :=
    ⟨ordinaryAdded, obs.flatMap (fun o => o.2.ordinaryItems o.1), obs.flatMap (fun o => o.2.logItems)⟩
  refine ⟨finalHistory, added, ⟨countAfter, Or.inl ⟨b.q, b.tagged, ?_⟩⟩, ?_⟩
  · rw [← actual]
    exact table
  · change (⟨b.l, b.h, b.wcLog⟩ : ColdWildcardEgressEvents) = history.events.append added
    rw [ordinaryEq, totals.history, totals.log]
    rfl

variable {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

/-- Guarded scheduler pull law. The local ambient law receives the actual
stack clock read and the exact native UDP wrapper replacement. The native
pull theorem supplies the independent indexed history at the same return. -/
theorem coldWildcardMany_guarded_egress_pull_all
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (frame : ∀ {state : State} {after : UdpSockets} {tick : U64} {handed : Bool},
      Stack.impl.last_now state.ifaceState.stack = ok tick →
      sockets.udp.UdpSockets.pull_all udp state.sockets.udp tick = ok (handed, after) →
      ready state → ready { state with sockets := { state.sockets with udp := after } })
    {state : State} {after : UdpSockets} {tick : U64}
    (clock : Stack.impl.last_now state.ifaceState.stack = ok tick)
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp state.sockets.udp tick = ok (handed, after))
    {history : ColdWildcardEgressHistory}
    (startReady : ready state) (initial : history.At udp c₀ facts₀ n state.sockets) :
    history.ReachesGuarded ready udp c₀ facts₀ n { state with sockets := { state.sockets with udp := after } } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, reached⟩ :=
    coldWildcardMany_egress_pull_all storage sendFacts run initial
  exact ⟨frame clock run startReady, reached⟩

#print axioms coldWildcardMany_egress_pull_all
#print axioms coldWildcardMany_guarded_egress_pull_all

end StackGlue.Poll

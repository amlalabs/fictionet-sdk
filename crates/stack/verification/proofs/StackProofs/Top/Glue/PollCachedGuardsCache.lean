import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Top.Glue.PollCachedGuardsCore
import StackProofs.Top.Glue.PollReceivePrepPull
import FictionetStack.Groups.sockets_tcp_TcpSockets_sweep_leaving_loop
import UdpLayer.Top.Wake
import TcpLayer.Effect.Tcp.LayerWake
import FictionetStack.Groups.sockets_tcp_TcpSockets_settle_pending
import StackProofs.Effect.Sockets.FinishEgressPoll

/-! Closing-sweep idle wake invariants (`settle_pending`, `finish_egress_poll`, empty UDP tables). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ClosingWakeInvariants

variable {TM UM TE UE B G C O U P Rows Addr : Type}

/-- `TcpSockets.settle_pending` unconditionally establishes the `PollWake`
`tcpIdle` invariant: if the post-settle table has `count = 0` and
`pending = false`, then `Tcp.wake` is `U64.MAX`. -/
theorem tcp_settle_pending_idle_wake
    (tcp : sockets.TcpMemory TM TE B G C O)
    {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {told : Bool}
    (settled : sockets.tcp.TcpSockets.settle_pending tcp ts = ok (told, ts')) :
    ts'.count = 0#usize → ts'.pending = false →
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
      tcp.fictionet_layer_tcpmemoryMemoryInst ts'.host = ok core.num.U64.MAX := by
  intro hCount hPending
  obtain ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, _, w, hWake, rfl⟩ | ⟨_, hSome, rfl⟩⟩ :=
    StackEffect.tcpSockets_settle_pending_iff.mp settled
  · cases hPending
  · have hMax : w = core.num.U64.MAX := by simpa using hPending
    rw [← hMax]
    exact hWake
  · exact (hSome hCount).elim

/-- `SocketSet.finish_egress_poll` establishes the `PollWake` `tcpIdle`
invariant: when `touched && pending`, `settle_pending` proves it
unconditionally; otherwise it inherits the pre-sweep idle invariant. -/
theorem tcp_finish_egress_poll_idle_wake
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {swept : Bool}
    (finished : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, ss'))
    (preIdle : (ss.tcp.touched = false ∨ ss.tcp.pending = false) →
      ss.tcp.count = 0#usize → ss.tcp.pending = false →
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
        tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok core.num.U64.MAX) :
    ss'.tcp.count = 0#usize → ss'.tcp.pending = false →
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
      tcp.fictionet_layer_tcpmemoryMemoryInst ss'.tcp.host = ok core.num.U64.MAX := by
  replace finished := StackEffect.socketSet_finish_egress_poll_ran finished
  obtain ⟨_, _, finished, -, -, rfl⟩ := finished
  unfold sockets.upper.SocketSet.finish_tcp_poll at finished
  cases hTouched : ss.tcp.touched with
  | false =>
    simp only [hTouched, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at finished
    obtain ⟨_, rfl⟩ := finished
    exact preIdle (.inl hTouched)
  | true =>
    simp only [hTouched, ↓reduceIte] at finished
    obtain ⟨⟨entries, epoch', room'⟩, _, finished⟩ := Library.bind_ok_inv finished
    simp only [uncurry_apply_pair] at finished
    cases hPend : ss.tcp.pending with
    | true =>
      simp only [hPend, ↓reduceIte] at finished
      obtain ⟨⟨_, ts'⟩, hSettle, hRest⟩ := Library.bind_ok_inv finished
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRest)
      exact tcp_settle_pending_idle_wake tcp hSettle
    | false =>
      simp only [hPend, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at finished
      obtain ⟨_, rfl⟩ := finished
      intro hCount _
      exact preIdle (.inr hPend) hCount hPend

/-- Discharge the `PollWake` `udpIdle` invariant directly from `UdpNoNamedEmpty`. -/
theorem udp_idle_wake_of_no_named_empty
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (rowsLaw : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {us : sockets.udp.UdpSockets UM UE U P Rows Addr} {count : Usize}
    (countRead : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      us.udp.rows = ok count)
    (noNamedEmpty : UdpNoNamedEmpty udp us) :
    us.count = 0#usize →
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
      udp.fictionet_layer_udpmemoryMemoryInst us.udp = ok core.num.U64.MAX :=
  fun hZero => UdpLayerTop.wake_idle _ rowsLaw countRead (noNamedEmpty count countRead hZero)

end ClosingWakeInvariants

#print axioms tcp_settle_pending_idle_wake
#print axioms tcp_finish_egress_poll_idle_wake
#print axioms udp_idle_wake_of_no_named_empty

end StackGlue.Poll

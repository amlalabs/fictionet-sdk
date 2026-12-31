import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Effect.TcpQuietWake
import StackProofs.Top.Glue.PollCachedGuardsCore
import StackProofs.Top.Glue.PollReceivePrepPull
import FictionetStack.Groups.sockets_tcp_TcpSockets_sweep_leaving_loop
import UdpLayer.Top.Wake
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestLoop
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Effect.Tcp.EarliestNearMaxLoop
import TcpLayer.Effect.Tcp.LayerWake
import FictionetStack.Groups.sockets_tcp_TcpSockets_settle_pending
import StackProofs.Effect.Sockets.FinishEgressPoll

/-! Cache-write preservation (`single_row_idle_wake`, `egress_done`, `mark_input`,
`pull_transports`) and closing-sweep idle wake invariants (`settle_pending`,
`finish_egress_poll`, empty UDP tables). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section TcpCacheWrites

variable {TM TE B G C O : Type}

private theorem u64_le_far (x : U64) : x ≤ fictionet_layer_tcp.seq.FAR := by
  have := fictionet_layer_tcp.seq.FAR_val
  scalar_tac

end TcpCacheWrites

section ClosingWakeInvariants

variable {TM UM TE UE B G C O U P Rows Addr : Type}

private theorem earliest_near_max_loop_closed
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rows : C) (count : Usize)
    (closed : ∀ (i : Usize) row, i < count →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row) →
      row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen) :
    ∀ (fuel : Nat) (atIdx : Usize),
      count.val - atIdx.val = fuel →
      fictionet_layer_tcp.Tcp.earliest_near_max_loop mem rows count atIdx =
        ok fictionet_layer_tcp.seq.FAR := by
  intro fuel
  induction fuel with
  | zero =>
    intro atIdx hfuel
    have hGe : ¬ (atIdx < count) := by scalar_tac
    rw [TcpEffect.Tcp.earliest_near_max_loop_eq, ite_eq_right hGe]
  | succ fuel ih =>
    intro atIdx hfuel
    have hLt : atIdx < count := by scalar_tac
    obtain ⟨o, _, hRead, _⟩ := rowsLaw.1 rows atIdx
    obtain ⟨at1, hAdd, hAt1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    have hRest := ih at1 (by omega)
    rw [TcpEffect.Tcp.earliest_near_max_loop_eq, ite_eq_left hLt, hRead, Std.bind_ok]
    cases o with
    | none =>
      simp only [hAdd, Std.bind_ok, hRest]
    | some row =>
      rcases closed atIdx row hLt hRead with hSt | hSt <;>
        cases hF : row.incarnation.send.fin <;>
        cases hI : row.incarnation.idle <;>
        simp [hSt, hF, hI, fictionet_layer_tcp.alive.Conn.idle_on, hAdd, hRest]

private theorem earliest_loop_closed
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (host : fictionet_layer_tcp.Tcp TM B G C O) (count : Usize)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count)
    (closed : ∀ (i : Usize) row, i < count →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
      row.owes = false ∧ row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR ∧
        (row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen)) :
    ∀ (fuel : Nat) (atIdx : Usize),
      count.val - atIdx.val = fuel →
      fictionet_layer_tcp.Tcp.earliest_loop mem host.rows host.owed host.owed_start
        host.owed_len host.owed_behind host.key host.cookies host.cookie_sent_at host.cookie_ack_mtu
        host.generation host.turn host.prepared host.built host.reports_owed
        host.advice_owed host.too_big host.device_mtu host.micros host.deferred_mask
        host.deferred_at host.text_untimed host.clock host.flows count fictionet_layer_tcp.seq.FAR atIdx =
      ok fictionet_layer_tcp.seq.FAR := by
  intro fuel
  induction fuel with
  | zero =>
    intro atIdx hfuel
    have hGe : ¬ (atIdx < count) := by scalar_tac
    rw [TcpEffect.Tcp.earliest_loop_eq, ite_eq_right hGe]
    obtain ⟨half, hDiv, _⟩ := Library.ok_of_spec
      (U64.div_spec (x := fictionet_layer_tcp.seq.FAR) (y := 2#u64) (by decide))
    simp only [hDiv, Std.bind_ok]
    by_cases hNear : host.clock ≥ half
    · simp only [hNear, decide_true, Bool.and_self, ↓reduceIte]
      rw [TcpEffect.Tcp.earliest_near_max_eq, countRead, Std.bind_ok]
      exact earliest_near_max_loop_closed mem rowsLaw host.rows count
        (fun i row hi hRead => (closed i row hi hRead).2.2) count.val 0#usize (by simp)
    · simp only [hNear, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | succ fuel ih =>
    intro atIdx hfuel
    have hLt : atIdx < count := by scalar_tac
    obtain ⟨o, _, hRead, _⟩ := rowsLaw.1 host.rows atIdx
    obtain ⟨at1, hAdd, hAt1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    have hRest := ih at1 (by omega)
    rw [TcpEffect.Tcp.earliest_loop_eq, ite_eq_left hLt, hRead, Std.bind_ok]
    cases o with
    | none =>
      simp only [hAdd, Std.bind_ok, hRest]
    | some row =>
      obtain ⟨hNotOwes, hFar, _⟩ := closed atIdx row hLt hRead
      have hNotLt : ¬ (fictionet_layer_tcp.seq.FAR < fictionet_layer_tcp.seq.FAR) := lt_irrefl _
      simp only [hNotOwes, Bool.false_eq_true, ↓reduceIte, hFar, hNotLt, Std.bind_ok, hAdd, hRest]

/-- An undeferred TCP host with no owed resets whose rows are all closed or
listening with `owes = false` and `wake = FAR` has wake `U64.MAX`. -/
theorem tcp_wake_max_of_all_closed
    (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (rowsLaw : RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {host : fictionet_layer_tcp.Tcp TM B G C O} {count : Usize}
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (closed : ∀ (i : Usize) row, i < count →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
      row.owes = false ∧ row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR ∧
        (row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen)) :
    (tcpLayer mem).wake host = ok core.num.U64.MAX := by
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
    mem host = _
  rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
  simp only [TcpEffect.no_chosen_of_empty owed, deferred, Std.bind_ok, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, countRead]
  have hLoop := earliest_loop_closed mem rowsLaw host count countRead closed count.val 0#usize (by simp)
  simpa only [deferred, fictionet_layer_tcp.seq.FAR_eq] using hLoop

/-- `TcpSockets.settle_pending` unconditionally establishes the `PollWake`
`tcpIdle` invariant: if the post-settle table has `count = 0` and
`pending = false`, then `Tcp.wake` is `U64.MAX`. -/
theorem tcp_settle_pending_idle_wake
    (tcp : sockets.TcpMemory TM TE B G C O)
    {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {told : Bool}
    (settled : sockets.tcp.TcpSockets.settle_pending tcp ts = ok (told, ts')) :
    ts'.count = 0#usize → ts'.pending = false →
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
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
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok core.num.U64.MAX) :
    ss'.tcp.count = 0#usize → ss'.tcp.pending = false →
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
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
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      udp.fictionet_layer_udpmemoryMemoryInst us.udp = ok core.num.U64.MAX :=
  fun hZero => UdpLayerTop.wake_idle _ rowsLaw countRead (noNamedEmpty count countRead hZero)

end ClosingWakeInvariants

#print axioms tcp_wake_max_of_all_closed
#print axioms tcp_settle_pending_idle_wake
#print axioms tcp_finish_egress_poll_idle_wake
#print axioms udp_idle_wake_of_no_named_empty

end StackGlue.Poll

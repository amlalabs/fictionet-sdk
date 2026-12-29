import TcpLayer.Lemmas.ReceiveGives.Row
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Calls.Relation

/-! # A half-open connection whose SYN,ACK waits has a timer

The SYN,ACK waits for its acknowledgment, or for the layer below to take it for the first time.

A retransmission stops only when its deadline passes the clock's range, in the clock's upper half. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

theorem half_open_armed (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {count at_ : Usize}
    {row : conn.Conn Bf Rn}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) (inside : at_ < count)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (halfOpen : row.incarnation.state = .SynReceived)
    (waits : TcpEffect.undelivered row = true)
    (stopped : row.incarnation.timers.wake = seq.FAR) : seq.FAR.val / 2 ≤ s.clock.val := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, reads, rows, notBefore, due⟩ := base.witness
  have slot : SlotSome mem s at_ row := ⟨count, counted, inside, read⟩
  have open_ : row.state ≠ .Closed := by rw [show row.state = .SynReceived from halfOpen]; nofun
  obtain ⟨inc, active, -⟩ := TcpLayerTopInv.active_of_open rows.rows slot open_
  have wake := notBefore.timers_wake_eq at_ row slot
  rw [show row.timers.wake = seq.FAR from stopped] at wake
  have far := seq.FAR_val
  have unarmed : row.timers.retransmit = seq.FAR := UScalar.eq_of_val_eq (by
    have := row.timers.retransmit.hBounds
    scalar_tac)
  have four : HasFourTuple row.state := by rw [show row.state = .SynReceived from halfOpen]; trivial
  have short := ((rows.rows.slot_wf at_ row slot).connected four).rto_max
  rcases TcpEffect.undelivered_iff.mp waits with outstanding | put_off | probed
  · rcases due.unacked_retransmit_armed at_ row inc active outstanding with armed | (late | ⟨-, high⟩) | listens
    · exact absurd unarmed armed
    · omega
    · exact high
    · exact nomatch (show row.state = .SynReceived from halfOpen).symm.trans listens
  · obtain ⟨-, -, last, matched⟩ := active
    have free := ((rows.reads slot last).iss_guard (.inr (.inl halfOpen))
      ((rows.rows.syn_una_iss_sync at_ row slot four).1 (.inr halfOpen))).1
    obtain ⟨e, logged, soon⟩ := (rows.recovery slot last).hold_start.soon
      ⟨four, by rw [show row.state = .SynReceived from halfOpen]; nofun⟩ free
      ((rows.rows.slot_wf at_ row slot).deferred_first put_off) put_off
    have time := TcpLayerTopRecoverable.entries_time_le_of_hostReads reads base.clock_inv.host_time_le matched.in_names
      inc (List.mem_of_getLast? last) e logged
    rw [unarmed] at soon
    omega
  · have asks := active.matched.window_probe_sync.asks four (by rw [show row.state = .SynReceived from halfOpen]; nofun)
    exact absurd ((rows.rows.syn_una_iss_sync at_ row slot four).1 (.inr halfOpen))
      (TcpEffect.acked_of_zeroWindow (TcpEffect.zeroWindow_of_probing (asks.probing (.inl probed))))

end TcpTop

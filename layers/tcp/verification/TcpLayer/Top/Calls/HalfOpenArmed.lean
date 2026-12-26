import TcpLayer.Lemmas.ReceiveGives.Row
import TcpLayer.Top.Calls.Relation

/-! # A half-open connection with an unacknowledged SYN,ACK has a timer

A retransmission stops only when its deadline passes the clock's range, in the clock's upper half. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

theorem half_open_armed (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {count at_ : Usize}
    {row : conn.Conn Bf Rn}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) (inside : at_ < count)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (halfOpen : row.incarnation.state = .SynReceived)
    (outstanding : row.incarnation.send.una < row.incarnation.send.max)
    (stopped : row.incarnation.timers.wake = seq.FAR) : seq.FAR.val / 2 ≤ s.clock.val := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, -, rows, notBefore, due⟩ := base.witness
  have slot : SlotSome mem s at_ row := ⟨count, counted, inside, read⟩
  have open_ : row.state ≠ .Closed := by rw [show row.state = .SynReceived from halfOpen]; nofun
  obtain ⟨inc, active, -⟩ := TcpLayerAcceptance.active_of_open rows.rows slot open_
  have wake := notBefore.timers_wake_eq at_ row slot
  rw [show row.timers.wake = seq.FAR from stopped] at wake
  have far := seq.FAR_val
  rcases due.unacked_retransmit_armed at_ row inc active outstanding with armed | (late | ⟨-, high⟩) | listens
  · refine absurd (UScalar.eq_of_val_eq ?_) armed
    have := row.timers.retransmit.hBounds
    scalar_tac
  · have := ((rows.rows.slot_wf at_ row slot).connected (by rw [show row.state = .SynReceived from halfOpen]; trivial)).rto_max
    omega
  · exact high
  · exact nomatch (show row.state = .SynReceived from halfOpen).symm.trans listens

end TcpTop

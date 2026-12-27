import TcpLayer.Lemmas.Calls.HeardInRecord
import TcpLayer.Top.Calls.Relation

/-! # An ECN-Echo holds a row only after a second segment of the peer

RFC 3168 section 6.1.1: the peer's SYN agrees on ECN first, and the SYN,ACK that agrees carries ECE as an answer, not
as an echo. So the one segment that answers this host's SYN starts no hold of new data (section 6.1.2). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowRecovery

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A row that is neither CLOSED, nor in LISTEN, nor in TIME-WAIT is held after an ECN-Echo: its record received two
segments. -/
theorem held_after_two (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize}
    {row : conn.Conn Bf Rn} (named : slotRecordId i row ∈ names (toHostLog (project l)))
    (at_ : SlotSome mem s i row) (timed : Timed row) (held : row.ecn.timer_hold = true) :
    2 ≤ (TcpLayerCalls.heard (subLog (slotRecordId i row) (toHostLog (project l)))).length := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, reads, inv, -⟩ := base.witness
  obtain ⟨inc, last, -⟩ := ((inv.rows.slot_wf i row at_).connected timed.1).matched
  have echo := ((inv.2.last at_).last inc last).1.hold_start.held timed held
  exact echo.heard_twice.trans
    (TcpLayerCalls.heard_in_record (reads.1 _ named) (inv.rows.listen_start_clean _ named) (List.mem_of_getLast? last))

end TcpTop

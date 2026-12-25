import TcpLayer.Lemmas.Late.RowWake
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin

/-! # A row with text or a FIN to send, and nothing in flight, plans something -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerLetGo TcpLayerTopTimersTickSlot

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {own : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {clock : U64} {reports advice : Bool}
  {i : Usize} {row : conn.Conn Bf Rn}

theorem plans_text (slot : SlotInv laws config key cookieKey deviceMtu own l clock reports advice i row)
    (four : HasFourTuple row.state) (timed : row.state ≠ .TimeWait) (all : row.send.una = row.send.max)
    (some_ : 0 < row.send_buffer.len.val) : Plans mem row := by
  rintro p plan rfl
  have wf := slot.slot_wf.connected four
  have := wf.una_le_next; have := wf.next_le_max
  exact TcpLayerTopTimersProgress.plan_nothing_no_buffered mem slot four timed plan
    (UScalar.eq_of_val_eq (by rw [← all] at this; omega)) some_

theorem plans_fin (slot : SlotInv laws config key cookieKey deviceMtu own l clock reports advice i row)
    {inc : Inc Msg} (active : ActiveAt deviceMtu laws own l i row inc) (fin : row.send.fin = .Queued)
    (all : row.send.una = row.send.max) : Plans mem row := by
  rintro p plan rfl
  exact TcpLayerTopTimersProgress.plan_nothing_excludes_queued_fin mem slot active fin all plan

end TcpLayerNothingLeft

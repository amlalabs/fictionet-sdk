import TcpLayer.Inv.TopInv.RowsInv

/-! # The log of an open row -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn}

/-- An open row matches the last log of its name. -/
theorem active_of_open (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s i row) (open_ : row.state ≠ .Closed) :
    ∃ inc, ActiveRowInc deviceMtu mem laws s cs l i row inc ∧ 0 < row.generation.val := by
  have wf := rows.slot_wf i row present
  by_cases listens : row.state = .Listen
  · obtain ⟨-, inc, last, matched, positive⟩ := wf.listener listens
    exact ⟨inc, ⟨present, open_, last, matched⟩, positive⟩
  · obtain ⟨inc, last, matched, positive⟩ :=
      (wf.connected (by cases state : row.state <;> trivial)).matched
    exact ⟨inc, ⟨present, open_, last, matched⟩, positive⟩

end TcpLayerTopInv

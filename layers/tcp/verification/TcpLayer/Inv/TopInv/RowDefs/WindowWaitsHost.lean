import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Inv.TopInv.RowsInv

/-! # A slot keeps the wait for the window over a call of its host

A status, a setting, a report or an ICMP message adds entries that leave what waits as it was, dated no
earlier than the clock of the layer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem WindowWaits.host (kept : WindowWaits row inc.agreed (entries inc.log))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (now : row.now.val ≤ s.clock.val) (active : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    {es : List (Entry Msg)} (quiet : ∀ e ∈ es, WaitQuiet e) (dated : ∀ e ∈ es, s.clock.val ≤ e.time) :
    WindowWaits row inc.agreed (entries inc.log ++ es) := by
  by_cases four : HasFourTuple row.state
  · exact kept.quiet quiet fun e added =>
      (((rows.slot_wf i row active.1).connected four).una_since.trans now).trans (dated e added)
  · have listening : row.state = .Listen := by
      have open_ := active.2.1
      cases state : row.state <;> simp_all [HasFourTuple]
    exact .of_idle fun idle => not_established_of_opening active.2.2.2 (.inl listening)
      ((SameWait.of_quiet inc.agreed (entries inc.log) quiet).stands.symm.trans idle.1)

end TcpLayerTopInv

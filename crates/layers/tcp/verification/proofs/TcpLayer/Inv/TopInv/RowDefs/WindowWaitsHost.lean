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
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A slot whose clock is `clock`. -/
theorem WindowWaits.at_slot {config : RowPlaces} {matched : Prop} {nm clock : Nat} (kept : WindowWaits row inc.agreed (entries inc.log))
    (wf : RowSlotWfWith laws config matched row) (now : row.now.val ≤ clock) (live : row.state ≠ .Closed)
    (logged : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    {es : List (Entry Msg)} (quiet : ∀ e ∈ es, WaitQuiet e) (dated : ∀ e ∈ es, clock ≤ e.time) :
    WindowWaits row inc.agreed (entries inc.log ++ es) := by
  by_cases four : HasFourTuple row.state
  · exact kept.quiet quiet fun e added => ((wf.connected four).una_since.trans now).trans (dated e added)
  · have listening : row.state = .Listen := by
      cases state : row.state <;> simp_all [HasFourTuple]
    exact .of_idle (fun idle => not_established_of_opening logged (.inl listening)
      ((SameWait.of_quiet inc.agreed (entries inc.log) quiet).stands.symm.trans idle.1)) fun opens => nomatch listening.symm.trans opens

theorem WindowWaits.host (kept : WindowWaits row inc.agreed (entries inc.log))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (now : row.now.val ≤ s.clock.val) (active : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    {es : List (Entry Msg)} (quiet : ∀ e ∈ es, WaitQuiet e) (dated : ∀ e ∈ es, s.clock.val ≤ e.time) :
    WindowWaits row inc.agreed (entries inc.log ++ es) :=
  kept.at_slot (rows.slot_wf i row active.1) now active.2.1 active.2.2.2 quiet dated

end TcpLayerTopInv

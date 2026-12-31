import TcpLayer.Lemmas.Timers.Tick.Calm.Idle

/-! # The row a tick starts from

`Tcp::tick_row` moves the row's clock up to the host's before it runs `Conn::tick`.
`slotInv_bumped`: the slot invariant holds of that row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot TcpLayerTopTimersTickNow

set_option autoImplicit false

namespace TcpLayerTopTimersTickRelOut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem slotInv_bumped {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row) :
    SlotInv laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_
      { row with now := if now > row.now then now else row.now } := by
  have before : row.now.val ≤ now.val := clock ▸ rel.clock_inv.row_now_le at_ row slot
  refine slotInv_now_bump
    (slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot) ?_ ?_
  · split
    · exact before
    · exact le_refl _
  · rw [clock]
    split
    · exact le_refl _
    · exact before

end TcpLayerTopTimersTickRelOut

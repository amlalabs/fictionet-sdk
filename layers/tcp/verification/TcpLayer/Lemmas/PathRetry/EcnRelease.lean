import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Cookie.Tag

/-! # The path retry across an ECN timer-hold release

The legacy ECN timer-hold release (`TickEcnRelease` with no retained
handoff) runs the idle bookkeeping, disarms the retransmission timer,
releases the hold and refreshes the cold mask; it writes none of the flight
table, the send sequence, the sent FIN, the MSS and the state. The record
logs `.timerExpired now`, which is outside the protocol log. So the retry is
kept by the silent frame (`RowRetry.of_silent_one`):
`retry_ecn_release_of_rows` from the shape of the release,
`retry_ecn_release` from the native run (`tick_ecn_shape`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot (SlotInv)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease tick_ecn_shape)
open TcpLayerTopTimersTickCalmIdle (IdleKept)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerPathRetry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The retry across the release, from its row shape. -/
theorem retry_ecn_release_of_rows
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI r2 row1 : conn.Conn Bf Rn} {pre : List (Inc Msg)} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64} {mask : U8}
    (old : RowRetry lwE row (pre ++ [inc]))
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn) rowI now)
    (hr2 : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI })
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } }) :
    RowRetry lwE row1
      (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired now.val))]) := by
  obtain ⟨_, _, _, _, _, _, idle⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
  exact old.of_silent_one (by rw [hrow1, hr2, idle]) (by rw [hrow1, hr2, idle])
    (by rw [hrow1, hr2, idle]) (by rw [hrow1, hr2, idle]) (by rw [hrow1, hr2, idle])
    (fun four => by rwa [hrow1, hr2, idle] at four) rfl
    (TcpLayerTopTimersTickEcnRfc.entries_extendLast inc (.timerExpired now.val)) rfl

end TcpLayerPathRetry

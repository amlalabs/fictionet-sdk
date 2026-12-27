import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickCalmRel`): a tick that logs nothing keeps `TcpTopRel`

`tick_row_calm_rel`: the arrival tick moves the row clock to `now` (the host clock) and
`Conn::tick` runs in one of the branches that log nothing (`TickCalm`: the delayed ACK,
the persist stop, the idle timers re-armed, no expiry); the row is written back and the
flags raised (`tick_row_for_take_spec`'s non-LISTEN result).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalm

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCalmRel

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem tick_row_calm_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state)
    (hcalm : TickCalm { row with now := if now > row.now then now else row.now } now)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1) :
    let after := raiseFlags row1 { s with rows := back (some row1) }
    TcpTopRel mem laws config key cookieKey deviceMtu after l h ∧ RowsInv mem laws config key cookieKey deviceMtu after cs l ∧
      NotBeforeInv deviceMtu mem laws after cs l ∧ DueInv deviceMtu mem laws after cs l := by
  set row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
    with hrow0
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hle : row.now.val ≤ row0.now.val := by
    change row.now.val ≤ (if now > row.now then now else row.now).val
    split
    · rename_i hg; have : row.now.val < now.val := hg; omega
    · exact le_refl _
  have hclk : row0.now.val ≤ s.clock.val := by
    change (if now > row.now then now else row.now).val ≤ s.clock.val
    have := hRel.clock_inv.row_now_le at_ row hslot
    split
    · rw [hnow]
    · exact this
  have oldSlot := slotInv_of_invs hRel.clock_inv hRel.host_queue rows notBefore due hslot
  obtain ⟨newSlot, hst, hgen, hends, hbound, hreset, hrep, _, hdef, hrmi⟩ :=
    slotInv_tick_calm _ _ _ _ (slotInv_now_bump oldSlot hle hclk) hft hnow.symm hcalm hrun
  have timing := TcpLayerTopTimersTickCalm.tick_calm_timers_keep _ _ _ _
    (slotInv_now_bump oldSlot hle hclk) hft hnow.symm hcalm hrun
  exact rel_of_slot_update_with_records (hreopen := timing.reopen) hRel reads rows notBefore due hslot hup
    raiseFlags_ro raiseFlags_ao hgen hends hbound hst hreset
    (by rw [hrep]) (by unfold rowPendingReports; rw [hrep]) hdef
    (fun inc hm => hrmi inc (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
    (fun _ => slotInv_host newSlot hup.clock raiseFlags_ro raiseFlags_ao)
    (fun _ hd _ _ _ => TcpLayerTopInv.TimersPast.frame hd hst timing.deadline timing.atFar
      timing.retransmit (by rw [timing.send, timing.retrans]; exact id))

end

end TcpLayerTopTimersTickCalmRel

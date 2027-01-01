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

/-! # Phase 4 (`TcpLayerTopTimersTickCalmRel`): a plain tick's main step keeps `TcpTopRel`

`plain_main_rel`: the main step logs nothing (`PlainMain`: the delayed ACK, the persist stop,
the idle timers re-armed, no expiry), so the host with that row written and its flags raised
is related to the same log.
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
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem plain_main_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row main : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state)
    (plain : PlainMain row main now) :
    let after := raiseFlags main { s with rows := back (some main) }
    TcpTopRel mem laws config key cookieKey deviceMtu after l h ∧ RowsInv mem laws config key cookieKey deviceMtu after cs l ∧
      NotBeforeInv deviceMtu mem laws after cs l ∧ DueInv deviceMtu mem laws after cs l := by
  have hup := slotUpdate_raise (laws := laws) (row1 := main) hmut
  obtain ⟨newSlot, hst, hgen, hends, hbound, hreset, hrep, _, hdef, hrmi⟩ :=
    slotInv_plain_main (slotInv_of_invs hRel.clock_inv hRel.host_queue rows notBefore due hslot) hft hnow.symm plain
  have timing := plain.frame
  exact rel_of_slot_update_with_records (hreopen := timing.reopen) (hplaces := plain.places) hRel reads rows notBefore due hslot hup
    raiseFlags_ro raiseFlags_ao hgen hends hbound hst hreset
    (by rw [hrep]) (by unfold rowPendingReports; rw [hrep]) hdef hrmi
    (fun _ => slotInv_host newSlot hup.clock raiseFlags_ro raiseFlags_ao)
    (fun _ hd _ _ _ => TcpLayerTopInv.TimersPast.frame hd hst timing.deadline timing.atFar
      timing.retransmit (by rw [timing.send, timing.retrans]; exact id) (timing.probe _))

end

end TcpLayerTopTimersTickCalmRel

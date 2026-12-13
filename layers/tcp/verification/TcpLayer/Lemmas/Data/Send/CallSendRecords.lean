import FictionetLayerTcp
import RfcFormTcpInPlace
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Data.Send.HostSendRecords
import TcpLayer.Lemmas.Data.Send.SendRoomWrite
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.SendHeldHost
import TcpLayer.Lemmas.Frame.SendHeldRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Cookie.Tag

/-! # SEND in place, as the user API calls it

`call_send_records`: the user API's SEND (`HostCalls.inPlaceCall`) writes the
octets in the send room of the named connection (`send_room_write_spec`), which
keeps every invariant (`tcpTopRel_of_rowsHeld`, `recordsInv_of_rowsHeld`), and
then makes the `SendWritten` host call for all of them (`host_send_records`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataUserHelpers

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataSend

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Phase 2 `call_send`: the in-place SEND of `data` on the name `nm`. -/
theorem call_send_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (urgent : Bool) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now
      (.SendWritten nm count urgent, data) := by
  have hcnt_ex : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n :=
    let ⟨n, hc, _⟩ := hrows.count_ok; ⟨n, hc⟩
  have hwf_room : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row =
      ok (some row) → RingWf (bufLaw laws) row.send_buffer :=
    fun row hr => (hrows.slot_wf nm.row row (slotSome_of_row_some laws hcnt_ex hr)).send_ring
  obtain ⟨room, back, hroom, rows₁, hs₁, hheld, hwrit⟩ :=
    TcpLayerTopDataSendRoom.send_room_write_spec mem laws s nm data hwf_room
  obtain ⟨hrel₁, hrows₁, hnb₁, hdue₁⟩ :=
    TcpLayerTopFrameSendHeld.tcpTopRel_of_rowsHeld hheld hrel hreads hrows hnb hdue
  obtain ⟨ans, s', es, hhost, hrel', hat, hot, cs', hreads', hrows', hnb', hdue', hrec'⟩ :=
    host_send_records now nm count urgent data hrel₁ hreads hrows₁ hnb₁ hdue₁ hwrit
  refine ⟨(ans, []), s', es, ?_, hrel', hat, hot, cs', hreads', hrows', hnb', hdue',
    fun hrec => hrec' (TcpLayerTopFrameSendHeld.recordsInv_of_rowsHeld hheld hrec)⟩
  rcases room with _ | ⟨a, b⟩ <;>
  · simp only [TcpLayerTopDataSendRoom.roomWritten] at hs₁
    simp only [tcpHostApi, inPlaceCall, hroom, bind_ok, uncurry_apply_pair, hs₁, hhost]

#print axioms call_send_records
end TcpLayerTopDataSend

import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: the endpoint trace of the row's incarnation

`inc_trace`: the incarnation the row matches reads, under `HostReads`, as an endpoint trace of the
row's network, so every event of its log so far meets `EventOk`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendIncTrace

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- The endpoint trace of the row's incarnation, as `HostReads` records it. -/
theorem inc_trace (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
      (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) (inc.own.any Ev.isRebuilt) := by
  have hnet_eq : network inc.pair = some (rowNet row.ends.network) := by
    rw [← C.hrm0.pair_eq C.hft]
    unfold endsToPair rowNet network
    cases row.incarnation.ends.network <;> rfl
  have hrec0 := C.hR.1 _ C.hrm0.in_names
  rw [C.hcs_nm] at hrec0
  obtain ⟨net0, hnet0, _, htr⟩ := hrec0.2.2.2.2.2.2.2.2 inc (by simp)
  obtain rfl : net0 = rowNet row.ends.network := Option.some.inj (hnet0.symm.trans hnet_eq)
  exact htr

end TcpLayerTopEmitSendIncTrace

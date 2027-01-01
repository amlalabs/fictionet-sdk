import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Waits
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep)
open TcpLayerTopFrameHostRows (ChangedRows)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue)
open TcpLayerTopRowsInvPlus (RecordsInv recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section ResidualAndAssembly

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 4: Minimal `RowEmitResidual` & End-to-End `RowEmitInputs` / `TcpTopInvPlus` Producers -/

variable {M Bf Rn Rw Ow : Type}

/-- Crisp per-step residual for `RowEmitInputs`, after discharging:
* `aux = []` (`emitAuxNil`), `AuxTraceChainOk = True`, and `haux_kinds`;
* canonical `loc = emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg`
  (`emitSendLocal_held_ok`, `emitSendLocal_receiveState_snoc`,
  `emitSendLocal_window_syn`, `emitSendLocal_window_nonSyn`);
* `tx.seg.header.srcPort = inc.pair.localSocket.port`,
  `tx.seg.header.dstPort = inc.pair.remoteSocket.port`, and
  `tx.seg.header.flags.rst = false` (from `no_rst_bit` + `emit_ports_from_pair`);
* `keptObs = emitBaseKeptObs` (`[.names, .awaits, .rxProc, .pfx, .pathRoom]`,
  proved unconditionally by `emit_obs_kept_base`). -/
structure RowEmitStepResidual
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) : Prop where
  no_rst_bit : s'.built.plan.flags.val.testBit 2 = false
  valid_sent :
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := rowSendMore row inc.pair
    ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key (rowNet row.ends.network) 0
      inc.agreed (proj (entries inc.log ++ [Entry.sent tx more]))
  sent_obl :
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := rowSendMore row inc.pair
    SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more
      (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc || inc.start.isReopened)
  syn_ack_ts :
    seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty)
  reopens_ok :
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := rowSendMore row inc.pair
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 (init ++ [inc2])
  touched_holds :
    let nm := slotRecordId at_ row
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := rowSendMore row inc.pair
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    ∀ f : Fld, f.Touched emitChangedParts emitBaseKeptObs = true →
      f.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2
  /-- A segment before SND.UNA goes only after our SYN was acknowledged. -/
  below_past : s'.built.plan.seq.val < row.send.una.val → row.send.iss.val < row.send.una.val
  /-- The segment is a probe of a closed window in the log exactly when it goes before SND.UNA with nothing in it,
  while something waits behind the closed window. -/
  window_probe : isWindowProbe inc.agreed (entries inc.log) seg = true ↔
    (s'.built.plan.seq.val < row.send.una.val ∧ s'.built.plan.text = 0#u64 ∧ (s'.built.plan.flags &&& arrive.FIN) = 0#u8) ∧
      row.send.window = 0#u64 ∧ TcpLayerTopTimersWaits.Waits row
  post_slot :
    let nm := slotRecordId at_ row
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := rowSendMore row inc.pair
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 →
      ChangedRows mem laws config key cookieKey deviceMtu s'' cs' (l ++ evs) at_ row' inc2 ∧
      ChangedNotBefore deviceMtu mem laws s'' cs' (l ++ evs) at_ row' inc2 ∧
      ChangedDue deviceMtu mem laws s'' cs' (l ++ evs) at_ row' inc2

end ResidualAndAssembly
end TcpLayerTopTimersRowEmitInputs

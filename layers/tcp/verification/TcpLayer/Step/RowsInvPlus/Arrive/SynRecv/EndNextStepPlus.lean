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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Rows
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Step
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Host
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Rel
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Rows
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecv

open TcpLayerArrive (ok_inj bind_ok_inv)

section HostStepPlusHelpers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Carried `CloseStep`: combines `close_step_rel` with `close_rowsInvPlus`. -/
theorem close_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (H : TcpLayerTopHandshakeSynRecvCloseDefs.CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m))) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x m
    TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t ev
  obtain ⟨hRel', hAt, hOT⟩ :=
    TcpLayerTopHandshakeSynRecvCloseStep.close_step_rel H hrel hR hRowsPlus.1 hNB hDue hb
  have hR' := TcpLayerTopHandshakeSynRecvCloseStep.close_hostReads H hR hrel.clock_inv
  have hclk' := TcpLayerTopHandshakeSynRecvCloseDefs.close_clock H hrel.clock_inv
  have hRowsPlus' := close_rowsInvPlus H hR hRowsPlus hclk' hR'
  have hNB' := TcpLayerTopHandshakeSynRecvCloseRows.close_notBefore H hRowsPlus.1 hNB
  have hDue' := TcpLayerTopHandshakeSynRecvCloseRows.close_due H hRowsPlus.1 hDue
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨_, hR', hRowsPlus', hNB', hDue'⟩, hRel'.no_wire_close, hRel'.no_rtt_cleared, hRel'.open_first⟩, hAt, hOT⟩

/-- Carried `EndNextStep`: combines `endNext_step_rel` with `endNext_rowsInvPlus`. -/
theorem endNext_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {d : Inc Msg}
    (H : TcpLayerTopHandshakeSynRecvEndNextDefs.EndNextStep mem laws config key s s' cs l now at_ row row' init inc x m d)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hd_ack : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      AckDeadlinesOkCalls (l ++ [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x m])
        (slotRecordId at_ row) d.agreed d.proto ∧
      ∀ idx r, d.proto[idx]? = some (.received r) →
        needsAck d.agreed (d.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < d.proto.length ∧ d.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx d.agreed (d.proto.take idx) r tx = true) ∨
        AckDeferredBelow
          (l ++ [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x m])
          (slotRecordId at_ row) r)
    (hnew : LastRecords (runsLaw laws) row (init ++ [inc]) → RowRecords (runsLaw laws) row' d)
    (saved : SavedEst row' (init ++ [TcpLayerTopHandshakeSynRecvEndNextDefs.endInc inc x m, d])) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x m
    TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t ev
  obtain ⟨hRel', hAt, hOT⟩ :=
    TcpLayerTopHandshakeSynRecvEndNextRel.endNext_step_rel H hrel hR hRowsPlus.1 hNB hDue hb hd_ack
  have hR' := TcpLayerTopHandshakeSynRecvEndNextHost.endNext_hostReads H hR hrel.clock_inv
  have hclk' := TcpLayerTopHandshakeSynRecvEndNextHost.endNext_clock H hrel.clock_inv
  have hreop' := TcpLayerTopHandshakeSynRecvEndNextRows.endNext_reopClean H hRowsPlus.1
  have hRowsPlus' := endNext_rowsInvPlus H hR hRowsPlus
    (fun _ hnm0 _ hinc0 hend =>
      TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv hclk' hR' hreop'
        (TcpLayerTopHandshakeSynRecvEndNextRows.endNext_listenClean H hRowsPlus.1) hnm0 hinc0 hend)
    hnew saved
  have hNB' := TcpLayerTopHandshakeSynRecvEndNextRows.endNext_notBefore H hRowsPlus.1 hNB
  have hDue' := TcpLayerTopHandshakeSynRecvEndNextRows.endNext_due H hRowsPlus.1 hDue
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨_, hR', hRowsPlus', hNB', hDue'⟩, hRel'.no_wire_close, hRel'.no_rtt_cleared, hRel'.open_first⟩, hAt, hOT⟩

end HostStepPlusHelpers

#print axioms close_step_plus
#print axioms endNext_step_plus
end TcpLayerTopRowsInvPlusArriveSynRecv

import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopRowSackNative

open TcpLayerTopRowSack

variable {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
  {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopRowSackMerge (seqOff seqOff_eq)
open TcpProtoSpec.SackRecovery (Apart)

variable {B : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))

/-- The SACK history clause across the ACK check's SACK step: the scoreboard
it leaves (`same_ack_congestion`: kept when no block is read, or the row of
`ingest_sack_blocks`) holds the clause against the history with `added`
appended, where `added` is the spec-valid blocks read when SACK is on, and
nothing when no block is read. -/
theorem sack_step_hist (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (r : assemble.Runs E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (mw : U64)
    (hr : ((¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) ∧ r = c.sacked) ∨
      (c.agreed.sack = conn.Sack.On ∧ ∃ (inspect learned : Bool) (newUna : U64) (c1 : conn.Conn B E),
        arrive.Conn.ingest_sack_blocks iR iM eR eM
          ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len inspect newUna = ok (learned, c1) ∧ r = c1.sacked))
    (hlen : sack_len.val ≤ 4)
    (hinv : RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hU : 4294967296 ≤ c.send.una.val) (hulim : c.send.una.val < seq.LIMIT.val)
    (hUM : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 2147483648) {H added : List SackBlock}
    (hok : HistOk c.send.una.val c.send.max.val c.sacked.dropped.val
      (boardOf (lwE.view c.sacked.rows) c.sacked.len) H)
    (hadd : c.agreed.sack = conn.Sack.On →
      ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
        (specValid c.send.una.val c.send.max.val) = added)
    (hnone : (¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) → added = []) :
    RunsInv lwE r (c.send.una.val + 1) c.send.max.val ∧
      HistOk c.send.una.val c.send.max.val r.dropped.val (boardOf (lwE.view r.rows) r.len)
        (H ++ added) := by
  rcases hr with ⟨why, rfl⟩ | ⟨on, inspect, learned, newUna, c1, hing, rfl⟩
  · rw [hnone why, List.append_nil]
    exact ⟨hinv, hok⟩
  · obtain ⟨-, hinv', hok', -⟩ :=
      ingest_sack_blocks_hist iR iM lwE _ c1 sack sack_len inspect newUna hing hlen hinv hU hulim hUM hspan hok
    rw [← hadd on]
    exact ⟨hinv', hok'⟩

end TcpLayerTopRowSackNative

#print axioms TcpLayerTopRowSackNative.sack_step_hist

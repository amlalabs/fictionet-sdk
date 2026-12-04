import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerTopDataRunsMem
open TcpLayerTopDataArriveRfcCore TcpLayerTopDataProcPos

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcRfc

open TcpLayerAcceptable (lifted ok_of_spec lift_seq_spec)
open TcpLayerArrive (ofNat32 le32_nat lt32_nat cast_usize_u64)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRfcRx (withPrefix_snoc)

private theorem lt32_ofNat_false_le {a b : Nat} (hab : b ≤ a) (hd : a - b < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = false := by
  rw [lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_false_iff_not, not_and, Nat.not_lt]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

private theorem lt32_ofNat_true_lt {a b : Nat} (hab : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- A retained run ending at the FIN and reached by contiguous new bytes
provides precisely the prefix needed to take that FIN in the receive log. -/
theorem receiveState_open_joins_backed_fin (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (board : Board) (nxt finish edge : Nat)
    (taken : r.taken = true) (noSyn : r.seg.header.flags.syn = false)
    (noFin : r.seg.header.flags.fin = false)
    (peer : (peerSyn p).isSome = true) (establishedAfter : (established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (before : receiveState a p = some rs) (next : rs.next = UInt32.ofNat nxt)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat finish))
    (nativeNext : r.d.rcvNxt = UInt32.ofNat nxt) (window : r.d.rcvWnd = edge - nxt)
    (liftBase : 4294967296 ≤ nxt) (ahead : nxt ≤ finish) (inside : finish < edge)
    (span : edge - nxt ≤ 1073741824) (length : r.seg.data.length ≤ 1073741824)
    (inOrder : lifted nxt r.seg.header.seq.toNat ≤ nxt)
    (valid : ∀ w ∈ sentAcks a p, ∀ y, le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true → inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (bounds : ∀ run ∈ board, nxt ≤ run.1 ∧ run.2 ≤ edge)
    (held : ∀ y ∈ boardSeqs board, y ∈ rs.queued)
    (backed : ∃ run ∈ board, run.2 = finish ∧
      run.1 ≤ min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge)
    (empty : r.d.queued = []) :
    ReceiveQueueOk a p r ∧
    receiveState a (p ++ [.received r]) =
      some {
        next := UInt32.ofNat (finish + 1), queued := [],
        fin := some (UInt32.ofNat finish), finDone := true } ∧
    peerFinSeq a (p ++ [.received r]) = some (UInt32.ofNat finish) ∧
    rcvdData a (p ++ [.received r]) = rcvdData a p + (finish - nxt) := by
  apply receiveState_open_joins_kept_fin a p r rs nxt finish taken
    (fun h => by rw [noFin] at h; cases h) establishedAfter
    before next pending marker ahead (by omega) _ empty
  obtain ⟨run, member, runEnd, reached⟩ := backed
  have positions := (receivePositions_open_nofin a p r nxt edge peer noSyn (Or.inl noFin) nativeNext window
    liftBase (by omega) span length valid).2
  intro q lower upper
  by_cases contains : run.1 ≤ q
  · exact Or.inl (held _ ((mem_boardSeqs_iff bounds (by omega) lower (by omega)).mpr
      ⟨run, member, contains, by omega⟩))
  · refine Or.inr ((positions _).mpr ⟨q, ?_,
      Nat.lt_of_lt_of_le (Nat.lt_of_not_ge contains) reached, rfl⟩)
    rwa [Nat.max_eq_right inOrder]

#print axioms receiveState_open_joins_backed_fin

end TcpLayerTopDataProcRfc

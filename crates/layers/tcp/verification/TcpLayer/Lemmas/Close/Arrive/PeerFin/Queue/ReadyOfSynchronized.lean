import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvEarlyAt)

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinQueue

/-! # The receive queue of a peer FIN segment on an open row (`TcpLayerTopCloseArrivePeerFinQueue`)

`peerFin_other_queue`: on a row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 that
has not taken the peer's FIN, a segment with <FIN> past the ACK check
(`GoVerdict`) runs the receive tail; the decision queuing the positions the
processed row holds and the FIN it keeps meets `ReceiveQueueOk` (RFC 9293
section 3.10.7.4), by the row's kept FIN and the verdict:

* no FIN kept, accepted: `text_fin_queue`; the arrival finds the connection
  ready to move RCV.NXT, as the synchronized phase gives it
  (`ready_of_synchronized`: established after the arrival, or the peer's SYN
  and our FIN in the log);
* let through by the zero-window allowance: `text_fin_zero_queue` (no FIN is
  kept below an empty window);
* a FIN kept beyond RCV.NXT: `text_kept_fin_queue`, with the queue history of
  the connection log (`queue_history_of_reads`: every earlier received
  decision met `ReceiveQueueOk`, as the host log's reads require).
-/

/-- A synchronized log is ready to move RCV.NXT on a received segment without
SYN: established after it, or the peer's SYN and our FIN in the log
(`receiveArrival`'s `ready`). -/
theorem ready_of_synchronized (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false) (hph : phase a p = .synchronized) :
    (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true := by
  obtain ⟨hps, -, -, -, -, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx a p x hno_syn
  have hcase : established a p = true ∨ ((peerSyn p).isSome && (ourFinSeq p).isSome) = true := by
    unfold phase at hph
    by_cases h : (established a p || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true
    · exact Bool.or_eq_true_iff.mp h
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hph
      split at hph
      · cases hph
      · split at hph <;> cases hph
  rcases hcase with h | h
  · have hest : established a (p ++ [.received x]) = true := by
      unfold established at h ⊢
      rw [hps]
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr
        ⟨h1, TcpLayerTopCloseArriveClosingGoMatch.synAcked_snoc_rx a p x h2⟩
    rw [hest, Bool.true_or]
  · rw [h, Bool.or_true]

#print axioms ready_of_synchronized

end TcpLayerTopCloseArrivePeerFinQueue

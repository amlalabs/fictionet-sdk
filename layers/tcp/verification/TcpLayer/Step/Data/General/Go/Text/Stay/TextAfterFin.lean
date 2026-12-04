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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerTopDataRfcRx (withPrefix_snoc)
open TcpLayerAcceptable (lifted)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextStay

/-- The receive-side clauses carry over to the same row when the log's receive state, octets and windows are kept. -/
private theorem stay_clauses {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p p' : List Event} {dl : Nat}
    (hcons : c.recv_cold.urgent_signaled = true → c.recv.fin = false →
      c.recv_cold.consumed.val = c.recv.irs.val + 1 + dl)
    (hrs' : receiveState a p' = receiveState a p)
    (hpf' : peerFinSeq a p' = peerFinSeq a p)
    (hrcvd' : rcvdData a p' = rcvdData a p)
    (hro' : recvOctets a p' = recvOctets a p)
    (hab' : acceptedBytes a p' = acceptedBytes a p)
    (hsa' : (∀ w ∈ sentAcks a p', ∀ y,
        le32 (UInt32.ofNat c.recv.next.val) y = true → inRange32 w.1 w.2 y = true →
        inRange32 (UInt32.ofNat c.recv.next.val) (c.recv.edge.val - c.recv.next.val) y = true) ∧
      (∀ sa ∈ sentAcks a p', ∀ w,
        remainingWindow (UInt32.ofNat c.recv.next.val) sa = some w →
        w.1 = UInt32.ofNat c.recv.next.val ∧ w.2 ≤ c.recv.edge.val - c.recv.next.val))
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hearly : RecvEarlyAt lwB lwE c a p) :
    RcvSyncAt lwE c a p' ∧ RecvBufAt lwB c a p' dl ∧ RecvEarlyAt lwB lwE c a p' := by
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, hpf, -, -, hqu⟩ := hrcv
  obtain ⟨hb1, hb2, -, hb4⟩ := hbuf
  have hpo' : peerOctets a p' = peerOctets a p := by unfold peerOctets; rw [hro']
  refine ⟨⟨rs, by rw [hrs', hrs], ?_⟩, ⟨?_, ?_, hcons, ?_⟩, ?_⟩
  · rw [hpf']
    exact ⟨hrn, hrfd, hrfin, hpf, hsa'.1, hsa'.2, hqu⟩
  · rw [hrcvd']; exact hb1
  · rw [hrcvd']; exact hb2
  · rw [hpo', hab']; exact hb4
  · unfold RecvEarlyAt at hearly ⊢; rw [hro', hab']; exact hearly

/-! ## After the peer's FIN -/

theorem text_after_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx} {rs : ReceiveState}
    (hstate : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hfin : c.recv.fin = true)
    (hseg : SegRel sg x.seg)
    (hnofin : x.seg.header.flags.fin = false)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hpeer : (peerSyn p).isSome = true)
    (hrs : receiveState a p = some rs)
    (hq : x.d.queued = rs.queued)
    (hlim : c.recv.next.val < seq.LIMIT.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hearly : RecvEarlyAt lwB lwE c a p)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c6) :
    c6 = c ∧ ReceiveQueueOk a p x ∧
    RcvSyncAt lwE c6 a (p ++ [.received x]) ∧
    RecvBufAt lwB c6 a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c6 a (p ++ [.received x]) := by
  have hfin0' : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hseg.flags]; exact hnofin)
  have hc := arrive_text_nofin_after_fin_spec iR iM eR eM c sg bytes
    (by rcases hstate with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
    hfin0' hlim
  rw [hrun] at hc
  obtain rfl := (TcpLayerArrive.ok_inj hc).symm
  have hrcv0 := hrcv
  obtain ⟨rs0, hrs0, -, hrfd0, -, hpf0, -, hsa2, -⟩ := hrcv
  rw [hrs] at hrs0
  obtain rfl := Option.some.inj hrs0
  have hfd : rs.finDone = true := by rw [hrfd0, hfin]
  have hpfs : (peerFinSeq a p).isSome = true := by rw [hpf0, hfin]
  obtain ⟨hrq, hrs', hpf', hrcvd', hro', hab', -⟩ :=
    receive_snoc_process_after_fin a p x rs hrs hfd hpfs hq
  have hsa' := sentAcks_advance a p x c.recv.next.val c.recv.next.val c.recv.edge.val
    hpeer hnxt (Nat.le_refl _) hle hspan hsa2
  obtain ⟨h1, h2, h3⟩ := stay_clauses lwB lwE (c := c) (p' := p ++ [.received x])
    (fun _ h => by rw [hfin] at h; cases h) (by rw [hrs', hrs]) hpf' hrcvd' hro' hab' hsa'
    hrcv0 hbuf hearly
  exact ⟨rfl, hrq, h1, h2, h3⟩

#print axioms text_after_fin

end TcpLayerTopDataGeneralGoTextStay

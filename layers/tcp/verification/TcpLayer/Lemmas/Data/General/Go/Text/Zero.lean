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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Stay.RecvOctetsSnocUntaken
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # The text stage at a zero receive window (`TcpLayerTopDataGeneralGoTextZero`)

RFC 9293 section 3.10.7.4, first check: "If the RCV.WND is zero, no segments
will be acceptable, but special allowance should be made to accept valid
ACKs, URGs, and RSTs." A segment let through by that allowance on a row in
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 before the peer's FIN is processed but
not taken (`Rx.taken`: its verdict is not `.accept`).

`text_open_zero_window`: `arrive_text` (P2's `ArriveTextOpenPost`) moves
no octet: RCV.NXT stays, the receive ring keeps its octets and no run is
held, so with the decision's queue `x.d.queued` the (empty) positions the
row holds, the decision meets `ReceiveQueueOk` and the row `c6` meets the
receive-side clauses against the log with the arrival appended.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcText
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextStay
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextZero

theorem text_open_zero_window {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hpost : ArriveTextOpenPost lwB lwE c c6 sg bytes)
    (hfin0 : c.recv.fin = false)
    (hverd : x.d.verdict ≠ .accept)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len))
    (hpeer : (peerSyn p).isSome = true)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hzero : c.recv.edge.val = c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl) :
    ReceiveQueueOk a p x ∧
    RcvSyncAt lwE c6 a (p ++ [.received x]) ∧
    RecvBufAt lwB c6 a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c6 a (p ++ [.received x]) := by
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, hcons1, hcons2, hsig, -, -, htake⟩ := hpost
  have hn_ge := htake.next_lower
  have hn_le := htake.next_upper
  have hlen' := htake.length
  have hruns' := htake.runs
  have hold := htake.old_bytes
  dsimp only at hn_ge hn_le hlen' hruns' hold
  have hedge6 : c6.recv.edge = c.recv.edge := by rw [heq]
  have hfin6 : c6.recv.fin = c.recv.fin := by rw [heq]
  have hirs6 : c6.recv.irs = c.recv.irs := by rw [heq]
  have hnext6 : c6.recv.next.val = c.recv.next.val := by omega
  have hlen6 : c6.recv_buffer.len.val = c.recv_buffer.len.val := by rw [hlen', hnext6]; simp
  -- No run is held: the window `[RCV.NXT, edge)` is empty.
  have hb1_none : ∀ y, y ∉ boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) := by
    intro y hy
    obtain ⟨r, hr, q, h1, h2, -⟩ := exists_of_mem_boardSeqs hy
    have := hruns'.within r hr
    omega
  have hq_nil : x.d.queued = [] := by
    rw [hq]; exact List.eq_nil_iff_forall_not_mem.mpr hb1_none
  have htk : x.taken = false := by
    unfold Rx.taken
    rw [beq_false_of_ne hverd]; rfl
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, hpf, -, hsa2, hqu⟩ := hrcv
  have noMarker : keptPeerFin c = none := by
    rw [keptPeerFin_none_iff]
    intro bounds
    rw [hzero] at bounds
    exact (Nat.not_lt_of_ge bounds.2.1) bounds.2.2
  have modelMarker : rs.fin = none := (hrfin hfin0).trans noMarker
  have finalMarker : keptPeerFin c6 = none := by
    rw [keptPeerFin_none_iff]
    intro bounds
    rw [hnext6, hedge6, hzero] at bounds
    exact (Nat.not_lt_of_ge bounds.2.1) bounds.2.2
  have hrs_nil : rs.queued = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    rcases hqu y hy with ⟨r, hr, q, h1, h2, -⟩ | finish
    · have := hruns.within r hr
      omega
    · rw [modelMarker] at finish
      cases finish
  have hqq : x.d.queued = rs.queued := by rw [hq_nil, hrs_nil]
  have hrs' := receiveState_snoc_untaken a p x rs htk hrs hqq
  have hrcvd' := rcvdData_snoc_untaken a p x rs htk hrs hqq
  have hro' := recvOctets_snoc_untaken a p x rs htk hrs hqq
  have hab' := acceptedBytes_snoc_untaken a p x htk
  have hpf' : peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
    unfold peerFinSeq; rw [hrs', hrs]
  have hpo' : peerOctets a (p ++ [.received x]) = peerOctets a p := by
    unfold peerOctets; rw [hro']
  have hsa' := sentAcks_advance a p x c.recv.next.val c.recv.next.val c.recv.edge.val
    hpeer hnxt (Nat.le_refl _) (by omega) (by omega) hsa2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbuf
  refine ⟨receiveQueueOk_untaken a p x rs htk hrs hqq, ?_, ?_, ?_⟩
  · refine ⟨rs, hrs', ?_, by rw [hfin6]; exact hrfd, fun _ => modelMarker.trans finalMarker.symm,
      by rw [hpf', hfin6]; exact hpf, ?_, ?_, ?_⟩
    · rw [hrn, hnext6]
    · rw [hedge6, hnext6]; exact hsa'.1
    · rw [hedge6, hnext6]; exact hsa'.2
    · intro y hy; rw [hrs_nil] at hy; cases hy
  · refine ⟨by rw [hrcvd', hlen6]; exact hb1, by rw [hfin6, hirs6, hnext6, hrcvd']; exact hb2, ?_, ?_⟩
    · intro hs _
      rw [hirs6]
      cases hu : ((sg.flags &&& arrive.URG) != 0#u8)
      · have hc := hcons2 hu
        rw [hsig, hu] at hs
        simp only [Bool.false_and, Bool.false_or] at hs
        rw [hc]
        exact hb3 hs hfin0
      · rw [hcons1 hu]
        rw [hfin0] at hb2
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hb2
        omega
    · intro k hk
      dsimp only
      have hk0 : k < c.recv_buffer.len.val := by omega
      rw [hold k hk0, hpo', hab']
      exact hb4 k hk0
  · intro r hr q h1 h2
    exfalso
    have hw := hruns'.within r hr
    omega

#print axioms text_open_zero_window

end TcpLayerTopDataGeneralGoTextZero

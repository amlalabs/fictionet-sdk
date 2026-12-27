import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.Fin.ReceiveArrivalOpenFinTaken
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopDataRunsMem TcpLayerTopDataProcPos
open TcpLayerTopDataRfcRx (withPrefix_snoc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcRfcFin

open TcpLayerAcceptable (lifted)
open TcpLayerArrive (ofNat32)

/-- **`ReceiveQueueOk` for a FIN segment on a row that keeps the peer's FIN
at `kf` beyond RCV.NXT, when the arrival brings no position at RCV.NXT**
(`hgap`: the segment starts past RCV.NXT, or ends with its FIN below it).
RCV.NXT stays (no queued or brought position is RCV.NXT). The candidate FIN
is the kept one, or the segment's FIN at `fp` when it is offered below `kf`
(RFC 9293 section 3.10.7.4: the earliest FIN ends the stream); it is
discarded when the decision does not queue it. A decision queuing positions
past RCV.NXT, at or before `kf`, held, the kept FIN or brought (at or before
`fp` once the decision keeps `fp` below `kf`) meets `ReceiveQueueOk`. -/
theorem receiveQueueOk_kept_fin_untaken (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (b0 : Board) (nxt edge kf : Nat)
    (hverd : r.d.verdict = .accept) (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false) (hfin : r.seg.header.flags.fin = true)
    (hpeer : (peerSyn p).isSome = true)
    (hrs : receiveState a p = some rs) (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false) (hrfin : rs.fin = some (UInt32.ofNat kf))
    (hb0_win : ∀ seg ∈ b0, nxt ≤ seg.1 ∧ seg.2 ≤ edge)
    (hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 ∨ rs.fin = some y)
    (hnxt : r.d.rcvNxt = UInt32.ofNat nxt) (hwnd : r.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt) (hle : nxt ≤ edge) (hspan : edge - nxt ≤ 1073741824)
    (hdlen : r.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (hkf_lo : nxt < kf) (hkf_hi : kf < edge)
    (hnot : ¬ inBoard b0 nxt)
    (hgap : nxt < lifted nxt r.seg.header.seq.toNat ∨
      lifted nxt r.seg.header.seq.toNat + r.seg.data.length < nxt)
    (hq : ∀ y ∈ r.d.queued, ∃ q, y = UInt32.ofNat q ∧ nxt < q ∧ q ≤ kf ∧
      (inBoard b0 q ∨ q = kf ∨ (lifted nxt r.seg.header.seq.toNat ≤ q ∧
        q ≤ lifted nxt r.seg.header.seq.toNat + r.seg.data.length ∧ q < edge)) ∧
      (nxt < lifted nxt r.seg.header.seq.toNat + r.seg.data.length →
        lifted nxt r.seg.header.seq.toNat + r.seg.data.length < kf →
        UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) ∈ r.d.queued →
        q ≤ lifted nxt r.seg.header.seq.toNat + r.seg.data.length)) :
    ReceiveQueueOk a p r := by
  have htak : r.taken = true := by unfold Rx.taken; rw [hverd, hact]; rfl
  have hadd := (receivePositions_open a p r nxt edge hpeer hnosyn hnxt hwnd hnxt_ge hle hspan
    hdlen hsa).2
  have hsl : r.seg.segLen = r.seg.data.length + 1 := by simp [Segment.segLen, hnosyn, hfin]
  have hpos_mod : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat) = r.seg.header.seq :=
    ofNat32_lifted_eq nxt r.seg.header.seq hnxt_ge
  have hpos_bd := lifted_bounds nxt r.seg.header.seq.toNat hnxt_ge r.seg.header.seq.toBitVec.isLt
  generalize lifted nxt r.seg.header.seq.toNat = pos at hadd hpos_mod hpos_bd hgap hq
  have hfp : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) =
      UInt32.ofNat (pos + r.seg.data.length) := by
    rw [hsl, Nat.add_sub_cancel, ← hpos_mod, ofNat32_add_eq]
  have inA : ∀ q, nxt ≤ q → q < edge → pos ≤ q → q ≤ pos + r.seg.data.length →
      UInt32.ofNat q ∈ receivePositions a p r := fun q h1 h2 h3 h4 =>
    (hadd _).mpr ⟨q, Nat.max_le.mpr ⟨h3, h1⟩, Nat.lt_min.mpr ⟨by rw [hsl]; omega, h2⟩, rfl⟩
  have inQ : ∀ q, nxt ≤ q → q < edge → (inBoard b0 q ∨ q = kf) → UInt32.ofNat q ∈ rs.queued := by
    intro q h1 h2 h
    rcases h with hb | rfl
    · exact (hq0 _).mpr (Or.inl ((mem_boardSeqs_iff hb0_win (by omega) h1 h2).mpr hb))
    · exact (hq0 _).mpr (Or.inr hrfin)
  have notQ : rs.next ∉ rs.queued := by
    rw [hrn]
    intro hm
    rcases (hq0 _).mp hm with hb | hf
    · exact hnot ((mem_boardSeqs_iff hb0_win (by omega) (Nat.le_refl _) (by omega)).mp hb)
    · rw [hrfin] at hf
      have hmod : kf % 4294967296 = nxt % 4294967296 := by
        have := congrArg UInt32.toNat (Option.some.inj hf); simpa [ofNat32] using this
      omega
  have notA : rs.next ∉ receivePositions a p r := by
    rw [hrn]
    intro hm
    obtain ⟨q, hq1, hq2, heq⟩ := (hadd _).mp hm
    have hmod : nxt % 4294967296 = q % 4294967296 := by
      have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
    have hq1' := Nat.max_le.mp hq1
    have hq2' := Nat.lt_min.mp hq2
    rw [hsl] at hq2'
    have hqn : q = nxt := by omega
    omega
  have stay : ∀ l : List UInt32, (∀ y ∈ l, y ∈ rs.queued ∨ y ∈ receivePositions a p r) →
      consumePositions l.length rs.next l = rs.next := by
    intro l hl
    apply consume_stays
    intro hm
    rcases hl _ hm with h | h
    · exact notQ h
    · exact notA h
  have fromBoth : ∀ (f : UInt32 → Bool) (l : List UInt32), (∀ y ∈ l, y ∈ receivePositions a p r) →
      ∀ y ∈ (rs.queued ++ l).filter f, y ∈ rs.queued ∨ y ∈ receivePositions a p r := by
    intro f l hl y hy
    rcases List.mem_append.mp (List.mem_filter.mp hy).1 with h | h
    · exact Or.inl h
    · exact Or.inr (hl y h)
  have notDoneK : lt32 (UInt32.ofNat kf) rs.next = false := by
    rw [hrn]; exact lt32_ofNat_false_le (Nat.le_of_lt hkf_lo) (by omega)
  -- The positions the decision queues: held, the kept FIN, or brought.
  have src : ∀ q, nxt < q → q ≤ kf →
      (inBoard b0 q ∨ q = kf ∨ (pos ≤ q ∧ q ≤ pos + r.seg.data.length ∧ q < edge)) →
      UInt32.ofNat q ∈ rs.queued ∨ UInt32.ofNat q ∈ receivePositions a p r := by
    intro q h1 h2 h
    rcases h with hb | hk | ⟨s1, s2, s3⟩
    · exact Or.inl (inQ q (by omega) (by omega) (Or.inl hb))
    · exact Or.inl (inQ q (by omega) (by omega) (Or.inr hk))
    · exact Or.inr (inA q (by omega) s3 s1 s2)
  unfold ReceiveQueueOk
  rw [hrs]
  -- The candidate FIN is the kept one: the queue is the eligible positions up to it.
  have viaKept : receiveArrival a p (some rs) r = some {
        next := rs.next
        queued := ((rs.queued ++ receivePositions a p r).filter
          (fun y => le32 rs.next y && le32 y (UInt32.ofNat kf))).filter (le32 rs.next)
        fin := some (UInt32.ofNat kf)
        finDone := false } →
      match receiveArrival a p (some rs) r with
      | none => r.d.queued = []
      | some q => ∀ y ∈ r.d.queued, y ∈ q.queued := by
    intro harr
    rw [harr]
    intro y hy
    obtain ⟨q, rfl, h1, h2, hs, -⟩ := hq y hy
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rcases src q h1 h2 hs with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h
    · exact (Bool.and_eq_true _ _).mpr ⟨by rw [hrn]; exact le32_ofNat_true (by omega) (by omega),
            le32_ofNat_true h2 (by omega)⟩
    · rw [hrn]; exact le32_ofNat_true (by omega) (by omega)
  let qsK := (rs.queued ++ receivePositions a p r).filter
    (fun y => le32 rs.next y && le32 y (UInt32.ofNat kf))
  have consumedK : consumePositions qsK.length rs.next qsK = rs.next :=
    stay qsK (fromBoth _ _ (fun _ h => h))
  by_cases hoff : (r.seg.header.flags.fin &&
      (receivePositions a p r).contains (UInt32.ofNat (pos + r.seg.data.length))) = true
  · -- The segment's FIN offered: its place is past RCV.NXT and below the edge.
    have hFR : UInt32.ofNat (pos + r.seg.data.length) ∈ receivePositions a p r := by
      rw [hfin, Bool.true_and] at hoff
      exact List.contains_iff_mem.mp hoff
    obtain ⟨qe, hqe1, hqe2, hqe⟩ := (hadd _).mp hFR
    have hqe1' := Nat.max_le.mp hqe1
    have hqe2' := Nat.lt_min.mp hqe2
    rw [hsl] at hqe2'
    have hmod : (pos + r.seg.data.length) % 4294967296 = qe % 4294967296 := by
      have := congrArg UInt32.toNat hqe; simpa [ofNat32] using this
    have hqe_eq : qe = pos + r.seg.data.length := by omega
    subst hqe_eq
    have hfe_lo : nxt < pos + r.seg.data.length := by omega
    have hfe_hi : pos + r.seg.data.length < edge := hqe2'.2
    have notDoneF : lt32 (UInt32.ofNat (pos + r.seg.data.length)) rs.next = false := by
      rw [hrn]; exact lt32_ofNat_false_le (Nat.le_of_lt hfe_lo) (by omega)
    by_cases hlt : pos + r.seg.data.length < kf
    · have hltb : lt32 (UInt32.ofNat (pos + r.seg.data.length)) (UInt32.ofNat kf) = true :=
        lt32_ofNat_true_lt' hlt (by omega)
      have hne : (some (UInt32.ofNat (pos + r.seg.data.length)) != some (UInt32.ofNat kf)) = true := by
        apply bne_iff_ne.mpr
        intro heq
        have hmod' : (pos + r.seg.data.length) % 4294967296 = kf % 4294967296 := by
          have := congrArg UInt32.toNat (Option.some.inj heq); simpa [ofNat32] using this
        omega
      let qsE := (rs.queued ++ receivePositions a p r).filter
        (fun y => le32 rs.next y && le32 y (UInt32.ofNat (pos + r.seg.data.length)))
      have consumedE : consumePositions qsE.length rs.next qsE = rs.next :=
        stay qsE (fromBoth _ _ (fun _ h => h))
      by_cases hkeep : UInt32.ofNat (pos + r.seg.data.length) ∈ r.d.queued
      · -- Kept: the queue lies at or before the segment's FIN.
        have held : r.d.queued.contains (UInt32.ofNat (pos + r.seg.data.length)) = true :=
          List.contains_iff_mem.mpr hkeep
        rw [arrival_kept_offered_held a p r rs _ _ htak hrfd hfp hoff hrfin hltb consumedE notDoneF
          held]
        intro y hy
        obtain ⟨q, rfl, h1, h2, hs, hcut⟩ := hq y hy
        have hqe : q ≤ pos + r.seg.data.length := hcut hfe_lo hlt hkeep
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · rcases src q h1 h2 hs with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ h
        · exact (Bool.and_eq_true _ _).mpr ⟨by rw [hrn]; exact le32_ofNat_true (by omega) (by omega),
            le32_ofNat_true hqe (by omega)⟩
        · rw [hrn]; exact le32_ofNat_true (by omega) (by omega)
      · -- Discarded: the kept FIN stays the candidate, the brought FIN dropped.
        have notHeld : r.d.queued.contains (UInt32.ofNat (pos + r.seg.data.length)) = false := by
          cases h : r.d.queued.contains (UInt32.ofNat (pos + r.seg.data.length)) with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp h) hkeep
        rw [arrival_kept_offered_discarded a p r rs _ _ htak hrfd hfp hoff hrfin hltb hne consumedE
          notDoneF notHeld]
        intro y hy
        obtain ⟨q, rfl, h1, h2, hs, -⟩ := hq y hy
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · rcases src q h1 h2 hs with h | h
          · exact List.mem_append_left _ h
          · refine List.mem_append_right _ (List.mem_filter.mpr ⟨h, ?_⟩)
            apply bne_iff_ne.mpr
            intro heq
            exact hkeep (heq ▸ hy)
        · exact (Bool.and_eq_true _ _).mpr ⟨by rw [hrn]; exact le32_ofNat_true (by omega) (by omega),
            le32_ofNat_true h2 (by omega)⟩
        · rw [hrn]; exact le32_ofNat_true (by omega) (by omega)
    · -- At or past the kept FIN: the kept FIN stays the candidate.
      have hltb : lt32 (UInt32.ofNat (pos + r.seg.data.length)) (UInt32.ofNat kf) = false :=
        lt32_ofNat_false_le (by omega) (by omega)
      exact viaKept (arrival_kept_offered_past a p r rs _ _ htak hrfd hfp hoff hrfin hltb consumedK
        notDoneK)
  · -- The segment's FIN not offered: the kept FIN stays the candidate.
    have hoff' : (r.seg.header.flags.fin &&
        (receivePositions a p r).contains (UInt32.ofNat (pos + r.seg.data.length))) = false :=
      Bool.eq_false_iff.mpr hoff
    exact viaKept (arrival_kept_not_offered a p r rs _ _ htak hrfd hfp hoff' hrfin consumedK
      notDoneK)

/-- **The octets after an open-row FIN taken in order**: the text taken
before the FIN extends the peer's octets and the accepted bytes, as for a
segment without FIN (`recvOctets_and_acceptedBytes_snoc_process_nofin`); the
FIN's place carries no octet. -/
theorem recvOctets_and_acceptedBytes_snoc_process_fin_taken (a : Agreed) (p : List Event)
    (r : Rx) (rs : ReceiveState) (b0 : Board) (irs nxt edge : Nat) (oldByte : Nat → UInt8)
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hfin : r.seg.header.flags.fin = true)
    (hpeer : (peerSyn p).isSome = true)
    (hest : (established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (hrs : receiveState a p = some rs)
    (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false)
    (hrfin : ∀ f, rs.fin = some f → ∃ k, f = UInt32.ofNat k ∧
      lifted nxt r.seg.header.seq.toNat + r.seg.data.length ≤ k ∧ k < edge)
    (hb0_win : ∀ seg ∈ b0, nxt ≤ seg.1 ∧ seg.2 ≤ edge)
    (hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 ∨ rs.fin = some y)
    (hnxt : r.d.rcvNxt = UInt32.ofNat nxt)
    (hwnd : r.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt)
    (hle : nxt ≤ edge)
    (hspan : edge - nxt ≤ 1073741824)
    (hdlen : r.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (hfin_lo : nxt ≤ lifted nxt r.seg.header.seq.toNat + r.seg.data.length)
    (hfin_hi : lifted nxt r.seg.header.seq.toNat + r.seg.data.length < edge)
    (hcov : ∀ q, nxt ≤ q → q < lifted nxt r.seg.header.seq.toNat + r.seg.data.length →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (hq1 : r.d.queued = [])
    (hrcvd_eq : nxt = irs + 1 + rcvdData a p)
    (hprev_held : ∀ q, inBoard b0 q →
      (recvOctets a p).held.lookup (UInt32.ofNat q) = some (oldByte q) ∧
      (q - (irs + 1), oldByte q) ∈ acceptedBytes a p) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let byteAt := fun q => if inBoard b0 q then oldByte q else r.seg.data.getD (q - pos) 0
    (∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ k, k < rcvdData a p → (peerOctets a (p ++ [.received r]))[k]? = (peerOctets a p)[k]?) ∧
    (∀ k, k < lifted nxt r.seg.header.seq.toNat + r.seg.data.length - nxt →
      (peerOctets a (p ++ [.received r]))[rcvdData a p + k]? = some (some (byteAt (nxt + k))) ∧
      (rcvdData a p + k, byteAt (nxt + k)) ∈ acceptedBytes a (p ++ [.received r])) := by
  obtain ⟨-, after, -, -⟩ := receiveArrival_open_fin_taken a p r rs b0 nxt edge hverd hact hnosyn
    hfin hpeer hest hrs hrn hrfd hrfin hb0_win hq0 hnxt hwnd hnxt_ge hle hspan hdlen hsa hfin_lo
    hfin_hi (fun q h1 h2 => (hcov q h1 h2).imp id (fun h => h.1)) hq1
  have beforeFin : ∀ q, nxt ≤ q →
      (q < lifted nxt r.seg.header.seq.toNat + r.seg.data.length ∨ inBoard [] q) →
      (match some (UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length)) with
        | none => true | some f => lt32 (UInt32.ofNat q) f) = true := by
    intro q lower scope
    rcases scope with upper | ⟨run, absent, -⟩
    · change lt32 (UInt32.ofNat q)
        (UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length)) = true
      rw [TcpLayerArrive.lt32_nat, ofNat32, ofNat32]
      simp only [decide_eq_true_eq]
      omega
    · cases absent
  have boardAt : ∀ q, nxt ≤ q → q < edge →
      (q < lifted nxt r.seg.header.seq.toNat + r.seg.data.length ∨ inBoard [] q) →
      (UInt32.ofNat q ∈ rs.queued ↔ inBoard b0 q) := by
    intro q lo hi hscope
    have hq : q < lifted nxt r.seg.header.seq.toNat + r.seg.data.length := by
      rcases hscope with h | ⟨run, absent, -⟩
      · exact h
      · cases absent
    rw [hq0, mem_boardSeqs_iff hb0_win (by omega) lo hi]
    -- A FIN retained before is at or after this one, so not at `q`.
    refine ⟨fun h => h.elim id (fun hf => ?_), Or.inl⟩
    obtain ⟨k, hk, hk1, hk2⟩ := hrfin _ hf
    have hmod : q % 4294967296 = k % 4294967296 := by
      have := congrArg UInt32.toNat hk; simpa [TcpLayerArrive.ofNat32] using this
    omega
  have bytes := TcpLayerTopDataProcRfc.recvOctets_and_acceptedBytes_snoc_process_text a p r rs b0 []
    irs nxt (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge oldByte true
    (fin' := some (UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length)))
    hverd hact hnosyn hpeer hrs hrn hrfd (fun _ => rfl) (fun h => by cases h) beforeFin
    (queue := []) (by simpa using after) (by rintro _ ⟨run, absent, -⟩; cases absent) boardAt
    hnxt hwnd hnxt_ge hle hspan hdlen hsa hfin_lo (Nat.le_of_lt hfin_hi) hcov
    (by rintro q ⟨run, noRun, -⟩; cases noRun)
    (by rintro q ⟨run, noRun, -⟩; cases noRun) hrcvd_eq hprev_held
  exact ⟨bytes.1, bytes.2.1, bytes.2.2.1⟩

end TcpLayerTopDataProcRfcFin

#print axioms TcpLayerTopDataProcRfcFin.receiveQueueOk_kept_fin_untaken
#print axioms TcpLayerTopDataProcRfcFin.recvOctets_and_acceptedBytes_snoc_process_fin_taken

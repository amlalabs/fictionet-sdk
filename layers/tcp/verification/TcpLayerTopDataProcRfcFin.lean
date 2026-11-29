import TcpLayerTopDataProcRfc
import TcpLayerTopCloseArriveFinLog

/-! # A FIN offered to the receive state on an open row (`TcpLayerTopDataProcRfcFin`)

`receiveQueueOk_open_fin_offered`: an open-row segment without SYN carries a
FIN whose place `fp` (the octet after its text, RFC 9293 section 3.9) is in
`[RCV.NXT, RCV.EDGE)`, so `receiveArrival` offers it, and RCV.NXT moves only
to `nxt' < fp`, over the octets held or brought in order. The eighth check
(RFC 9293 section 3.10.7.4) takes a FIN only in order, so the FIN stays out of
order: kept when the decision queues its place (the queue then lies at or
before it), discarded otherwise (the queue is the text's, RFC 2018 section
8). A decision whose queue lies from `nxt'` up to the FIN, over held or
brought positions, meets `ReceiveQueueOk` either way.

The arrival is read the way `TcpLayerTopDataProcRfc.receiveState_open_advances_before_pending_fin`
reads it: `receiveArrival` unfolded and simplified with the eligible
positions, RCV.NXT after them and the FIN's state named.
-/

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

private theorem lt32_ofNat_false_le {a b : Nat} (hab : b ≤ a) (hd : a - b < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = false := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_false_iff_not, not_and, Nat.not_lt]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- `receiveArrival` with a FIN offered at `F` and kept: RCV.NXT moves to `N'`
before it, and the queue is the eligible positions from `N'` on. -/
theorem arrival_fin_kept (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (F N' : UInt32) (htak : r.taken = true) (hrfd : rs.finDone = false)
    (hfp : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) = F)
    (hoffers : (r.seg.header.flags.fin && (receivePositions a p r).contains F) = true)
    (hrfin : rs.fin = none) (hest : established a (p ++ [.received r]) = true)
    (hcons : consumePositions
      ((rs.queued ++ receivePositions a p r).filter (fun y => le32 rs.next y && le32 y F)).length
      rs.next ((rs.queued ++ receivePositions a p r).filter (fun y => le32 rs.next y && le32 y F)) =
        N')
    (hnotDone : lt32 F N' = false) (held : r.d.queued.contains F = true) :
    receiveArrival a p (some rs) r =
      some {
        next := N'
        queued := ((rs.queued ++ receivePositions a p r).filter
          (fun y => le32 rs.next y && le32 y F)).filter (le32 N')
        fin := some F
        finDone := false } := by
  unfold receiveArrival
  simp only [htak, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some, hrfd,
    hfp, hoffers, hrfin, hest, Bool.true_or, hcons, Option.any_some, hnotDone,
    held, Bool.not_false, Bool.and_false]

/-- `receiveArrival` with a FIN offered at `F` and discarded: RCV.NXT moves to
`N'` before it, no FIN is kept and the queue is the text's from `N'` on. -/
theorem arrival_fin_discarded (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (F N' : UInt32) (htak : r.taken = true) (hrfd : rs.finDone = false)
    (hfp : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) = F)
    (hoffers : (r.seg.header.flags.fin && (receivePositions a p r).contains F) = true)
    (hrfin : rs.fin = none) (hest : established a (p ++ [.received r]) = true)
    (hcons : consumePositions
      ((rs.queued ++ receivePositions a p r).filter (fun y => le32 rs.next y && le32 y F)).length
      rs.next ((rs.queued ++ receivePositions a p r).filter (fun y => le32 rs.next y && le32 y F)) =
        N')
    (hnotDone : lt32 F N' = false) (notHeld : r.d.queued.contains F = false) :
    receiveArrival a p (some rs) r =
      some {
        next := N'
        queued := ((rs.queued ++ (receivePositions a p r).filter (· != F)).filter
          (fun y => le32 rs.next y && true)).filter (le32 N')
        fin := none
        finDone := false } := by
  have hbne : (some F != (none : Option UInt32)) = true := rfl
  unfold receiveArrival
  simp only [htak, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some, hrfd,
    hfp, hoffers, hrfin, hest, Bool.true_or, hcons, Option.any_some,
    hnotDone, notHeld, Bool.not_false, hbne, Bool.true_and, Option.filter_none]

/-- **`ReceiveQueueOk` for an offered FIN not reached** (see the module
comment). `hq`: every queued position is `nxt'` or later and at or before the
FIN, held or brought. -/
theorem receiveQueueOk_open_fin_offered (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (b0 : Board) (nxt nxt' edge : Nat)
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hfin : r.seg.header.flags.fin = true)
    (hpeer : (peerSyn p).isSome = true)
    (hest : established a (p ++ [.received r]) = true)
    (hrs : receiveState a p = some rs)
    (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false)
    (hrfin : rs.fin = none)
    (hb0_win : ∀ seg ∈ b0, nxt ≤ seg.1 ∧ seg.2 ≤ edge)
    (hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0)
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
    (hnxt'_ge : nxt ≤ nxt')
    (hnxt'_lt : nxt' < lifted nxt r.seg.header.seq.toNat + r.seg.data.length)
    (hcov : ∀ q, nxt ≤ q → q < nxt' →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < lifted nxt r.seg.header.seq.toNat + r.seg.data.length))
    (hstop : ¬ (inBoard b0 nxt' ∨
      (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ nxt' ∧
       nxt' < lifted nxt r.seg.header.seq.toNat + r.seg.data.length)))
    (hq : ∀ y ∈ r.d.queued, ∃ q, nxt' ≤ q ∧
      q ≤ lifted nxt r.seg.header.seq.toNat + r.seg.data.length ∧
      (inBoard b0 q ∨ max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q) ∧ y = UInt32.ofNat q) :
    ReceiveQueueOk a p r := by
  have htak : r.taken = true := by unfold Rx.taken; rw [hverd, hact]; rfl
  have hadd := (receivePositions_open a p r nxt edge hpeer hnosyn hnxt hwnd hnxt_ge hle hspan
    hdlen hsa).2
  have hsl : r.seg.segLen = r.seg.data.length + 1 := by simp [Segment.segLen, hnosyn, hfin]
  have hpos_mod : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat) = r.seg.header.seq :=
    ofNat32_lifted_eq nxt r.seg.header.seq hnxt_ge
  generalize lifted nxt r.seg.header.seq.toNat = pos at hadd hpos_mod hfin_lo hfin_hi hnxt'_lt hcov hstop hq
  have hfp : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) =
      UInt32.ofNat (pos + r.seg.data.length) := by
    rw [hsl, Nat.add_sub_cancel, ← hpos_mod, ofNat32_add_eq]
  -- The FIN is offered: its place is one of the segment's positions.
  have hoffers : (r.seg.header.flags.fin &&
      (receivePositions a p r).contains (UInt32.ofNat (pos + r.seg.data.length))) = true := by
    rw [hfin, Bool.true_and]
    exact List.contains_iff_mem.mpr ((hadd _).mpr ⟨pos + r.seg.data.length,
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, hfin_lo⟩,
      Nat.lt_min.mpr ⟨by rw [hsl]; omega, hfin_hi⟩, rfl⟩)
  -- The positions eligible with the FIN: held or brought, from RCV.NXT up to the FIN.
  let qs := (rs.queued ++ receivePositions a p r).filter
    (fun y => le32 rs.next y && le32 y (UInt32.ofNat (pos + r.seg.data.length)))
  have hqs_in : ∀ q, nxt ≤ q → q ≤ pos + r.seg.data.length →
      (inBoard b0 q ∨ max pos nxt ≤ q) → UInt32.ofNat q ∈ qs := by
    intro q h1 h2 hdisj
    simp only [qs, List.mem_filter, List.mem_append, Bool.and_eq_true, hrn]
    refine ⟨?_, le32_ofNat_true h1 (by omega), le32_ofNat_true h2 (by omega)⟩
    rcases hdisj with hin | hlo
    · exact Or.inl ((hq0 _).mpr ((mem_boardSeqs_iff hb0_win (by omega) h1 (by omega)).mpr hin))
    · exact Or.inr ((hadd _).mpr ⟨q, hlo, Nat.lt_min.mpr ⟨by rw [hsl]; omega, by omega⟩, rfl⟩)
  -- RCV.NXT moves to `nxt'`: every position before it is eligible, `nxt'` is not.
  have hstopq : UInt32.ofNat nxt' ∉ qs := by
    intro hin
    simp only [qs, List.mem_filter, List.mem_append, Bool.and_eq_true, hrn] at hin
    obtain ⟨hy0 | hy1, -, -⟩ := hin
    · obtain ⟨q, h1, h2, hinb, heq⟩ := mem_boardSeqs_exists hb0_win ((hq0 _).mp hy0)
      have hmod : nxt' % 4294967296 = q % 4294967296 := by
        have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
      have hqq : nxt' = q := by omega
      subst hqq
      exact hstop (Or.inl hinb)
    · obtain ⟨q, hq1, hq2, heq⟩ := (hadd _).mp hy1
      have hmod : nxt' % 4294967296 = q % 4294967296 := by
        have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
      have hq2' := Nat.lt_min.mp hq2
      rw [hsl] at hq2'
      have hqq : nxt' = q := by omega
      subst hqq
      exact hstop (Or.inr ⟨hq1, hnxt'_lt⟩)
  have hcons := (consumePositions_eq_of_prefix qs nxt nxt' hnxt'_ge (by omega)
    (fun q h1 h2 => hqs_in q h1 (by omega) ((hcov q h1 h2).imp id (fun h => h.1))) hstopq).2
  rw [← hrn] at hcons
  -- The FIN is not taken: RCV.NXT stops before it.
  have hnotDone : lt32 (UInt32.ofNat (pos + r.seg.data.length)) (UInt32.ofNat nxt') = false := by
    exact lt32_ofNat_false_le (Nat.le_of_lt hnxt'_lt) (by omega)
  unfold ReceiveQueueOk
  rw [hrs]
  by_cases hkeep : UInt32.ofNat (pos + r.seg.data.length) ∈ r.d.queued
  · -- The FIN's place queued: kept, the queue cut at it.
    have held : r.d.queued.contains (UInt32.ofNat (pos + r.seg.data.length)) = true :=
      List.contains_iff_mem.mpr hkeep
    have arrived := arrival_fin_kept a p r rs _ _ htak hrfd hfp hoffers hrfin hest hcons
      hnotDone held
    rw [arrived]
    intro y hy
    obtain ⟨q, h1, h2, hdisj, rfl⟩ := hq y hy
    exact List.mem_filter.mpr ⟨hqs_in q (by omega) h2 hdisj, le32_ofNat_true h1 (by omega)⟩
  · -- The FIN's place not queued: discarded, the queue the text's.
    have notHeld : r.d.queued.contains (UInt32.ofNat (pos + r.seg.data.length)) = false := by
      cases h : r.d.queued.contains (UInt32.ofNat (pos + r.seg.data.length)) with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp h) hkeep
    have arrived := arrival_fin_discarded a p r rs _ _ htak hrfd hfp hoffers hrfin hest hcons
      hnotDone notHeld
    rw [arrived]
    intro y hy
    obtain ⟨q, h1, h2, hdisj, rfl⟩ := hq y hy
    have hlt : q < pos + r.seg.data.length := by
      rcases Nat.lt_or_ge q (pos + r.seg.data.length) with h | h
      · exact h
      · have hqe : q = pos + r.seg.data.length := by omega
        rw [hqe] at hy
        exact absurd hy hkeep
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, ?_⟩, le32_ofNat_true h1 (by omega)⟩
    · rcases hdisj with hin | hlo
      · exact List.mem_append_left _
          ((hq0 _).mpr ((mem_boardSeqs_iff hb0_win (by omega) (by omega) (by omega)).mpr hin))
      · refine List.mem_append_right _ (List.mem_filter.mpr
          ⟨(hadd _).mpr ⟨q, hlo, Nat.lt_min.mpr ⟨by rw [hsl]; omega, by omega⟩, rfl⟩, ?_⟩)
        show (UInt32.ofNat q != UInt32.ofNat (pos + r.seg.data.length)) = true
        apply bne_iff_ne.mpr
        intro heq
        have hmod : q % 4294967296 = (pos + r.seg.data.length) % 4294967296 := by
          have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
        omega
    · show (le32 rs.next (UInt32.ofNat q) && true) = true
      rw [hrn, Bool.and_true]
      exact le32_ofNat_true (by omega) (by omega)

/-! ## The FIN taken in order -/

/-- **An open-row FIN in order** (RFC 9293 section 3.10.7.4, eighth check:
"advance RCV.NXT over the FIN"): its place `fp` (the octet after the text) is
in `[RCV.NXT, RCV.EDGE)` and every position from RCV.NXT up to it is held
(`b0`) or brought by this segment, so `FinInOrder` holds at the distance
`fp - nxt` (the text the arrival takes before the FIN). This is
`TcpLayerTopCloseArriveFinLog.bare_fin_in_order` with text. -/
theorem fin_in_order_open (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (b0 : Board) (nxt edge : Nat)
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hfin : r.seg.header.flags.fin = true)
    (hpeer : (peerSyn p).isSome = true)
    (hest : established a (p ++ [.received r]) = true)
    (hrs : receiveState a p = some rs)
    (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false)
    (hrfin : rs.fin = none)
    (hb0_win : ∀ seg ∈ b0, nxt ≤ seg.1 ∧ seg.2 ≤ edge)
    (hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0)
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
      inBoard b0 q ∨ max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q) :
    TcpLayerTopCloseArriveFinLog.FinInOrder a p r rs
      (lifted nxt r.seg.header.seq.toNat + r.seg.data.length - nxt) := by
  have htak : r.taken = true := by unfold Rx.taken; rw [hverd, hact]; rfl
  have hadd := (receivePositions_open a p r nxt edge hpeer hnosyn hnxt hwnd hnxt_ge hle hspan
    hdlen hsa).2
  have hsl : r.seg.segLen = r.seg.data.length + 1 := by simp [Segment.segLen, hnosyn, hfin]
  have hpos_mod : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat) = r.seg.header.seq :=
    ofNat32_lifted_eq nxt r.seg.header.seq hnxt_ge
  generalize lifted nxt r.seg.header.seq.toNat = pos at hadd hpos_mod hfin_lo hfin_hi hcov ⊢
  have hat : rs.next + UInt32.ofNat (pos + r.seg.data.length - nxt) =
      UInt32.ofNat (pos + r.seg.data.length) := by
    rw [hrn, ofNat32_add_eq, Nat.add_sub_cancel' hfin_lo]
  have hpos_in : ∀ q, max pos nxt ≤ q → q ≤ pos + r.seg.data.length →
      UInt32.ofNat q ∈ receivePositions a p r := fun q h1 h2 =>
    (hadd _).mpr ⟨q, h1, Nat.lt_min.mpr ⟨by rw [hsl]; omega, by omega⟩, rfl⟩
  refine ⟨hrs, hrfin, hrfd, htak, hfin, hest, by omega, ?_, ?_, ?_⟩
  · rw [hat, hsl, Nat.add_sub_cancel, ← hpos_mod, ofNat32_add_eq]
  · rw [hat]
    exact List.contains_iff_mem.mpr (hpos_in _ (Nat.max_le.mpr ⟨Nat.le_add_right _ _, hfin_lo⟩)
      (Nat.le_refl _))
  · intro i hi
    rw [hrn, ofNat32_add_eq]
    rcases hcov (nxt + i) (Nat.le_add_right _ _) (by omega) with hin | hlo
    · exact List.mem_append_left _ ((hq0 _).mpr
        ((mem_boardSeqs_iff hb0_win (by omega) (by omega) (by omega)).mpr hin))
    · exact List.mem_append_right _ (hpos_in _ hlo (by omega))

/-- **The receive state after an open-row FIN taken in order**: RCV.NXT moves
past the FIN at `fp`, the FIN is recorded and done, the decision queues
nothing, and the data counted grows by the text taken, `fp - nxt` (the FIN
is not data). -/
theorem receiveArrival_open_fin_taken (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (b0 : Board) (nxt edge : Nat)
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hfin : r.seg.header.flags.fin = true)
    (hpeer : (peerSyn p).isSome = true)
    (hest : established a (p ++ [.received r]) = true)
    (hrs : receiveState a p = some rs)
    (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false)
    (hrfin : rs.fin = none)
    (hb0_win : ∀ seg ∈ b0, nxt ≤ seg.1 ∧ seg.2 ≤ edge)
    (hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0)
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
      inBoard b0 q ∨ max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q)
    (hq1 : r.d.queued = []) :
    ReceiveQueueOk a p r ∧
    receiveState a (p ++ [.received r]) =
      some { next := UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length + 1),
             queued := [],
             fin := some (UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length)),
             finDone := true } ∧
    peerFinSeq a (p ++ [.received r]) =
      some (UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length)) ∧
    rcvdData a (p ++ [.received r]) =
      rcvdData a p + (lifted nxt r.seg.header.seq.toNat + r.seg.data.length - nxt) := by
  have hin := fin_in_order_open a p r rs b0 nxt edge hverd hact hnosyn hfin hpeer hest hrs hrn
    hrfd hrfin hb0_win hq0 hnxt hwnd hnxt_ge hle hspan hdlen hsa hfin_lo hfin_hi hcov
  obtain ⟨⟨n', q', f', d'⟩, hrs', hn', hf', hd', hq'⟩ :=
    TcpLayerTopCloseArriveFinLog.receiveState_fin hin
  dsimp only at hn' hf' hd' hq'
  subst hn' hf' hd' hq'
  generalize lifted nxt r.seg.header.seq.toNat + r.seg.data.length = fp at hrs' hfin_lo hfin_hi ⊢
  have hnext : rs.next + UInt32.ofNat (fp - nxt + 1) = UInt32.ofNat (fp + 1) := by
    rw [hrn, ofNat32_add_eq]; congr 1; omega
  have hfinp : rs.next + UInt32.ofNat (fp - nxt) = UInt32.ofNat fp := by
    rw [hrn, ofNat32_add_eq]; congr 1; omega
  rw [hq1, hnext, hfinp] at hrs'
  refine ⟨?_, hrs', ?_, ?_⟩
  · unfold ReceiveQueueOk
    rw [hq1]
    cases receiveArrival a p (receiveState a p) r with
    | none => rfl
    | some _ => intro y hy; cases hy
  · unfold peerFinSeq; rw [hrs']; rfl
  · unfold rcvdData
    rw [withPrefix_snoc, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [hrs, hrs']
    simp only [hrfd, Bool.not_false, Bool.true_and, ↓reduceIte, hrn,
      ofNat32_sub_toNat (by omega : nxt ≤ fp + 1) (by omega)]
    omega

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
    (hest : established a (p ++ [.received r]) = true)
    (hrs : receiveState a p = some rs)
    (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false)
    (hrfin : rs.fin = none)
    (hb0_win : ∀ seg ∈ b0, nxt ≤ seg.1 ∧ seg.2 ≤ edge)
    (hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0)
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
    intro q lo hi _
    rw [hq0, mem_boardSeqs_iff hb0_win (by omega) lo hi]
  have bytes := TcpLayerTopDataProcRfc.recvOctets_and_acceptedBytes_snoc_process_text a p r rs b0 []
    irs nxt (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge oldByte true
    (fin' := some (UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length)))
    hverd hact hnosyn hpeer hrs hrn hrfd (fun _ => rfl) (fun h => by cases h) beforeFin
    (queue := []) (by simpa using after) (by rintro _ ⟨run, absent, -⟩; cases absent) boardAt
    hnxt hwnd hnxt_ge hle hspan hdlen hsa hfin_lo (Nat.le_of_lt hfin_hi) hcov
    (by rintro q ⟨run, noRun, -⟩; cases noRun)
    (by rintro q ⟨run, noRun, -⟩; cases noRun) hrcvd_eq hprev_held
  exact ⟨bytes.1, bytes.2.1, bytes.2.2.1⟩

/-- **The receive state after an offered FIN not reached** (the arrival of
`receiveQueueOk_open_fin_offered`): RCV.NXT moves to `nxt'` below the FIN at
`fp`, nothing is done, the queue is the decision's, and the FIN stays recorded
exactly when the decision queues its place; the data counted grows by
`nxt' - nxt`. -/
theorem receiveArrival_open_fin_held (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (b0 : Board) (nxt nxt' edge : Nat)
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hfin : r.seg.header.flags.fin = true)
    (hpeer : (peerSyn p).isSome = true)
    (hest : established a (p ++ [.received r]) = true)
    (hrs : receiveState a p = some rs)
    (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false)
    (hrfin : rs.fin = none)
    (hb0_win : ∀ seg ∈ b0, nxt ≤ seg.1 ∧ seg.2 ≤ edge)
    (hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0)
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
    (hnxt'_ge : nxt ≤ nxt')
    (hnxt'_lt : nxt' < lifted nxt r.seg.header.seq.toNat + r.seg.data.length)
    (hcov : ∀ q, nxt ≤ q → q < nxt' →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < lifted nxt r.seg.header.seq.toNat + r.seg.data.length))
    (hstop : ¬ (inBoard b0 nxt' ∨
      (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ nxt' ∧
       nxt' < lifted nxt r.seg.header.seq.toNat + r.seg.data.length))) :
    receiveState a (p ++ [.received r]) =
      some { next := UInt32.ofNat nxt', queued := r.d.queued,
             fin := if r.d.queued.contains
                 (UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length)) then
               some (UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length))
             else none,
             finDone := false } ∧
    rcvdData a (p ++ [.received r]) = rcvdData a p + (nxt' - nxt) := by
  have htak : r.taken = true := by unfold Rx.taken; rw [hverd, hact]; rfl
  have hadd := (receivePositions_open a p r nxt edge hpeer hnosyn hnxt hwnd hnxt_ge hle hspan
    hdlen hsa).2
  have hsl : r.seg.segLen = r.seg.data.length + 1 := by simp [Segment.segLen, hnosyn, hfin]
  have hpos_mod : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat) = r.seg.header.seq :=
    ofNat32_lifted_eq nxt r.seg.header.seq hnxt_ge
  generalize lifted nxt r.seg.header.seq.toNat = pos at hadd hpos_mod hfin_lo hfin_hi hnxt'_lt hcov hstop ⊢
  have hfp : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) =
      UInt32.ofNat (pos + r.seg.data.length) := by
    rw [hsl, Nat.add_sub_cancel, ← hpos_mod, ofNat32_add_eq]
  have hoffers : (r.seg.header.flags.fin &&
      (receivePositions a p r).contains (UInt32.ofNat (pos + r.seg.data.length))) = true := by
    rw [hfin, Bool.true_and]
    exact List.contains_iff_mem.mpr ((hadd _).mpr ⟨pos + r.seg.data.length,
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, hfin_lo⟩,
      Nat.lt_min.mpr ⟨by rw [hsl]; omega, hfin_hi⟩, rfl⟩)
  let qs := (rs.queued ++ receivePositions a p r).filter
    (fun y => le32 rs.next y && le32 y (UInt32.ofNat (pos + r.seg.data.length)))
  have hqs_in : ∀ q, nxt ≤ q → q ≤ pos + r.seg.data.length →
      (inBoard b0 q ∨ max pos nxt ≤ q) → UInt32.ofNat q ∈ qs := by
    intro q h1 h2 hdisj
    simp only [qs, List.mem_filter, List.mem_append, Bool.and_eq_true, hrn]
    refine ⟨?_, le32_ofNat_true h1 (by omega), le32_ofNat_true h2 (by omega)⟩
    rcases hdisj with hin | hlo
    · exact Or.inl ((hq0 _).mpr ((mem_boardSeqs_iff hb0_win (by omega) h1 (by omega)).mpr hin))
    · exact Or.inr ((hadd _).mpr ⟨q, hlo, Nat.lt_min.mpr ⟨by rw [hsl]; omega, by omega⟩, rfl⟩)
  have hstopq : UInt32.ofNat nxt' ∉ qs := by
    intro hin
    simp only [qs, List.mem_filter, List.mem_append, Bool.and_eq_true, hrn] at hin
    obtain ⟨hy0 | hy1, -, -⟩ := hin
    · obtain ⟨q, h1, h2, hinb, heq⟩ := mem_boardSeqs_exists hb0_win ((hq0 _).mp hy0)
      have hmod : nxt' % 4294967296 = q % 4294967296 := by
        have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
      have hqq : nxt' = q := by omega
      subst hqq
      exact hstop (Or.inl hinb)
    · obtain ⟨q, hq1, hq2, heq⟩ := (hadd _).mp hy1
      have hmod : nxt' % 4294967296 = q % 4294967296 := by
        have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
      have hq2' := Nat.lt_min.mp hq2
      rw [hsl] at hq2'
      have hqq : nxt' = q := by omega
      subst hqq
      exact hstop (Or.inr ⟨hq1, hnxt'_lt⟩)
  have hcons := (consumePositions_eq_of_prefix qs nxt nxt' hnxt'_ge (by omega)
    (fun q h1 h2 => hqs_in q h1 (by omega) ((hcov q h1 h2).imp id (fun h => h.1))) hstopq).2
  rw [← hrn] at hcons
  have hnotDone : lt32 (UInt32.ofNat (pos + r.seg.data.length)) (UInt32.ofNat nxt') = false :=
    lt32_ofNat_false_le (Nat.le_of_lt hnxt'_lt) (by omega)
  have hstep : receiveState a (p ++ [.received r]) =
      receiveStep a (receiveState a p) (p, .received r) := by
    unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hrs' : receiveState a (p ++ [.received r]) =
      some { next := UInt32.ofNat nxt', queued := r.d.queued,
             fin := if r.d.queued.contains (UInt32.ofNat (pos + r.seg.data.length)) then
               some (UInt32.ofNat (pos + r.seg.data.length)) else none,
             finDone := false } := by
    rw [hstep, hrs]
    cases hc : r.d.queued.contains (UInt32.ofNat (pos + r.seg.data.length)) with
    | true =>
      have arrived := arrival_fin_kept a p r rs _ _ htak hrfd hfp hoffers hrfin hest hcons
        hnotDone hc
      simp only [receiveStep, arrived, Option.map_some, Option.filter_some, Bool.false_or, hc,
        ↓reduceIte]
    | false =>
      have arrived := arrival_fin_discarded a p r rs _ _ htak hrfd hfp hoffers hrfin hest hcons
        hnotDone hc
      simp only [receiveStep, arrived, Option.map_some, Option.filter_none, Bool.false_eq_true,
        ↓reduceIte]
  refine ⟨hrs', ?_⟩
  unfold rcvdData
  rw [withPrefix_snoc, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hrs, hrs']
  simp only [hrfd, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero,
    hrn, ofNat32_sub_toNat hnxt'_ge (by omega)]

end TcpLayerTopDataProcRfcFin

#print axioms TcpLayerTopDataProcRfcFin.receiveQueueOk_open_fin_offered
#print axioms TcpLayerTopDataProcRfcFin.fin_in_order_open
#print axioms TcpLayerTopDataProcRfcFin.receiveArrival_open_fin_taken
#print axioms TcpLayerTopDataProcRfcFin.recvOctets_and_acceptedBytes_snoc_process_fin_taken
#print axioms TcpLayerTopDataProcRfcFin.receiveArrival_open_fin_held

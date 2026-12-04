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
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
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

theorem peerOctets_length_eq_rcvdData (a : Agreed) (p : List Event) :
    (peerOctets a p).length = rcvdData a p := by
  induction p using List.reverseRecOn with
  | nil =>
    simp [peerOctets, recvOctets, rcvdData, withPrefix, withPrefixAux]
  | append_singleton xs e ih =>
    unfold peerOctets recvOctets rcvdData
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change (recvOctetStep a (recvOctets a xs) (xs, e)).stream.length = rcvdData a xs + _
    cases e with
    | received r =>
      dsimp only [recvOctetStep]
      cases hc : receiveState a (xs ++ [.received r]) with
      | none =>
        simp only [Nat.add_zero]
        cases receiveState a xs <;> exact ih
      | some c =>
        dsimp only
        rw [List.length_append, show (recvOctets a xs).stream.length = rcvdData a xs from ih, Nat.add_zero]
        congr 1
        have hstep : receiveStep a (receiveState a xs) (xs, .received r) = some c := by
          unfold receiveState at hc
          rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
          exact hc
        simp only [receiveStep, Option.map_eq_some_iff] at hstep
        obtain ⟨q, hq_arr, hq_eq⟩ := hstep
        set old := (receiveState a xs).getD
          { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false } with hold_def
        trans ((c.next - old.next).toNat - if (!old.finDone && c.finDone) = true then 1 else 0)
        swap
        · cases hbs : receiveState a xs <;> simp [hold_def, hbs]
        unfold receiveArrival at hq_arr
        by_cases htak : (!r.taken) = true
        · simp only [htak, ↓reduceIte] at hq_arr
          have hq_old : q = old := by cases hbs : receiveState a xs <;> simp [hold_def, hbs] at hq_arr ⊢; exact hq_arr.symm
          have hcn : c.next = old.next := by rw [← hq_eq, hq_old]
          have hsub0 : (c.next - old.next).toNat = 0 := by rw [hcn]; change (old.next.toBitVec - old.next.toBitVec).toNat = 0; simp
          simp only [hsub0, List.range_zero, List.filterMap_nil, List.length_nil, Nat.zero_sub]
        · simp only [htak, Bool.false_eq_true, ↓reduceIte] at hq_arr
          rw [← hold_def] at hq_arr
          by_cases hfd : old.finDone = true
          · simp only [hfd, ↓reduceIte, Option.some.injEq] at hq_arr
            have hcn : c.next = old.next := by rw [← hq_eq, ← hq_arr]
            have hsub0 : (c.next - old.next).toNat = 0 := by rw [hcn]; change (old.next.toBitVec - old.next.toBitVec).toNat = 0; simp
            simp only [hsub0, List.range_zero, List.filterMap_nil, List.length_nil, Nat.zero_sub]
          · simp only [hfd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hq_arr
            set fin_q := if r.seg.header.flags.fin &&
                  (receivePositions a xs r).contains (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)) then
                let newF := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
                match old.fin with
                | some f => some (if lt32 newF f then newF else f)
                | none => some newF
              else old.fin
            set qs := (old.queued ++ receivePositions a xs r).filter fun y =>
              le32 old.next y && (match fin_q with | none => true | some f => le32 y f)
            have hqs_bd : ∀ y ∈ qs, le32 old.next y = true := fun y hy =>
              (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hy).2).1
            have hqs_fin : ∀ y ∈ qs, ∀ f, fin_q = some f → le32 y f = true := fun y hy f hf => by
              have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hy).2).2
              simpa [hf] using h2
            have hc_next : c.next = if (established a (xs ++ [.received r]) ||
                ((peerSyn xs).isSome && (ourFinSeq xs).isSome)) then
                consumePositions qs.length old.next qs else old.next := by
              rw [← hq_eq, ← hq_arr]; rfl
            have hc_fd : c.finDone = fin_q.any (fun f => lt32 f c.next) := by
              rw [hc_next]; rw [← hq_eq, ← hq_arr]; rfl
            let finPosition := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
            let discard := r.seg.header.flags.fin && (receivePositions a xs r).contains finPosition &&
              (fin_q != old.fin) && !c.finDone && !r.d.queued.contains finPosition
            have hc_fin : c.fin =
                (if discard then old.fin.filter (le32 c.next) else fin_q).filter
                  (fun f => c.finDone || r.d.queued.contains f) := by
              simp only [discard, finPosition, hc_fd, hc_next]
              rw [← hq_eq, ← hq_arr]; rfl
            have hd_ex : ∃ d, d ≤ 2147483648 ∧ c.next = old.next + UInt32.ofNat d ∧
                ∀ k, k < d → old.next + UInt32.ofNat k ∈ qs := by
              by_cases hest : (established a (xs ++ [.received r]) ||
                  ((peerSyn xs).isSome && (ourFinSeq xs).isSome)) = true
              · rw [hc_next]; simp only [hest, ↓reduceIte]
                obtain ⟨d, -, hle_d, heq, hall⟩ :=
                  consumePositions_steps qs old.next hqs_bd qs.length old.next 0 (by simp) (Nat.zero_le _)
                exact ⟨d, hle_d, heq, fun k hk => hall k (Nat.zero_le _) hk⟩
              · rw [hc_next]; simp only [hest, Bool.false_eq_true, ↓reduceIte]
                exact ⟨0, Nat.zero_le _, by simp, fun _ hk => by omega⟩
            obtain ⟨d, hd_le, hcn_d, hcov_d⟩ := hd_ex
            have hsub_d : (c.next - old.next).toNat = d := by
              rw [hcn_d, UInt32.toNat_sub, UInt32.toNat_add, ofNat32]
              have ho : old.next.toNat < 4294967296 := old.next.toBitVec.isLt
              simp only [Nat.reducePow]; omega
            rw [hsub_d]
            have hfd_f : old.finDone = false := Bool.eq_false_iff.mpr hfd
            simp only [hfd_f, Bool.not_false, Bool.true_and]
            by_cases hcfd : c.finDone = true
            · simp only [hcfd, ↓reduceIte]
              cases hd0 : d with
              | zero => simp
              | succ d' =>
                subst hd0
                have hfin_some : ∃ f, fin_q = some f ∧ lt32 f c.next = true := by
                  rw [hc_fd] at hcfd
                  cases hfq : fin_q with
                  | none => simp [hfq] at hcfd
                  | some f => simp [hfq] at hcfd; exact ⟨f, rfl, hcfd⟩
                obtain ⟨f, hfq, hflt⟩ := hfin_some
                have hlast_qs : old.next + UInt32.ofNat d' ∈ qs := hcov_d d' (Nat.lt_succ_self d')
                have hle_f : le32 (old.next + UInt32.ofNat d') f = true := hqs_fin _ hlast_qs f hfq
                have hcn_succ : c.next = (old.next + UInt32.ofNat d') + 1 := by
                  rw [hcn_d, UInt32.add_assoc]
                  change old.next + UInt32.ofNat (d' + 1) = old.next + (UInt32.ofNat d' + UInt32.ofNat 1)
                  rw [ofNat32_add_eq]
                rw [hcn_succ] at hflt
                have hfeq : f = old.next + UInt32.ofNat d' := eq_of_le32_of_lt32_succ hle_f hflt
                have hcfin_eq : c.fin = some (old.next + UInt32.ofNat d') := by
                  simp [hc_fin, discard, hfq, hcfd, hfeq]
                apply filterMap_range_drop_one (d' + 1) d' (Nat.lt_succ_self d')
                · simp [hcfin_eq]
                · intro k hk hne
                  have hneq : old.next + UInt32.ofNat d' ≠ old.next + UInt32.ofNat k := by
                    intro heq
                    have hmod : (old.next.toNat + d') % 4294967296 = (old.next.toNat + k) % 4294967296 := by
                      have := congrArg UInt32.toNat heq
                      simpa [UInt32.toNat_add, ofNat32] using this
                    omega
                  have hbeq : (some (old.next + UInt32.ofNat d') == some (old.next + UInt32.ofNat k)) = false :=
                    beq_false_of_ne (fun h => hneq (Option.some.inj h))
                  simp [hcfin_eq, hbeq]
            · simp only [hcfd, ↓reduceIte, Nat.sub_zero]
              apply filterMap_range_all_some d
              intro k hk
              have hne_fin : c.fin ≠ some (old.next + UInt32.ofNat k) := by
                intro heq
                rw [hc_fin] at heq
                obtain ⟨hfq, -⟩ := Option.filter_eq_some_iff.mp heq
                by_cases discarded : discard = true
                · simp only [discarded, Bool.false_eq_true, ↓reduceIte] at hfq
                  have after := (Option.filter_eq_some_iff.mp hfq).2
                  rw [hcn_d, le32_nat, UInt32.toNat_add, UInt32.toNat_add, ofNat32, ofNat32] at after
                  simp only [decide_eq_true_eq] at after
                  have hnext := old.next.toNat_lt
                  omega
                simp only [discarded, Bool.false_eq_true, ↓reduceIte] at hfq
                have hkd : k + 1 = d := by
                  by_contra hne
                  have hlt_k : k + 1 < d := by omega
                  have hmem := hcov_d (k + 1) hlt_k
                  have hle := hqs_fin _ hmem _ hfq
                  have hadd : old.next + UInt32.ofNat (k + 1) = (old.next + UInt32.ofNat k) + 1 := by
                    rw [UInt32.add_assoc]
                    change old.next + UInt32.ofNat (k + 1) = old.next + (UInt32.ofNat k + UInt32.ofNat 1)
                    rw [ofNat32_add_eq]
                  rw [hadd, le32_succ_self_false] at hle; cases hle
                have hcn_succ : c.next = (old.next + UInt32.ofNat k) + 1 := by
                  rw [hcn_d, ← hkd, UInt32.add_assoc]
                  change old.next + UInt32.ofNat (k + 1) = old.next + (UInt32.ofNat k + UInt32.ofNat 1)
                  rw [ofNat32_add_eq]
                have htrue : c.finDone = true := by
                  rw [hc_fd, hfq, hcn_succ]; exact lt32_self_succ _
                exact hcfd htrue
              have hbeq : (c.fin == some (old.next + UInt32.ofNat k)) = false := beq_false_of_ne hne_fin
              simp [hbeq]
    | sent _ =>
      dsimp only [recvOctetStep]
      cases receiveState a (xs ++ [.sent _]) <;> (simp only [Nat.add_zero]; exact ih)
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ =>
      dsimp only [recvOctetStep]
      simp only [Nat.add_zero]
      exact ih

/-! ## Open-row no-FIN `.process` `receiveState` / `recvOctets` / `acceptedBytes` step -/

/-- `receiveArrival` for an open-row segment without SYN whose FIN is not offered
(`FinNotOffered`: no FIN, or its place below RCV.NXT or at or past RCV.EDGE):
the arrival reads as on the segment's text alone. -/
theorem receiveArrival_open_nofin (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (b0 b1 : Board) (nxt nxt' edge : Nat)
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hnoOffer : FinNotOffered r nxt edge)
    (hpeer : (peerSyn p).isSome = true)
    (hest : (established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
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
    (hnxt'_ge : nxt ≤ nxt') (hnxt'_le : nxt' ≤ edge)
    (hcov : ∀ q, nxt ≤ q → q < nxt' →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (hstop : ¬ (inBoard b0 nxt' ∨
      (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ nxt' ∧
       nxt' < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge)))
    (hb1_win : ∀ seg ∈ b1, nxt' ≤ seg.1 ∧ seg.2 ≤ edge)
    (hb1_sub : ∀ q, inBoard b1 q →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (hq1 : r.d.queued = boardSeqs b1) :
    ReceiveQueueOk a p r ∧
    receiveState a (p ++ [.received r]) =
      some { next := UInt32.ofNat nxt', queued := boardSeqs b1, fin := none, finDone := false } ∧
    peerFinSeq a (p ++ [.received r]) = none ∧
    rcvdData a (p ++ [.received r]) = rcvdData a p + (nxt' - nxt) := by
  have htak : r.taken = true := by unfold Rx.taken; rw [hverd, hact]; rfl
  have hoff := offersFin_false_open a p r nxt edge hpeer hnosyn hnoOffer hnxt hwnd hnxt_ge hle
    hspan hdlen hsa
  have hpos_mem := (receivePositions_open_nofin a p r nxt edge hpeer hnosyn hnoOffer hnxt hwnd
    hnxt_ge hle hspan hdlen hsa).2
  generalize lifted nxt r.seg.header.seq.toNat = pos at hpos_mem hcov hstop hb1_sub
  set lo_acc := max pos nxt
  set hi_acc := min (pos + r.seg.data.length) edge
  set qs := (rs.queued ++ receivePositions a p r).filter fun y => le32 rs.next y && true
  have hqs_iff : ∀ y, y ∈ qs ↔
      ∃ q, nxt ≤ q ∧ q < edge ∧ (inBoard b0 q ∨ (lo_acc ≤ q ∧ q < hi_acc)) ∧ y = UInt32.ofNat q := by
    intro y
    simp only [qs, List.mem_filter, List.mem_append, Bool.and_true, hq0, hpos_mem, hrn]
    constructor
    · rintro ⟨hy0 | ⟨q, hq1, hq2, rfl⟩, -⟩
      · obtain ⟨q, h1, h2, hin, rfl⟩ := mem_boardSeqs_exists hb0_win hy0
        exact ⟨q, h1, h2, Or.inl hin, rfl⟩
      · have hq1' := Nat.max_le.mp hq1
        have hq2' := Nat.lt_min.mp hq2
        exact ⟨q, hq1'.2, hq2'.2, Or.inr ⟨hq1, hq2⟩, rfl⟩
    · rintro ⟨q, hq1, hq2, hin | hacc, rfl⟩
      · refine ⟨Or.inl ((mem_boardSeqs_iff hb0_win (by omega) hq1 hq2).mpr hin),
          le32_ofNat_true hq1 (by omega)⟩
      · exact ⟨Or.inr ⟨q, hacc.1, hacc.2, rfl⟩, le32_ofNat_true hq1 (by omega)⟩
  have hqs_cov : ∀ q, nxt ≤ q → q < nxt' → UInt32.ofNat q ∈ qs := fun q hq1 hq2 =>
    (hqs_iff (UInt32.ofNat q)).mpr ⟨q, hq1, by omega, hcov q hq1 hq2, rfl⟩
  have hqs_stop : UInt32.ofNat nxt' ∉ qs := by
    intro hin
    obtain ⟨q, hq1, hq2, hdisj, heq⟩ := (hqs_iff _).mp hin
    have hmod : nxt' % 4294967296 = q % 4294967296 := by
      have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
    have heqq : nxt' = q := by omega
    subst heqq; exact hstop hdisj
  have hcons := (consumePositions_eq_of_prefix qs nxt nxt' hnxt'_ge (by omega) hqs_cov hqs_stop).2
  have harr : receiveArrival a p (some rs) r =
      some { next := UInt32.ofNat nxt', queued := qs.filter (fun y => le32 (UInt32.ofNat nxt') y),
             fin := none, finDone := false } := by
    unfold receiveArrival
    simp only [htak, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
      hrfd, hoff, Bool.false_and, hrfin, hest, Bool.true_or, Option.any_none]
    have hqs_eq : (rs.queued ++ receivePositions a p r).filter (fun y => le32 rs.next y && true) = qs := rfl
    rw [← hrn] at hcons
    rw [hqs_eq, hcons]
  have hrq : ReceiveQueueOk a p r := by
    unfold ReceiveQueueOk
    rw [hrs, harr]
    intro y hy
    rw [hq1] at hy
    obtain ⟨q, hq1_le, hq2_lt, hin1, rfl⟩ := mem_boardSeqs_exists hb1_win hy
    rw [List.mem_filter]
    exact ⟨(hqs_iff _).mpr ⟨q, by omega, hq2_lt, hb1_sub q hin1, rfl⟩,
      le32_ofNat_true hq1_le (by omega)⟩
  have hrs' : receiveState a (p ++ [.received r]) =
      some { next := UInt32.ofNat nxt', queued := boardSeqs b1, fin := none, finDone := false } := by
    unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change receiveStep a (receiveState a p) (p, .received r) = _
    rw [hrs]
    simp only [receiveStep, harr, Option.map_some, hq1, Option.filter_none]
  have hpfin : peerFinSeq a (p ++ [.received r]) = none := by
    unfold peerFinSeq; rw [hrs']; rfl
  have hrcvd : rcvdData a (p ++ [.received r]) = rcvdData a p + (nxt' - nxt) := by
    unfold rcvdData
    rw [withPrefix_snoc, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [hrs, hrs']
    simp only [hrfd, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero,
      hrn, ofNat32_sub_toNat hnxt'_ge (by omega)]
  exact ⟨hrq, hrs', hpfin, hrcvd⟩

def queuedInOrder (rs : ReceiveState) : Prop :=
  ∀ y ∈ rs.queued, le32 rs.next y = true ∧ ∀ f, rs.fin = some f → le32 y f = true

/-- A receive with no new positions whose new receive state is the old one
with a queue holding the same positions preserves the delivered stream and
all held octets. -/
theorem receiveBytes_unchanged_without_positions (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (prior : receiveState a p = some rs)
    (after : receiveState a (p ++ [.received r]) = some { rs with queued := r.d.queued })
    (keepsQueue : ∀ y, y ∈ r.d.queued ↔ y ∈ rs.queued)
    (nothing : receivePositions a p r = []) :
    recvOctets a (p ++ [.received r]) = recvOctets a p ∧
    acceptedBytes a (p ++ [.received r]) = acceptedBytes a p := by
  have noAdvance : (rs.next - rs.next).toNat = 0 := by
    change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0
    simp
  constructor
  · unfold recvOctets
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change recvOctetStep a (recvOctets a p) (p, .received r) = recvOctets a p
    simp only [recvOctetStep, after, prior, Option.getD_some, nothing, List.filterMap_nil,
      ite_self, noAdvance, List.range_zero, List.append_nil]
    cases bytes : recvOctets a p with
    | mk held stream =>
      simp only [RecvOctets.mk.injEq, and_true]
      exact List.filter_eq_self.mpr fun h member =>
        List.contains_iff_mem.mpr ((keepsQueue h.1).mpr (List.contains_iff_mem.mp
          (recvOctets_held_subset_queued a p rs prior h (by rwa [bytes]))))
  · unfold acceptedBytes
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [after, prior, nothing, noAdvance]

#print axioms receiveBytes_unchanged_without_positions

/-- A segment that fills the gap to an already queued FIN consumes the FIN
once. Its sequence position advances RCV.NXT without adding a stream byte. -/
theorem receiveState_open_joins_kept_fin (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (nxt finish : Nat)
    (taken : r.taken = true)
    (finPast : r.seg.header.flags.fin = true →
      lt32 (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)) (UInt32.ofNat finish) = false)
    (establishedAfter : (established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (before : receiveState a p = some rs) (next : rs.next = UInt32.ofNat nxt)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat finish))
    (ahead : nxt ≤ finish) (span : finish + 1 - nxt < 2147483648)
    (covered : ∀ q, nxt ≤ q → q < finish →
      UInt32.ofNat q ∈ rs.queued ∨ UInt32.ofNat q ∈ receivePositions a p r)
    (empty : r.d.queued = []) :
    ReceiveQueueOk a p r ∧
    receiveState a (p ++ [.received r]) =
      some {
        next := UInt32.ofNat (finish + 1), queued := [],
        fin := some (UInt32.ofNat finish), finDone := true } ∧
    peerFinSeq a (p ++ [.received r]) = some (UInt32.ofNat finish) ∧
    rcvdData a (p ++ [.received r]) = rcvdData a p + (finish - nxt) := by
  have markerQueued : UInt32.ofNat finish ∈ rs.queued := by
    rcases receiveState_fin_contained a p rs before _ marker with done | held
    · rw [pending] at done
      cases done
    · exact List.contains_iff_mem.mp held
  let qs := (rs.queued ++ receivePositions a p r).filter
    (fun y => le32 rs.next y && le32 y (UInt32.ofNat finish))
  have allBefore : ∀ q, nxt ≤ q → q < finish + 1 → UInt32.ofNat q ∈ qs := by
    intro q lower upper
    simp only [qs, List.mem_filter, Bool.and_eq_true, next]
    refine ⟨?_, le32_ofNat_true lower (by omega), le32_ofNat_true (by omega) (by omega)⟩
    rw [List.mem_append]
    by_cases atFin : q = finish
    · subst q
      exact Or.inl markerQueued
    · exact covered q lower (by omega)
  have stops : UInt32.ofNat (finish + 1) ∉ qs := by
    intro after
    have serial := (List.mem_filter.mp after).2
    have backward : le32 (UInt32.ofNat (finish + 1)) (UInt32.ofNat finish) = false :=
      le32_ofNat_false (by omega) (by omega)
    simp only [backward, Bool.and_false] at serial
    cases serial
  have consumed := (consumePositions_eq_of_prefix qs nxt (finish + 1) (by omega) span allBefore stops).2
  rw [← next] at consumed
  have done : lt32 (UInt32.ofNat finish) (UInt32.ofNat (finish + 1)) = true := by
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    have diff := ofNat32_sub_toNat (a := finish) (b := finish + 1) (by omega) (by omega)
    simp only [TcpProtoSpec.Before.lt32, diff, Nat.add_sub_cancel_left]
    decide
  have arrived : receiveArrival a p (some rs) r =
      some {
        next := UInt32.ofNat (finish + 1)
        queued := qs.filter fun y => le32 (UInt32.ofNat (finish + 1)) y
        fin := some (UInt32.ofNat finish)
        finDone := true } := by
    have positions : (rs.queued ++ receivePositions a p r).filter
        (fun y => le32 rs.next y && le32 y (UInt32.ofNat finish)) = qs := rfl
    unfold receiveArrival
    cases hf : r.seg.header.flags.fin
    · simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
        pending, hf, Bool.false_and, marker, positions, establishedAfter, Bool.true_or, consumed,
        Option.any_some, done]
    · simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
        pending, hf, Bool.true_and, marker, finPast hf, ite_self, positions, establishedAfter,
        Bool.true_or, consumed, Option.any_some, done, bne_self_eq_false, Bool.and_false,
        Bool.false_and]
  have after : receiveState a (p ++ [.received r]) =
      some {
        next := UInt32.ofNat (finish + 1), queued := [],
        fin := some (UInt32.ofNat finish), finDone := true } := by
    unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change receiveStep a (receiveState a p) (p, .received r) = _
    rw [before]
    simp only [receiveStep, arrived, Option.map_some, empty, Bool.true_or, Option.filter_some, ↓reduceIte]
  refine ⟨?_, after, ?_, ?_⟩
  · unfold ReceiveQueueOk
    rw [before, arrived, empty]
    simp
  · unfold peerFinSeq
    rw [after]
    rfl
  · unfold rcvdData
    rw [withPrefix_snoc, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, before, after]
    simp only [pending, Bool.not_false, Bool.true_and, ↓reduceIte,
      next, ofNat32_sub_toNat (show nxt ≤ finish + 1 by omega) (by omega : finish + 1 - nxt < 4294967296)]
    omega

/-- Advancing a contiguous receive prefix that stops short of the
pending FIN accounts for those bytes while keeping the FIN in the queue. -/
theorem receiveState_open_advances_before_pending_fin
    (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (nxt joined finish : Nat)
    (taken : r.taken = true) (noFin : r.seg.header.flags.fin = false)
    (establishedAfter : (established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (before : receiveState a p = some rs) (next : rs.next = UInt32.ofNat nxt)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat finish))
    (progress : nxt ≤ joined) (stillAhead : joined < finish)
    (span : finish - nxt < 2147483648)
    (covered : ∀ q, nxt ≤ q → q < joined →
      UInt32.ofNat q ∈ rs.queued ∨ UInt32.ofNat q ∈ receivePositions a p r)
    (gap : UInt32.ofNat joined ∉ rs.queued ∧ UInt32.ofNat joined ∉ receivePositions a p r)
    (keepsFin : UInt32.ofNat finish ∈ r.d.queued)
    (keepsEligible : ∀ y ∈ r.d.queued,
      (y ∈ rs.queued ∨ y ∈ receivePositions a p r) ∧
      le32 rs.next y = true ∧ le32 y (UInt32.ofNat finish) = true ∧
      le32 (UInt32.ofNat joined) y = true) :
    ReceiveQueueOk a p r ∧
    receiveState a (p ++ [.received r]) =
      some {
        next := UInt32.ofNat joined
        queued := r.d.queued
        fin := some (UInt32.ofNat finish)
        finDone := false } ∧
    peerFinSeq a (p ++ [.received r]) = none ∧
    rcvdData a (p ++ [.received r]) = rcvdData a p + (joined - nxt) := by
  let qs := (rs.queued ++ receivePositions a p r).filter
    (fun y => le32 rs.next y && le32 y (UInt32.ofNat finish))
  have allBefore : ∀ q, nxt ≤ q → q < joined → UInt32.ofNat q ∈ qs := by
    intro q lower upper
    simp only [qs, List.mem_filter, List.mem_append, Bool.and_eq_true, next]
    exact ⟨covered q lower upper, le32_ofNat_true lower (by omega),
      le32_ofNat_true (by omega) (by omega)⟩
  have stops : UInt32.ofNat joined ∉ qs := by
    intro member
    rcases List.mem_append.mp (List.mem_filter.mp member).1 with held | added
    · exact gap.1 held
    · exact gap.2 added
  have consumed := (consumePositions_eq_of_prefix qs nxt joined progress (by omega) allBefore stops).2
  rw [← next] at consumed
  have notDone : lt32 (UInt32.ofNat finish) (UInt32.ofNat joined) = false := by
    have reverse : le32 (UInt32.ofNat finish) (UInt32.ofNat joined) = false :=
      le32_ofNat_false stillAhead (by omega)
    apply Bool.eq_false_of_not_eq_true
    intro done
    simp [le32, done] at reverse
  have arrived : receiveArrival a p (some rs) r =
      some {
        next := UInt32.ofNat joined
        queued := qs.filter (le32 (UInt32.ofNat joined))
        fin := some (UInt32.ofNat finish)
        finDone := false } := by
    have positions : (rs.queued ++ receivePositions a p r).filter
        (fun y => le32 rs.next y && le32 y (UInt32.ofNat finish)) = qs := rfl
    unfold receiveArrival
    simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
      pending, noFin, Bool.false_and, marker, positions, establishedAfter, Bool.true_or, consumed, Option.any_some, notDone]
  have after : receiveState a (p ++ [.received r]) =
      some {
        next := UInt32.ofNat joined
        queued := r.d.queued
        fin := some (UInt32.ofNat finish)
        finDone := false } := by
    have held : r.d.queued.contains (UInt32.ofNat finish) = true := List.contains_iff_mem.mpr keepsFin
    unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change receiveStep a (receiveState a p) (p, .received r) = _
    rw [before]
    simp only [receiveStep, arrived, Option.map_some, Bool.false_or, Option.filter_some, held, ↓reduceIte]
  refine ⟨?_, after, ?_, ?_⟩
  · unfold ReceiveQueueOk
    rw [before, arrived]
    intro y member
    obtain ⟨origin, first, last, retained⟩ := keepsEligible y member
    simp only [qs, List.mem_filter, List.mem_append, Bool.and_eq_true]
    exact ⟨⟨origin, first, last⟩, retained⟩
  · unfold peerFinSeq
    rw [after]
    rfl
  · unfold rcvdData
    rw [withPrefix_snoc, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, before, after]
    simp only [pending, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      next, ofNat32_sub_toNat progress (by omega : joined - nxt < 4294967296), Nat.sub_zero]

#print axioms receiveState_open_advances_before_pending_fin

#print axioms receiveState_open_joins_kept_fin
theorem list_lookup_filter_of_pred {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (P : α → Bool) (k : α) (hP : P k = true) :
    (l.filter (fun h => P h.1)).lookup k = l.lookup k := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.filter_cons]
    by_cases hk : k == a
    · have heq : k = a := beq_iff_eq.mp hk
      have hp : P a = true := heq ▸ hP
      simp only [hp, ↓reduceIte, List.lookup_cons, hk]
    · have hkf : (k == a) = false := Bool.eq_false_iff.mpr hk
      cases hp : P a <;> simp only [↓reduceIte, Bool.false_eq_true, List.lookup_cons, hkf, ih]

theorem list_lookup_none_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (k : α) (h : ∀ x ∈ l, x.1 ≠ k) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have hne : (k == a) = false := beq_false_of_ne (Ne.symm (h (a, b) (List.mem_cons_self ..)))
    simp only [List.lookup_cons, hne]
    exact ih (fun x hx => h x (List.mem_cons_of_mem (a, b) hx))

theorem list_lookup_of_mem_of_nodup {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (k : α) (v : β)
    (hnd : (l.map Prod.fst).Nodup) (hmem : (k, v) ∈ l) :
    l.lookup k = some v := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      simp
    · have hne : k ≠ a := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
      have hbf : (k == a) = false := beq_false_of_ne hne
      simp only [List.lookup_cons, hbf]
      exact ih hnd.2 htl

private theorem filterMap_some_eq_map {α β : Type} (l : List α) (f : α → β) :
    l.filterMap (fun x => some (f x)) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filterMap_cons, List.map_cons, ih]

theorem boardSeqs_mem_of_inBoard {board : Board} {q : Nat}
    (covered : inBoard board q) : UInt32.ofNat q ∈ boardSeqs board := by
  obtain ⟨run, member, lower, upper⟩ := covered
  simp only [boardSeqs, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨run, member, q - run.1, by omega, by congr 1; omega⟩

theorem receiveTextLookupPrefix
    (start stop : Nat) (completed : Bool) (fin : Option UInt32) (get : UInt32 → Option UInt8)
    (ordered : start ≤ stop) (span : stop - start < 2147483648)
    (clear : ∀ q, start ≤ q → q < stop → fin ≠ some (UInt32.ofNat q))
    (done : completed = true → fin = some (UInt32.ofNat stop)) :
    let next := UInt32.ofNat (stop + if completed then 1 else 0)
    ((List.range (next - UInt32.ofNat start).toNat).filterMap fun k =>
      let pos := UInt32.ofNat start + UInt32.ofNat k
      if fin == some pos then none else some (get pos)) =
      (List.range (stop - start)).map (fun k => get (UInt32.ofNat (start + k))) := by
  let scan (k : Nat) := if fin == some (UInt32.ofNat start + UInt32.ofNat k) then none
    else some (get (UInt32.ofNat start + UInt32.ofNat k))
  have prefixLookup : (List.range (stop - start)).filterMap scan =
      (List.range (stop - start)).map (fun k => get (UInt32.ofNat (start + k))) := by
    rw [← filterMap_some_eq_map]
    apply List.filterMap_congr
    intro k member
    unfold scan
    rw [ofNat32_add_eq]
    have range := List.mem_range.mp member
    have before := clear (start + k) (by omega) (by omega)
    simp only [beq_false_of_ne before, Bool.false_eq_true, ↓reduceIte]
  change (List.range ((UInt32.ofNat (stop + if completed then 1 else 0)) -
    UInt32.ofNat start).toNat).filterMap scan = _
  cases mode : completed
  · simp only [mode, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      ofNat32_sub_toNat ordered (by omega)]
    exact prefixLookup
  · simp only [mode, ↓reduceIte]
    have upper : start ≤ stop + 1 := by omega
    have full : stop + 1 - start = (stop - start) + 1 := by omega
    rw [ofNat32_sub_toNat upper (by omega), full, List.range_succ, List.filterMap_append,
      prefixLookup]
    have atFin : UInt32.ofNat start + UInt32.ofNat (stop - start) = UInt32.ofNat stop := by
      rw [ofNat32_add_eq, Nat.add_sub_cancel' ordered]
    simp [scan, atFin, done mode]

/-! ## Urgent pointer RFC bridge (`rxUrgentOffset`, `rcvUpOffset`) -/

theorem rxUrgentOffset_open (a : Agreed) (p : List Event) (r : Rx) (irs nxt : Nat)
    (hne_synsent : phase a p ≠ .synSent)
    (hnxt : r.d.rcvNxt = UInt32.ofNat nxt)
    (hrcvd_eq : nxt = irs + 1 + rcvdData a p) :
    rxUrgentOffset a p r =
      if r.seg.header.flags.urg then
        let u := r.seg.header.seq + UInt32.ofNat r.seg.header.urgent.toNat
        some (lifted nxt u.toNat - (irs + 1))
      else none := by
  unfold rxUrgentOffset rxUrgent
  have hph : (phase a p == .synSent) = false := beq_false_of_ne hne_synsent
  cases hurg : r.seg.header.flags.urg with
  | false => simp
  | true =>
    simp only [↓reduceIte, hph, Bool.false_eq_true, hnxt]
    set u := r.seg.header.seq + UInt32.ofNat r.seg.header.urgent.toNat
    have hu : u.toNat < 4294967296 := u.toBitVec.isLt
    unfold lifted TcpLayerAcceptable.dist
    rw [le32_nat, ofNat32]
    set d := (u.toNat + 4294967296 - nxt % 4294967296) % 4294967296
    have hd_lt : d < 4294967296 := Nat.mod_lt _ (by omega)
    by_cases hd : d < 2147483648
    · have hle_t : decide (d < 2147483648) = true := decide_eq_true hd
      have hsub : (u - UInt32.ofNat nxt).toNat = d := by
        dsimp only [d]
        rw [UInt32.toNat_sub, ofNat32]; simp only [Nat.reducePow]
        have hnm : nxt % 4294967296 < 4294967296 := Nat.mod_lt _ (by omega)
        congr 1; omega
      rw [hle_t, hsub]
      simp only [↓reduceIte]
      simp only [hd, ↓reduceIte]
      apply congrArg some
      clear_value d
      rw [hrcvd_eq]
      omega
    · have hle_f : decide (d < 2147483648) = false := decide_eq_false hd
      have hsub : (UInt32.ofNat nxt - u).toNat = 4294967296 - d := by
        dsimp only [d]
        rw [UInt32.toNat_sub, ofNat32]; simp only [Nat.reducePow]
        have hnm : nxt % 4294967296 < 4294967296 := Nat.mod_lt _ (by omega)
        have hge2g : 2147483648 ≤ (u.toNat + 4294967296 - nxt % 4294967296) % 4294967296 := by
          dsimp only [d] at hd; omega
        set m := nxt % 4294967296
        clear_value m
        by_cases hlt : u.toNat < m
        · have h1 : (u.toNat + 4294967296 - m) % 4294967296 = u.toNat + 4294967296 - m := Nat.mod_eq_of_lt (by omega)
          have h2 : (4294967296 - u.toNat + m) % 4294967296 = m - u.toNat := by
            rw [show 4294967296 - u.toNat + m = 4294967296 + (m - u.toNat) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2]; omega
        · have h1 : (u.toNat + 4294967296 - m) % 4294967296 = u.toNat - m := by
            rw [show u.toNat + 4294967296 - m = 4294967296 + (u.toNat - m) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have h2 : (4294967296 - u.toNat + m) % 4294967296 = 4294967296 - (u.toNat - m) := by
            rw [show 4294967296 - u.toNat + m = 4294967296 - (u.toNat - m) by omega, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2]
      rw [hle_f, hsub]
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hd, ↓reduceIte]
      apply congrArg some
      clear_value d
      rw [hrcvd_eq]
      omega

theorem rcvUpOffset_snoc_process_open (a : Agreed) (p : List Event) (r : Rx)
    (hact : r.d.action = .process)
    (hest : phase a (p ++ [.received r]) = .synchronized)
    (hnofin : (peerFinSeq a p).isNone = true) :
    rcvUpOffset a (p ++ [.received r]) =
      match rxUrgentOffset a p r, rcvUpOffset a p with
      | some u, none => some u
      | some u, some v => some (max v u)
      | none, up => up := by
  conv => lhs; unfold rcvUpOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [hact, beq_self_eq_true, hest, hnofin, Bool.and_self, ↓reduceIte]
  change (match rxUrgentOffset a p r, rcvUpOffset a p with
    | some u, none => some u
    | some u, some v => some (max v u)
    | none, _ => rcvUpOffset a p) = _
  cases rxUrgentOffset a p r <;> cases rcvUpOffset a p <;> rfl

#print axioms peerOctets_length_eq_rcvdData
#print axioms receiveArrival_open_nofin
#print axioms rxUrgentOffset_open
#print axioms rcvUpOffset_snoc_process_open

end TcpLayerTopDataProcRfc

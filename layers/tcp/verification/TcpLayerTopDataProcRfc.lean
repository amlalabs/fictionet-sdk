import TcpLayerTopDataProcPos

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataRunsMem
open TcpLayerTopDataArriveRfcCore TcpLayerTopDataUserHelpers TcpLayerTopDataProcPos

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

private def acceptedBytesAcc (a : Agreed) (p : List Event) : Nat × List (Nat × UInt8) :=
  (withPrefix p).foldl (fun (acc : Nat × List (Nat × UInt8)) pe =>
    match pe.2 with
    | .received r =>
      let base := acc.1
      let stBefore := receiveState a pe.1
      let stAfter := receiveState a (pe.1 ++ [pe.2])
      let adv := match stBefore, stAfter with
        | some b, some c => (c.next - b.next).toNat - (if !b.finDone && c.finDone then 1 else 0)
        | none, some c => (c.next - (r.seg.header.seq + 1)).toNat - (if c.finDone then 1 else 0)
        | _, none => 0
      let added :=
        if !r.taken then []
        else
          let oldNext := match stBefore with
            | some b => b.next
            | none => r.seg.header.seq + 1
          let finDone := match stBefore with
            | some b => b.finDone
            | none => false
          if finDone then []
          else
            let pos := receivePositions a pe.1 r
            let finBound := match stAfter.bind (·.fin) with
              | some f => some f
              | none => stBefore.bind (·.fin)
            (List.range r.seg.data.length).filterMap fun j =>
              let y := r.seg.firstDataSeq + UInt32.ofNat j
              if pos.contains y && le32 oldNext y &&
                  (match finBound with | none => true | some f => lt32 y f) then
                some (base + (y - oldNext).toNat, r.seg.data.getD j 0)
              else none
      (base + adv, acc.2 ++ added)
    | _ => acc) (0, [])

theorem acceptedBytes_fst_eq_rcvdData (a : Agreed) (p : List Event) :
    (acceptedBytesAcc a p).1 = rcvdData a p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    unfold acceptedBytesAcc rcvdData
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    cases e with
    | received r =>
      dsimp only
      change (acceptedBytesAcc a xs).1 + _ = rcvdData a xs + (_ + 0)
      rw [ih, Nat.add_zero]
      cases receiveState a xs <;> cases receiveState a (xs ++ [.received r]) <;> rfl
    | sent _ | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ =>
      dsimp only
      change (acceptedBytesAcc a xs).1 = rcvdData a xs + (0 + 0)
      rw [ih, Nat.add_zero]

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

private theorem lt32_ofNat_false_le {a b : Nat} (hab : b ≤ a) (hd : a - b < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = false := by
  rw [lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_false_iff_not, not_and, Nat.not_lt]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- **`receiveArrival` for a segment whose FIN is offered but not reached.**
An open-row segment without SYN carries a FIN whose place `fp` (the octet after
its text, RFC 9293 section 3.9) is in `[RCV.NXT, RCV.EDGE)`, and RCV.NXT moves
only to `nxt' < fp`, over the octets held or brought in order (`hcov`,
`hstop`, as in `receiveArrival_open_nofin`). The eighth check (RFC 9293 section
3.10.7.4) takes a FIN only in order, so the FIN stays out of order:

* kept when the decision queues its place: the queue is cut at the FIN (no
  octet past the end of the stream) and the FIN is the one retained;
* discarded otherwise: the queue is the text's (RFC 2018 section 8) and no FIN
  is retained. -/
theorem receiveArrival_open_fin_offered (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (b0 : Board) (nxt nxt' edge : Nat)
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
    let fp := lifted nxt r.seg.header.seq.toNat + r.seg.data.length
    let lo := max (lifted nxt r.seg.header.seq.toNat) nxt
    ∃ out, receiveArrival a p (receiveState a p) r = some out ∧
      out.next = UInt32.ofNat nxt' ∧ out.finDone = false ∧
      (UInt32.ofNat fp ∈ r.d.queued →
        out.fin = some (UInt32.ofNat fp) ∧
        ∀ y, y ∈ out.queued ↔
          ∃ q, nxt' ≤ q ∧ q ≤ fp ∧ (inBoard b0 q ∨ lo ≤ q) ∧ y = UInt32.ofNat q) ∧
      (UInt32.ofNat fp ∉ r.d.queued →
        out.fin = none ∧
        ∀ y, y ∈ out.queued ↔
          ∃ q, nxt' ≤ q ∧ q < edge ∧ (inBoard b0 q ∨ (lo ≤ q ∧ q < fp)) ∧ y = UInt32.ofNat q) := by
  dsimp only
  have htak : r.taken = true := by unfold Rx.taken; rw [hverd, hact]; rfl
  have hadd := (receivePositions_open a p r nxt edge hpeer hnosyn hnxt hwnd hnxt_ge hle hspan
    hdlen hsa).2
  have hsl : r.seg.segLen = r.seg.data.length + 1 := by simp [Segment.segLen, hnosyn, hfin]
  have hpos_mod : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat) = r.seg.header.seq :=
    ofNat32_lifted_eq nxt r.seg.header.seq hnxt_ge
  have hpos_bd := lifted_bounds nxt r.seg.header.seq.toNat hnxt_ge r.seg.header.seq.toBitVec.isLt
  generalize lifted nxt r.seg.header.seq.toNat = pos at hadd hpos_mod hpos_bd hfin_lo hfin_hi hnxt'_lt hcov hstop ⊢
  have hfp : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) =
      UInt32.ofNat (pos + r.seg.data.length) := by
    rw [hsl, Nat.add_sub_cancel, ← hpos_mod, ofNat32_add_eq]
  rw [hrs]
  unfold receiveArrival
  simp only [htak, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some, hrfd]
  -- `receiveArrival`'s local definitions, on the old state `rs`.
  let fpos : UInt32 := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
  let added := receivePositions a p r
  let offers := r.seg.header.flags.fin && added.contains fpos
  let cand : Option UInt32 := if offers then
      (match rs.fin with
       | some f => some (if lt32 fpos f then fpos else f)
       | none => some fpos)
    else rs.fin
  let elig := fun (fin : Option UInt32) (positions : List UInt32) =>
    (rs.queued ++ positions).filter fun y =>
      le32 rs.next y && (match fin with | none => true | some f => le32 y f)
  let qs := elig cand added
  let ready := established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)
  let next := if ready then consumePositions qs.length rs.next qs else rs.next
  let finDone := cand.any (fun f => lt32 f next)
  let discard := offers && (cand != rs.fin) && !finDone && !r.d.queued.contains fpos
  let queue := if discard then (elig rs.fin (added.filter (· != fpos))).filter (le32 next)
    else qs.filter (le32 next)
  let finOut := if discard then rs.fin.filter (le32 next) else cand
  change ∃ out, some ({ next := next, queued := queue, fin := finOut, finDone := finDone } :
    ReceiveState) = some out ∧ _
  have hfpos : fpos = UInt32.ofNat (pos + r.seg.data.length) := hfp
  -- The FIN is offered: its place is one of the segment's positions.
  have hoffers : offers = true := by
    show (r.seg.header.flags.fin && (receivePositions a p r).contains fpos) = true
    rw [hfin, Bool.true_and, hfpos]
    exact List.contains_iff_mem.mpr ((hadd _).mpr ⟨pos + r.seg.data.length,
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, hfin_lo⟩,
      Nat.lt_min.mpr ⟨by rw [hsl]; omega, hfin_hi⟩, rfl⟩)
  have hcand : cand = some (UInt32.ofNat (pos + r.seg.data.length)) := by
    have h1 : cand = (match rs.fin with
        | some f => some (if lt32 fpos f then fpos else f)
        | none => some fpos) := ite_eq_left hoffers
    rw [h1, hrfin]
    exact congrArg some hfpos
  -- The positions eligible with the FIN: held or brought, from RCV.NXT up to the FIN.
  have hqs : ∀ y, y ∈ qs ↔ ∃ q, nxt ≤ q ∧ q ≤ pos + r.seg.data.length ∧
      (inBoard b0 q ∨ max pos nxt ≤ q) ∧ y = UInt32.ofNat q := by
    intro y
    have e : qs = (rs.queued ++ receivePositions a p r).filter (fun y =>
        le32 rs.next y && le32 y (UInt32.ofNat (pos + r.seg.data.length))) := by
      show (rs.queued ++ receivePositions a p r).filter (fun y =>
        le32 rs.next y && (match (generalizing := false) cand with | none => true | some f => le32 y f)) = _
      simp only [hcand]
    rw [e]
    simp only [List.mem_filter, List.mem_append, hq0, hadd, hrn, Bool.and_eq_true]
    constructor
    · rintro ⟨hy0 | ⟨q, hq1, hq2, rfl⟩, -, hle2⟩
      · obtain ⟨q, h1, h2, hin, rfl⟩ := mem_boardSeqs_exists hb0_win hy0
        refine ⟨q, h1, ?_, Or.inl hin, rfl⟩
        by_contra hgt
        have hf := le32_ofNat_false (a := q) (b := pos + r.seg.data.length) (by omega) (by omega)
        rw [hf] at hle2; cases hle2
      · have hq1' := Nat.max_le.mp hq1
        have hq2' := Nat.lt_min.mp hq2
        rw [hsl] at hq2'
        exact ⟨q, hq1'.2, by omega, Or.inr hq1, rfl⟩
    · rintro ⟨q, h1, h2, hin | hlo, rfl⟩
      · exact ⟨Or.inl ((mem_boardSeqs_iff hb0_win (by omega) h1 (by omega)).mpr hin),
          le32_ofNat_true h1 (by omega), le32_ofNat_true h2 (by omega)⟩
      · exact ⟨Or.inr ⟨q, hlo, Nat.lt_min.mpr ⟨by rw [hsl]; omega, by omega⟩, rfl⟩,
          le32_ofNat_true h1 (by omega), le32_ofNat_true h2 (by omega)⟩
  -- RCV.NXT moves to `nxt'`: every position before it is eligible, `nxt'` is not.
  have hcons := (consumePositions_eq_of_prefix qs nxt nxt' hnxt'_ge (by omega)
    (fun q h1 h2 => (hqs _).mpr ⟨q, h1, by omega, (hcov q h1 h2).imp id (fun h => h.1), rfl⟩)
    (by
      intro hin
      obtain ⟨q, h1, h2, hdisj, heq⟩ := (hqs _).mp hin
      have hmod : nxt' % 4294967296 = q % 4294967296 := by
        have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
      have hqq : nxt' = q := by omega
      subst hqq
      exact hstop (hdisj.imp id (fun h => ⟨h, hnxt'_lt⟩)))).2
  have hready : ready = true := by
    show (established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true
    rw [hest, Bool.true_or]
  have hnext : next = UInt32.ofNat nxt' := by
    show (if ready then consumePositions qs.length rs.next qs else rs.next) = _
    rw [hready, ite_eq_left rfl, hrn]
    exact hcons
  have hfd : finDone = false := by
    show cand.any (fun f => lt32 f next) = false
    rw [hcand, hnext]
    exact lt32_ofNat_false_le (Nat.le_of_lt hnxt'_lt) (by omega)
  have hdisc : discard = !r.d.queued.contains fpos := by
    show (offers && (cand != rs.fin) && !finDone && !r.d.queued.contains fpos) = _
    rw [hoffers, hcand, hrfin, hfd]
    rfl
  refine ⟨_, rfl, hnext, hfd, ?_, ?_⟩
  · -- the FIN's place queued: kept, the queue cut at it
    intro hin
    have hc : r.d.queued.contains fpos = true := by
      rw [hfpos]; exact List.contains_iff_mem.mpr hin
    have hd : discard = false := by rw [hdisc, hc]; rfl
    refine ⟨?_, ?_⟩
    · show (if discard then rs.fin.filter (le32 next) else cand) = _
      rw [hd, ite_eq_right Bool.false_ne_true, hcand]
    · intro y
      show y ∈ (if discard then (elig rs.fin (added.filter (· != fpos))).filter (le32 next)
        else qs.filter (le32 next)) ↔ _
      rw [hd, ite_eq_right Bool.false_ne_true, hnext, List.mem_filter, hqs]
      constructor
      · rintro ⟨⟨q, h1, h2, hdisj, rfl⟩, hle1⟩
        refine ⟨q, ?_, h2, hdisj, rfl⟩
        by_contra hlt
        have hf := le32_ofNat_false (a := nxt') (b := q) (by omega) (by omega)
        rw [hf] at hle1; cases hle1
      · rintro ⟨q, h1, h2, hdisj, rfl⟩
        exact ⟨⟨q, by omega, h2, hdisj, rfl⟩, le32_ofNat_true h1 (by omega)⟩
  · -- the FIN's place not queued: discarded, the queue the text's
    intro hnin
    have hc : r.d.queued.contains fpos = false := by
      rw [hfpos]
      cases h : r.d.queued.contains (UInt32.ofNat (pos + r.seg.data.length)) with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp h) hnin
    have hd : discard = true := by rw [hdisc, hc]; rfl
    have hmemD : ∀ y, y ∈ elig rs.fin (added.filter (· != fpos)) ↔
        ∃ q, nxt ≤ q ∧ q < edge ∧ (inBoard b0 q ∨ (max pos nxt ≤ q ∧ q < pos + r.seg.data.length)) ∧
          y = UInt32.ofNat q := by
      intro y
      have e : elig rs.fin (added.filter (· != fpos)) =
          (rs.queued ++ (receivePositions a p r).filter (· != fpos)).filter
            (fun y => le32 rs.next y && true) := by
        show (rs.queued ++ (receivePositions a p r).filter (· != fpos)).filter (fun y =>
          le32 rs.next y && (match rs.fin with | none => true | some f => le32 y f)) = _
        simp only [hrfin]
      rw [e]
      simp only [List.mem_filter, List.mem_append, hq0, hadd, hrn, Bool.and_true, bne_iff_ne,
        ne_eq, hfpos]
      constructor
      · rintro ⟨hy0 | ⟨⟨q, hq1, hq2, rfl⟩, hne⟩, -⟩
        · obtain ⟨q, h1, h2, hin, rfl⟩ := mem_boardSeqs_exists hb0_win hy0
          exact ⟨q, h1, h2, Or.inl hin, rfl⟩
        · have hq1' := Nat.max_le.mp hq1
          have hq2' := Nat.lt_min.mp hq2
          rw [hsl] at hq2'
          have hlt : q < pos + r.seg.data.length := by
            rcases Nat.lt_or_ge q (pos + r.seg.data.length) with h | h
            · exact h
            · exact absurd (by rw [show q = pos + r.seg.data.length by omega]) hne
          exact ⟨q, hq1'.2, hq2'.2, Or.inr ⟨hq1, hlt⟩, rfl⟩
      · rintro ⟨q, h1, h2, hin | ⟨hlo, hlt⟩, rfl⟩
        · exact ⟨Or.inl ((mem_boardSeqs_iff hb0_win (by omega) h1 h2).mpr hin),
            le32_ofNat_true h1 (by omega)⟩
        · refine ⟨Or.inr ⟨⟨q, hlo, Nat.lt_min.mpr ⟨by rw [hsl]; omega, h2⟩, rfl⟩, ?_⟩,
            le32_ofNat_true h1 (by omega)⟩
          intro heq
          have hmod : q % 4294967296 = (pos + r.seg.data.length) % 4294967296 := by
            have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
          omega
    refine ⟨?_, ?_⟩
    · show (if discard then rs.fin.filter (le32 next) else cand) = none
      rw [hd, ite_eq_left rfl, hrfin]
      rfl
    · intro y
      show y ∈ (if discard then (elig rs.fin (added.filter (· != fpos))).filter (le32 next)
        else qs.filter (le32 next)) ↔ _
      rw [hd, ite_eq_left rfl, hnext, List.mem_filter, hmemD]
      constructor
      · rintro ⟨⟨q, h1, h2, hdisj, rfl⟩, hle1⟩
        refine ⟨q, ?_, h2, hdisj, rfl⟩
        by_contra hlt
        have hf := le32_ofNat_false (a := nxt') (b := q) (by omega) (by omega)
        rw [hf] at hle1; cases hle1
      · rintro ⟨q, h1, h2, hdisj, rfl⟩
        exact ⟨⟨q, by omega, h2, hdisj, rfl⟩, le32_ofNat_true h1 (by omega)⟩

/-- `ReceiveQueueOk` for an offered, unreached FIN (`receiveArrival_open_fin_offered`)
that the decision keeps: its queue lies from `nxt'` to the FIN, over held or
brought positions. -/
theorem receiveQueueOk_open_fin_kept (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (b0 : Board) (nxt nxt' edge : Nat)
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
    (hin : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) ∈ r.d.queued)
    (hq : ∀ y ∈ r.d.queued, ∃ q, nxt' ≤ q ∧
      q ≤ lifted nxt r.seg.header.seq.toNat + r.seg.data.length ∧
      (inBoard b0 q ∨ max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q) ∧ y = UInt32.ofNat q) :
    ReceiveQueueOk a p r := by
  obtain ⟨out, harr, -, -, hkept, -⟩ := receiveArrival_open_fin_offered a p r rs b0 nxt nxt' edge
    hverd hact hnosyn hfin hpeer hest hrs hrn hrfd hrfin hb0_win hq0 hnxt hwnd hnxt_ge hle hspan
    hdlen hsa hfin_lo hfin_hi hnxt'_ge hnxt'_lt hcov hstop
  unfold ReceiveQueueOk
  rw [harr]
  intro y hy
  exact ((hkept hin).2 y).mpr (hq y hy)

/-- `ReceiveQueueOk` for an offered, unreached FIN (`receiveArrival_open_fin_offered`)
that the decision discards: its queue lies from `nxt'` on, over held positions
or the segment's text. -/
theorem receiveQueueOk_open_fin_discarded (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (b0 : Board) (nxt nxt' edge : Nat)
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
    (hnin : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) ∉ r.d.queued)
    (hq : ∀ y ∈ r.d.queued, ∃ q, nxt' ≤ q ∧ q < edge ∧
      (inBoard b0 q ∨ (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
        q < lifted nxt r.seg.header.seq.toNat + r.seg.data.length)) ∧ y = UInt32.ofNat q) :
    ReceiveQueueOk a p r := by
  obtain ⟨out, harr, -, -, -, hdisc⟩ := receiveArrival_open_fin_offered a p r rs b0 nxt nxt' edge
    hverd hact hnosyn hfin hpeer hest hrs hrn hrfd hrfin hb0_win hq0 hnxt hwnd hnxt_ge hle hspan
    hdlen hsa hfin_lo hfin_hi hnxt'_ge hnxt'_lt hcov hstop
  unfold ReceiveQueueOk
  rw [harr]
  intro y hy
  exact ((hdisc hnin).2 y).mpr (hq y hy)

private theorem lt32_ofNat_true_lt {a b : Nat} (hab : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- **`receiveArrival` for a FIN taken in order** (RFC 9293 section 3.10.7.4,
eighth check: "advance RCV.NXT over the FIN"): an open-row segment without SYN
whose FIN's place `fp` is in `[RCV.NXT, RCV.EDGE)`, with every position from
RCV.NXT up to `fp` held or brought (`hcov`). RCV.NXT moves past the FIN, the
FIN is taken, and nothing stays queued (the eligible positions all lie at or
before the FIN). -/
theorem receiveArrival_open_fin_taken (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (b0 : Board) (nxt edge : Nat)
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
    let fp := lifted nxt r.seg.header.seq.toNat + r.seg.data.length
    receiveArrival a p (receiveState a p) r =
      some { next := UInt32.ofNat (fp + 1), queued := [], fin := some (UInt32.ofNat fp),
             finDone := true } := by
  dsimp only
  have htak : r.taken = true := by unfold Rx.taken; rw [hverd, hact]; rfl
  have hadd := (receivePositions_open a p r nxt edge hpeer hnosyn hnxt hwnd hnxt_ge hle hspan
    hdlen hsa).2
  have hsl : r.seg.segLen = r.seg.data.length + 1 := by simp [Segment.segLen, hnosyn, hfin]
  have hpos_mod : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat) = r.seg.header.seq :=
    ofNat32_lifted_eq nxt r.seg.header.seq hnxt_ge
  generalize lifted nxt r.seg.header.seq.toNat = pos at hadd hpos_mod hfin_lo hfin_hi hcov ⊢
  have hfp : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) =
      UInt32.ofNat (pos + r.seg.data.length) := by
    rw [hsl, Nat.add_sub_cancel, ← hpos_mod, ofNat32_add_eq]
  rw [hrs]
  unfold receiveArrival
  simp only [htak, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some, hrfd]
  let fpos : UInt32 := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
  let added := receivePositions a p r
  let offers := r.seg.header.flags.fin && added.contains fpos
  let cand : Option UInt32 := if offers then
      (match rs.fin with
       | some f => some (if lt32 fpos f then fpos else f)
       | none => some fpos)
    else rs.fin
  let elig := fun (fin : Option UInt32) (positions : List UInt32) =>
    (rs.queued ++ positions).filter fun y =>
      le32 rs.next y && (match fin with | none => true | some f => le32 y f)
  let qs := elig cand added
  let ready := established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)
  let next := if ready then consumePositions qs.length rs.next qs else rs.next
  let finDone := cand.any (fun f => lt32 f next)
  let discard := offers && (cand != rs.fin) && !finDone && !r.d.queued.contains fpos
  let queue := if discard then (elig rs.fin (added.filter (· != fpos))).filter (le32 next)
    else qs.filter (le32 next)
  let finOut := if discard then rs.fin.filter (le32 next) else cand
  change some ({ next := next, queued := queue, fin := finOut, finDone := finDone } :
    ReceiveState) = _
  have hfpos : fpos = UInt32.ofNat (pos + r.seg.data.length) := hfp
  have hoffers : offers = true := by
    show (r.seg.header.flags.fin && (receivePositions a p r).contains fpos) = true
    rw [hfin, Bool.true_and, hfpos]
    exact List.contains_iff_mem.mpr ((hadd _).mpr ⟨pos + r.seg.data.length,
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, hfin_lo⟩,
      Nat.lt_min.mpr ⟨by rw [hsl]; omega, hfin_hi⟩, rfl⟩)
  have hcand : cand = some (UInt32.ofNat (pos + r.seg.data.length)) := by
    have h1 : cand = (match rs.fin with
        | some f => some (if lt32 fpos f then fpos else f)
        | none => some fpos) := ite_eq_left hoffers
    rw [h1, hrfin]
    exact congrArg some hfpos
  have hqs : ∀ y, y ∈ qs → ∃ q, nxt ≤ q ∧ q ≤ pos + r.seg.data.length ∧ y = UInt32.ofNat q := by
    intro y hy
    have e : qs = (rs.queued ++ receivePositions a p r).filter (fun y =>
        le32 rs.next y && le32 y (UInt32.ofNat (pos + r.seg.data.length))) := by
      show (rs.queued ++ receivePositions a p r).filter (fun y =>
        le32 rs.next y && (match (generalizing := false) cand with | none => true | some f => le32 y f)) = _
      simp only [hcand]
    rw [e] at hy
    simp only [List.mem_filter, List.mem_append, hq0, hadd, hrn, Bool.and_eq_true] at hy
    obtain ⟨hy0 | ⟨q, hq1, hq2, rfl⟩, -, hle2⟩ := hy
    · obtain ⟨q, h1, h2, -, rfl⟩ := mem_boardSeqs_exists hb0_win hy0
      refine ⟨q, h1, ?_, rfl⟩
      by_contra hgt
      have hf := le32_ofNat_false (a := q) (b := pos + r.seg.data.length) (by omega) (by omega)
      rw [hf] at hle2; cases hle2
    · have hq1' := Nat.max_le.mp hq1
      have hq2' := Nat.lt_min.mp hq2
      rw [hsl] at hq2'
      exact ⟨q, hq1'.2, by omega, rfl⟩
  have hqs_in : ∀ q, nxt ≤ q → q ≤ pos + r.seg.data.length →
      (inBoard b0 q ∨ max pos nxt ≤ q) → UInt32.ofNat q ∈ qs := by
    intro q h1 h2 hdisj
    have e : qs = (rs.queued ++ receivePositions a p r).filter (fun y =>
        le32 rs.next y && le32 y (UInt32.ofNat (pos + r.seg.data.length))) := by
      show (rs.queued ++ receivePositions a p r).filter (fun y =>
        le32 rs.next y && (match (generalizing := false) cand with | none => true | some f => le32 y f)) = _
      simp only [hcand]
    rw [e]
    simp only [List.mem_filter, List.mem_append, hq0, hadd, hrn, Bool.and_eq_true]
    refine ⟨?_, le32_ofNat_true h1 (by omega), le32_ofNat_true h2 (by omega)⟩
    rcases hdisj with hin | hlo
    · exact Or.inl ((mem_boardSeqs_iff hb0_win (by omega) h1 (by omega)).mpr hin)
    · exact Or.inr ⟨q, hlo, Nat.lt_min.mpr ⟨by rw [hsl]; omega, by omega⟩, rfl⟩
  -- RCV.NXT moves over the FIN.
  have hcons := (consumePositions_eq_of_prefix qs nxt (pos + r.seg.data.length + 1) (by omega)
    (by omega)
    (fun q h1 h2 => by
      rcases Nat.lt_or_ge q (pos + r.seg.data.length) with hlt | hge
      · exact hqs_in q h1 (by omega) (hcov q h1 hlt)
      · exact hqs_in q h1 (by omega) (Or.inr (Nat.max_le.mpr ⟨by omega, by omega⟩)))
    (by
      intro hin
      obtain ⟨q, h1, h2, heq⟩ := hqs _ hin
      have hmod : (pos + r.seg.data.length + 1) % 4294967296 = q % 4294967296 := by
        have := congrArg UInt32.toNat heq; simpa [ofNat32] using this
      omega)).2
  have hready : ready = true := by
    show (established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true
    rw [hest, Bool.true_or]
  have hnext : next = UInt32.ofNat (pos + r.seg.data.length + 1) := by
    show (if ready then consumePositions qs.length rs.next qs else rs.next) = _
    rw [hready, ite_eq_left rfl, hrn]
    exact hcons
  have hfd : finDone = true := by
    show cand.any (fun f => lt32 f next) = true
    rw [hcand, hnext]
    exact lt32_ofNat_true_lt (by omega) (by omega)
  have hd : discard = false := by
    show (offers && (cand != rs.fin) && !finDone && !r.d.queued.contains fpos) = false
    rw [hfd]
    simp only [Bool.not_true, Bool.and_false, Bool.false_and]
  have hqueue : queue = [] := by
    show (if discard then (elig rs.fin (added.filter (· != fpos))).filter (le32 next)
      else qs.filter (le32 next)) = []
    rw [hd, ite_eq_right Bool.false_ne_true, hnext]
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    obtain ⟨q, h1, h2, rfl⟩ := hqs y hy
    rw [le32_ofNat_false (a := pos + r.seg.data.length + 1) (b := q) (by omega) (by omega)]
    exact Bool.false_ne_true
  have hfinOut : finOut = some (UInt32.ofNat (pos + r.seg.data.length)) := by
    show (if discard then rs.fin.filter (le32 next) else cand) = _
    rw [hd, ite_eq_right Bool.false_ne_true, hcand]
  rw [hnext, hqueue, hfinOut, hfd]


private def queuedInOrder (rs : ReceiveState) : Prop :=
  ∀ y ∈ rs.queued, le32 rs.next y = true ∧ ∀ f, rs.fin = some f → le32 y f = true

private theorem receiveArrival_queuedInOrder (a : Agreed) (p : List Event)
    (st : Option ReceiveState) (r : Rx) (out : ReceiveState)
    (wasOrdered : ∀ rs, st = some rs → queuedInOrder rs)
    (arrived : receiveArrival a p st r = some out) :
    queuedInOrder out := by
  by_cases taken : r.taken = true
  · unfold receiveArrival at arrived
    simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at arrived
    let old := st.getD { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }
    change (if old.finDone then some old else _) = some out at arrived
    have ordered : queuedInOrder old := by
      cases state : st with
      | none =>
        intro y member
        simp [old, state] at member
      | some rs =>
        simpa only [old, state, Option.getD_some] using wasOrdered rs state
    by_cases done : old.finDone = true
    · rw [ite_eq_left done] at arrived
      obtain rfl := Option.some.inj arrived
      exact ordered
    · rw [ite_eq_right done] at arrived
      let added := receivePositions a p r
      let position := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
      let offers := r.seg.header.flags.fin && added.contains position
      let candidate := if offers then
        match old.fin with
        | some f => some (if lt32 position f then position else f)
        | none => some position
        else old.fin
      let eligible (fin : Option UInt32) (positions : List UInt32) :=
        (old.queued ++ positions).filter fun y =>
          le32 old.next y && (match fin with | none => true | some f => le32 y f)
      let queue := eligible candidate added
      let next := if (established a (p ++ [.received r]) ||
          ((peerSyn p).isSome && (ourFinSeq p).isSome)) then
        consumePositions queue.length old.next queue else old.next
      let finished := candidate.any (fun f => lt32 f next)
      let discard := offers && (candidate != old.fin) && !finished && !r.d.queued.contains position
      change some ({
        next := next
        queued := if discard then (eligible old.fin (added.filter (· != position))).filter (le32 next)
          else queue.filter (le32 next)
        fin := if discard then old.fin.filter (le32 next) else candidate
        finDone := finished } : ReceiveState) = some out at arrived
      obtain rfl := Option.some.inj arrived
      intro y member
      by_cases drops : discard = true
      · simp only [drops, ↓reduceIte, eligible, List.mem_filter] at member
        refine ⟨member.2, fun f finish => ?_⟩
        simp only [drops, ↓reduceIte, Option.filter_eq_some_iff] at finish
        have cap := ((Bool.and_eq_true _ _).mp member.1.2).2
        rw [finish.1] at cap
        exact cap
      · simp only [drops, Bool.false_eq_true, ↓reduceIte, queue, eligible, List.mem_filter] at member
        refine ⟨member.2, fun f finish => ?_⟩
        simp only [drops, Bool.false_eq_true, ↓reduceIte] at finish
        have cap := ((Bool.and_eq_true _ _).mp member.1.2).2
        rw [finish] at cap
        exact cap
  · have untaken := Bool.eq_false_of_not_eq_true taken
    rw [receiveArrival, untaken] at arrived
    exact wasOrdered out (by simpa using arrived)

/-- A valid receive history keeps every queued position between RCV.NXT
and the queued FIN, when present. Sends can only remove queued positions. -/
theorem receiveState_queuedInOrder (a : Agreed) (p : List Event)
    (valid : ∀ before r after, p = before ++ .received r :: after → ReceiveQueueOk a before r)
    (rs : ReceiveState) (state : receiveState a p = some rs) :
    ∀ y ∈ rs.queued, le32 rs.next y = true ∧ ∀ f, rs.fin = some f → le32 y f = true := by
  change queuedInOrder rs
  induction p using List.reverseRecOn generalizing rs with
  | nil => simp [receiveState, withPrefix, withPrefixAux] at state
  | append_singleton xs e ih =>
    have validBefore : ∀ before r after,
        xs = before ++ .received r :: after → ReceiveQueueOk a before r := by
      intro before r after eq
      apply valid before r (after ++ [e])
      rw [eq, List.append_assoc]
      rfl
    unfold receiveState at state
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at state
    change receiveStep a (receiveState a xs) (xs, e) = some rs at state
    cases e with
    | received r =>
      simp only [receiveStep, Option.map_eq_some_iff] at state
      obtain ⟨q, arrival, rfl⟩ := state
      have acceptable := valid xs r [] rfl
      unfold ReceiveQueueOk at acceptable
      rw [arrival] at acceptable
      have ordered := receiveArrival_queuedInOrder a xs (receiveState a xs) r q
        (fun before equality => ih validBefore before equality) arrival
      intro y member
      obtain ⟨front, back⟩ := ordered y (acceptable y member)
      exact ⟨front, fun f finish => back f (Option.filter_eq_some_iff.mp finish).1⟩
    | sent t =>
      simp only [receiveStep, Option.map_eq_some_iff] at state
      obtain ⟨q, before, rfl⟩ := state
      exact fun y member => ih validBefore q before y (List.mem_filter.mp member).1
    | closed _ _ => exact ih validBefore rs state
    | cwndReduced _ => exact ih validBefore rs state
    | pathMtuReduced _ _ => exact ih validBefore rs state
    | pathMtuConfirmed _ _ => exact ih validBefore rs state
    | pathProbeRequested _ _ _ => exact ih validBefore rs state
    | closeRequested _ => exact ih validBefore rs state

#print axioms receiveState_queuedInOrder

/-- A processed arrival with no new receive positions leaves the pending
queue, including its FIN, in place when nothing reaches RCV.NXT. -/
theorem receiveState_open_keeps_pending_fin (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState)
    (before : receiveState a p = some rs) (pending : rs.finDone = false)
    (taken : r.taken = true) (noFin : r.seg.header.flags.fin = false)
    (nothing : receivePositions a p r = [])
    (gap : rs.next ∉ rs.queued)
    (eligible : ∀ y ∈ rs.queued, (le32 rs.next y &&
      match rs.fin with | none => true | some f => le32 y f) = true)
    (finAhead : rs.fin.any (fun f => lt32 f rs.next) = false)
    (keepsQueue : r.d.queued = rs.queued) :
    ReceiveQueueOk a p r ∧ receiveState a (p ++ [.received r]) = some rs := by
  have filterFront : rs.queued.filter (le32 rs.next) = rs.queued :=
    List.filter_eq_self.mpr fun y member => ((Bool.and_eq_true _ _).mp (eligible y member)).1
  have filterBoth : (rs.queued.filter fun y => le32 rs.next y &&
      match rs.fin with | none => true | some f => le32 y f) = rs.queued :=
    List.filter_eq_self.mpr eligible
  have consumed : consumePositions rs.queued.length rs.next rs.queued = rs.next := by
    have absent : rs.queued.contains rs.next = false := by simpa using gap
    cases rs.queued.length <;> simp only [consumePositions, absent, Bool.false_eq_true, ↓reduceIte]
  have unchanged : (if (established a (p ++ [.received r]) ||
          ((peerSyn p).isSome && (ourFinSeq p).isSome)) then
      consumePositions rs.queued.length rs.next rs.queued else rs.next) = rs.next := by
    rw [consumed, ite_self]
  have arrival : receiveArrival a p (some rs) r = some rs := by
    unfold receiveArrival
    simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
      pending, noFin, Bool.false_and, nothing, List.append_nil]
    let queue := rs.queued.filter fun y => le32 rs.next y &&
      match rs.fin with | none => true | some f => le32 y f
    let next := if (established a (p ++ [.received r]) ||
          ((peerSyn p).isSome && (ourFinSeq p).isSome)) then
      consumePositions queue.length rs.next queue else rs.next
    change some ({
      next := next
      queued := queue.filter (le32 next)
      fin := rs.fin
      finDone := rs.fin.any (fun f => lt32 f next) } : ReceiveState) = some rs
    have queueEq : queue = rs.queued := filterBoth
    have nextEq : next = rs.next := by unfold next; rw [queueEq, unchanged]
    rw [nextEq, queueEq, finAhead, filterFront]
    cases rs
    simp_all
  have finKept : (rs.fin.filter fun f => rs.finDone || rs.queued.contains f) = rs.fin := by
    cases fin : rs.fin with
    | none => rfl
    | some f =>
      have present := receiveState_fin_contained a p rs before f fin
      rw [pending] at present
      have held : rs.queued.contains f = true := present.resolve_left (by decide)
      simp [pending, List.contains_iff_mem.mp held]
  refine ⟨?_, ?_⟩
  · unfold ReceiveQueueOk
    rw [before, arrival, keepsQueue]
    exact fun _ member => member
  · unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change receiveStep a (receiveState a p) (p, .received r) = some rs
    simp only [before, receiveStep, arrival, Option.map_some, keepsQueue, finKept]

#print axioms receiveState_open_keeps_pending_fin

/-- A receive with no new positions and the same receive state preserves
the delivered stream and all held octets. -/
theorem receiveBytes_unchanged_without_positions (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (prior : receiveState a p = some rs)
    (after : receiveState a (p ++ [.received r]) = some rs)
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
        recvOctets_held_subset_queued a p rs prior h (by rwa [bytes])
  · unfold acceptedBytes
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [after, prior, nothing, noAdvance]

#print axioms receiveBytes_unchanged_without_positions

/-- A segment that fills the gap to an already queued FIN consumes the FIN
once. Its sequence position advances RCV.NXT without adding a stream byte. -/
theorem receiveState_open_joins_kept_fin (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (nxt finish : Nat)
    (taken : r.taken = true) (noFin : r.seg.header.flags.fin = false)
    (establishedAfter : established a (p ++ [.received r]) = true)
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
    simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
      pending, noFin, Bool.false_and, marker, positions, establishedAfter, Bool.true_or, consumed, Option.any_some, done]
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
    (establishedAfter : established a (p ++ [.received r]) = true)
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

/-- A retained run ending at the FIN and reached by contiguous new bytes
provides precisely the prefix needed to take that FIN in the receive log. -/
theorem receiveState_open_joins_backed_fin (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (board : Board) (nxt finish edge : Nat)
    (taken : r.taken = true) (noSyn : r.seg.header.flags.syn = false)
    (noFin : r.seg.header.flags.fin = false)
    (peer : (peerSyn p).isSome = true) (establishedAfter : established a (p ++ [.received r]) = true)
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
  apply receiveState_open_joins_kept_fin a p r rs nxt finish taken noFin establishedAfter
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

#print axioms receiveState_open_joins_kept_fin
#print axioms receiveState_open_joins_backed_fin

private theorem list_lookup_append {α β : Type} [BEq α] (l1 l2 : List (α × β)) (k : α) :
    (l1 ++ l2).lookup k = match l1.lookup k with | some v => some v | none => l2.lookup k := by
  induction l1 with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup_cons]
    cases (k == a) <;> simp [ih]

private theorem list_lookup_filter_of_pred {α β : Type} [BEq α] [LawfulBEq α]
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

private theorem list_lookup_none_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (k : α) (h : ∀ x ∈ l, x.1 ≠ k) :
    l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have hne : (k == a) = false := beq_false_of_ne (Ne.symm (h (a, b) (List.mem_cons_self ..)))
    simp only [List.lookup_cons, hne]
    exact ih (fun x hx => h x (List.mem_cons_of_mem (a, b) hx))

private theorem list_lookup_of_mem_of_nodup {α β : Type} [BEq α] [LawfulBEq α]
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

private theorem boardSeqs_mem_of_inBoard {board : Board} {q : Nat}
    (covered : inBoard board q) : UInt32.ofNat q ∈ boardSeqs board := by
  obtain ⟨run, member, lower, upper⟩ := covered
  simp only [boardSeqs, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨run, member, q - run.1, by omega, by congr 1; omega⟩

private theorem receiveTextLookupPrefix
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

private theorem recvOctets_and_acceptedBytes_snoc_process_text
    (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (b0 b1 : Board) (irs nxt nxt' edge : Nat) (oldByte : Nat → UInt8) (completed : Bool)
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hnofin : r.seg.header.flags.fin = false)
    (hpeer : (peerSyn p).isSome = true)
    (hrs : receiveState a p = some rs)
    (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false)
    (hrfin : completed = true → rs.fin = some (UInt32.ofNat nxt'))
    (beforeFin : ∀ q, nxt ≤ q → (q < nxt' ∨ inBoard b1 q) →
      (match rs.fin with | none => true | some f => lt32 (UInt32.ofNat q) f) = true)
    {queue : List UInt32}
    (hrs' : receiveState a (p ++ [.received r]) = some
      { next := UInt32.ofNat (nxt' + if completed then 1 else 0),
        queued := queue, fin := rs.fin, finDone := completed })
    (queuedBytes : ∀ q, inBoard b1 q → UInt32.ofNat q ∈ queue)
    (hq0 : ∀ q, nxt ≤ q → q < edge → (q < nxt' ∨ inBoard b1 q) →
      (UInt32.ofNat q ∈ rs.queued ↔ inBoard b0 q))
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
    (hb1_win : ∀ seg ∈ b1, nxt' ≤ seg.1 ∧ seg.2 ≤ edge)
    (hb1_sub : ∀ q, inBoard b1 q →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (hrcvd_eq : nxt = irs + 1 + rcvdData a p)
    (hprev_held : ∀ q, inBoard b0 q →
      (recvOctets a p).held.lookup (UInt32.ofNat q) = some (oldByte q) ∧
      (q - (irs + 1), oldByte q) ∈ acceptedBytes a p) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let byteAt := fun q => if inBoard b0 q then oldByte q else r.seg.data.getD (q - pos) 0
    (∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ k, k < rcvdData a p → (peerOctets a (p ++ [.received r]))[k]? = (peerOctets a p)[k]?) ∧
    (∀ k, k < nxt' - nxt →
      (peerOctets a (p ++ [.received r]))[rcvdData a p + k]? = some (some (byteAt (nxt + k))) ∧
      (rcvdData a p + k, byteAt (nxt + k)) ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ q, inBoard b1 q →
      (recvOctets a (p ++ [.received r])).held.lookup (UInt32.ofNat q) = some (byteAt q) ∧
      (q - (irs + 1), byteAt q) ∈ acceptedBytes a (p ++ [.received r])) := by
  dsimp only
  have htak : r.taken = true := by unfold Rx.taken; rw [hverd, hact]; rfl
  have hpos_res := receivePositions_open_nofin a p r nxt edge hpeer hnosyn (Or.inl hnofin) hnxt hwnd
    hnxt_ge hle hspan hdlen hsa
  have hpos_nd := hpos_res.1
  have hpos_mem := hpos_res.2
  have hpos_mod : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat) = r.seg.header.seq :=
    ofNat32_lifted_eq nxt r.seg.header.seq hnxt_ge
  generalize lifted nxt r.seg.header.seq.toNat = pos at hpos_mem hpos_mod hcov hb1_sub ⊢
  set byteAt := fun q => if inBoard b0 q then oldByte q else r.seg.data.getD (q - pos) 0
  have hfirst_seq : r.seg.firstDataSeq = r.seg.header.seq := by
    unfold Segment.firstDataSeq; simp [hnosyn]
  -- Characterize `fresh` and `held_mid = (recvOctets a p).held ++ fresh`:
  set fresh := (receivePositions a p r).filterMap fun y =>
    if le32 rs.next y && !rs.queued.contains y then (octetAt r.seg y).map (y, ·) else none
  have hfresh_nd : (fresh.map Prod.fst).Nodup := by
    have hsub : ∀ (l : List UInt32), l.Nodup →
        ((l.filterMap fun y => if le32 rs.next y && !rs.queued.contains y then (octetAt r.seg y).map (y, ·) else none).map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hnd
        have hnd' := List.nodup_cons.mp hnd
        by_cases hc : (le32 rs.next hd && !rs.queued.contains hd) = true
        · simp only [List.filterMap_cons, hc, ↓reduceIte]
          cases ho : octetAt r.seg hd with
          | none => simp only [Option.map_none]; exact ih hnd'.2
          | some b =>
            simp only [Option.map_some, List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hnd'.2⟩
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨⟨y', b'⟩, hy', heq⟩ := hmem
            dsimp only at heq; subst heq
            rw [List.mem_filterMap] at hy'
            obtain ⟨z, hz, hz_eq⟩ := hy'
            split at hz_eq
            · cases hz_o : octetAt r.seg z with
              | none => simp [hz_o] at hz_eq
              | some bz =>
                simp only [hz_o, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz_eq
                exact hnd'.1 (hz_eq.1 ▸ hz)
            · cases hz_eq
        · simp only [List.filterMap_cons, hc, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd'.2
    exact hsub _ hpos_nd
  have hheld_mid_lookup : ∀ q, nxt ≤ q → q < edge →
      (q < nxt' ∨ inBoard b1 q) →
      (inBoard b0 q ∨ (max pos nxt ≤ q ∧ q < min (pos + r.seg.data.length) edge)) →
      ((recvOctets a p).held ++ fresh).lookup (UInt32.ofNat q) = some (byteAt q) := by as_aux_lemma =>
    intro q hq1 hq2 scope hdisj
    rw [list_lookup_append]
    by_cases hin0 : inBoard b0 q
    · have hl := (hprev_held q hin0).1
      rw [hl]
      simp [byteAt, hin0]
    · obtain ⟨hacc1, hacc2⟩ : max pos nxt ≤ q ∧ q < min (pos + r.seg.data.length) edge := by
        rcases hdisj with h0 | h1
        · exact absurd h0 hin0
        · exact h1
      have hacc1' := Nat.max_le.mp hacc1
      have hacc2' := Nat.lt_min.mp hacc2
      have hnot_q0 : UInt32.ofNat q ∉ rs.queued := by
        exact fun mem => hin0 ((hq0 q hq1 hq2 scope).mp mem)
      have hold_none : (recvOctets a p).held.lookup (UInt32.ofNat q) = none := by
        apply list_lookup_none_of_not_mem
        intro x hx heq
        have hmem_q : x.1 ∈ rs.queued := by
          simpa [List.contains_eq_mem] using recvOctets_held_subset_queued a p rs hrs x hx
        exact hnot_q0 (heq ▸ hmem_q)
      rw [hold_none]
      have hmem_fresh : (UInt32.ofNat q, r.seg.data.getD (q - pos) 0) ∈ fresh := by
        rw [List.mem_filterMap]
        refine ⟨UInt32.ofNat q, (hpos_mem _).mpr ⟨q, hacc1, hacc2, rfl⟩, ?_⟩
        have hle_t : le32 rs.next (UInt32.ofNat q) = true := by rw [hrn]; exact le32_ofNat_true hq1 (by omega)
        have hnc : rs.queued.contains (UInt32.ofNat q) = false := by
          simp [List.contains_eq_mem, hnot_q0]
        simp only [hle_t, hnc, Bool.not_false, Bool.and_self, ↓reduceIte]
        have hoct : octetAt r.seg (UInt32.ofNat q) = some (r.seg.data.getD (q - pos) 0) := by
          unfold octetAt
          have hq_sub_lt : q - pos < r.seg.data.length := by have := hacc1'.1; have := hacc2'.1; omega
          rw [hfirst_seq, ← hpos_mod, ofNat32_sub_toNat hacc1'.1 (by omega)]
          rw [List.getElem?_eq_getElem hq_sub_lt, List.getD_eq_getElem _ _ hq_sub_lt]
        simp [hoct]
      have hl_f := list_lookup_of_mem_of_nodup fresh (UInt32.ofNat q) (r.seg.data.getD (q - pos) 0) hfresh_nd hmem_fresh
      rw [hl_f]; simp [byteAt, hin0]
  -- Unfold `recvOctets` and `acceptedBytes` at `p ++ [.received r]`:
  have hro_snoc : recvOctets a (p ++ [.received r]) =
      ⟨((recvOctets a p).held ++ fresh).filter (fun h => queue.contains h.1),
       (recvOctets a p).stream ++
         (List.range (nxt' - nxt)).map (fun k => ((recvOctets a p).held ++ fresh).lookup (UInt32.ofNat (nxt + k)))⟩ := by as_aux_lemma =>
    have step : recvOctets a (p ++ [.received r]) =
        recvOctetStep a (recvOctets a p) (p, .received r) := by
      unfold recvOctets
      rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [step]
    simp only [recvOctetStep, hrs', hrs, Option.getD_some, htak, hrfd, Bool.not_false,
      Bool.and_self, ↓reduceIte, hrn]
    have hfresh_eq : List.filterMap
        (fun x => if (le32 (UInt32.ofNat nxt) x && !rs.queued.contains x) = true then
            Option.map (fun x_1 => (x, x_1)) (octetAt r.seg x) else none)
        (receivePositions a p r) = fresh := by
      dsimp only [fresh]; rw [hrn]
    rw [hfresh_eq]
    simp only [RecvOctets.mk.injEq]
    refine ⟨trivial, congrArg (fun tail => (recvOctets a p).stream ++ tail) ?_⟩
    refine receiveTextLookupPrefix nxt nxt' completed rs.fin
      (fun y => ((recvOctets a p).held ++ fresh).lookup y) hnxt'_ge (by omega) ?_ hrfin
    intro q lo hi equals
    have before := beforeFin q lo (.inl hi)
    rw [equals] at before
    change lt32 (UInt32.ofNat q) (UInt32.ofNat q) = true at before
    rw [TcpProtoSpec.SendStream.lt32_self] at before
    cases before
  have hab_step : acceptedBytes a (p ++ [.received r]) =
      acceptedBytes a p ++
        (List.range r.seg.data.length).filterMap (fun j =>
          let y := r.seg.firstDataSeq + UInt32.ofNat j
          if (receivePositions a p r).contains y && le32 rs.next y &&
              (match rs.fin with | none => true | some f => lt32 y f) then
            some (rcvdData a p + (y - rs.next).toNat, r.seg.data.getD j 0)
          else none) := by as_aux_lemma =>
    have hacc_eq : ∀ q_ev, acceptedBytes a q_ev = (acceptedBytesAcc a q_ev).2 := fun _ => rfl
    rw [hacc_eq, hacc_eq]
    unfold acceptedBytesAcc
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (acceptedBytesAcc a p).2 ++
        (if !r.taken then []
         else
           let oldNext := match receiveState a p with | some b => b.next | none => r.seg.header.seq + 1
           let finDone := match receiveState a p with | some b => b.finDone | none => false
           if finDone then []
           else
             let pos := receivePositions a p r
             let finBound := match (receiveState a (p ++ [.received r])).bind (·.fin) with
               | some f => some f
               | none => (receiveState a p).bind (·.fin)
             (List.range r.seg.data.length).filterMap fun j =>
               let y := r.seg.firstDataSeq + UInt32.ofNat j
               if pos.contains y && le32 oldNext y &&
                   (match finBound with | none => true | some f => lt32 y f) then
                 some ((acceptedBytesAcc a p).1 + (y - oldNext).toNat, r.seg.data.getD j 0)
               else none) = (acceptedBytesAcc a p).2 ++ _
    rw [hrs, hrs', acceptedBytes_fst_eq_rcvdData]
    simp only [htak, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrfd, Option.bind_some]
    have selected : (match rs.fin with | some f => some f | none => rs.fin) = rs.fin := by
      cases rs.fin <;> rfl
    rw [selected]
  have hab_mono : ∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r]) := by
    intro x hx; rw [hab_step]; exact List.mem_append_left _ hx
  have hab_byteAt : ∀ q, nxt ≤ q → q < edge →
      (q < nxt' ∨ inBoard b1 q) →
      (inBoard b0 q ∨ (max pos nxt ≤ q ∧ q < min (pos + r.seg.data.length) edge)) →
      (q - (irs + 1), byteAt q) ∈ acceptedBytes a (p ++ [.received r]) := by as_aux_lemma =>
    intro q hq1 hq2 scope hdisj
    by_cases hin0 : inBoard b0 q
    · simp only [byteAt, hin0, ↓reduceIte]
      exact hab_mono _ (hprev_held q hin0).2
    · obtain ⟨hacc1, hacc2⟩ : max pos nxt ≤ q ∧ q < min (pos + r.seg.data.length) edge := by
        rcases hdisj with h0 | h1
        · exact absurd h0 hin0
        · exact h1
      have hacc1' := Nat.max_le.mp hacc1
      have hacc2' := Nat.lt_min.mp hacc2
      simp only [byteAt, hin0, ↓reduceIte]
      rw [hab_step]
      apply List.mem_append_right
      rw [List.mem_filterMap]
      have hq_sub_lt : q - pos < r.seg.data.length := by have := hacc1'.1; have := hacc2'.1; omega
      refine ⟨q - pos, List.mem_range.mpr hq_sub_lt, ?_⟩
      have hy_eq : r.seg.firstDataSeq + UInt32.ofNat (q - pos) = UInt32.ofNat q := by
        rw [hfirst_seq, ← hpos_mod, ofNat32_add_eq]; congr 1; have := hacc1'.1; omega
      have hcon_pos : (receivePositions a p r).contains (UInt32.ofNat q) = true := by
        rw [List.contains_eq_mem, decide_eq_true_eq]
        exact (hpos_mem _).mpr ⟨q, hacc1, hacc2, rfl⟩
      have hle_t : le32 (UInt32.ofNat nxt) (UInt32.ofNat q) = true := le32_ofNat_true hq1 (by omega)
      have belowFin := beforeFin q hq1 scope
      simp only [hy_eq, hcon_pos, hrn, hle_t, belowFin, Bool.and_self, ↓reduceIte,
        ofNat32_sub_toNat hq1 (by omega), Option.some.injEq, Prod.mk.injEq, and_true]
      show rcvdData a p + (q - nxt) = q - (irs + 1)
      rw [hrcvd_eq] at hq1 ⊢
      omega
  have hplen : (recvOctets a p).stream.length = rcvdData a p := peerOctets_length_eq_rcvdData a p
  refine ⟨hab_mono, ?_, ?_, ?_⟩
  · intro k hk
    unfold peerOctets
    rw [hro_snoc]; dsimp only
    rw [List.getElem?_append_left (by omega)]
  · intro k hk
    refine ⟨?_, ?_⟩
    · unfold peerOctets
      rw [hro_snoc]; dsimp only
      rw [List.getElem?_append_right (by omega), hplen, Nat.add_sub_cancel_left]
      have hget : ((List.range (nxt' - nxt)).map (fun k => ((recvOctets a p).held ++ fresh).lookup (UInt32.ofNat (nxt + k))))[k]? =
          some (((recvOctets a p).held ++ fresh).lookup (UInt32.ofNat (nxt + k))) := by
        simp [hk]
      rw [hget, hheld_mid_lookup (nxt + k) (by omega) (by omega) (Or.inl (by omega)) (hcov (nxt + k) (by omega) (by omega))]
    · have hidx : rcvdData a p + k = (nxt + k) - (irs + 1) := by omega
      rw [hidx]
      exact hab_byteAt (nxt + k) (by omega) (by omega) (Or.inl (by omega)) (hcov (nxt + k) (by omega) (by omega))
  · intro q hq_in1
    obtain ⟨seg, hseg_mem, hs1, hs2⟩ := hq_in1
    have hbd := hb1_win seg hseg_mem
    have hq_sub := hb1_sub q ⟨seg, hseg_mem, hs1, hs2⟩
    refine ⟨?_, hab_byteAt q (by omega) (by omega) (Or.inr ⟨seg, hseg_mem, hs1, hs2⟩) hq_sub⟩
    rw [hro_snoc]; dsimp only
    have hcon1 : queue.contains (UInt32.ofNat q) = true :=
      List.contains_iff_mem.mpr (queuedBytes q ⟨seg, hseg_mem, hs1, hs2⟩)
    rw [list_lookup_filter_of_pred _ (fun x => queue.contains x) (UInt32.ofNat q) hcon1]
    exact hheld_mid_lookup q (by omega) (by omega) (Or.inr ⟨seg, hseg_mem, hs1, hs2⟩) hq_sub

theorem recvOctets_and_acceptedBytes_snoc_process_nofin
    (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (b0 b1 : Board) (irs nxt nxt' edge : Nat) (oldByte : Nat → UInt8)
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hnofin : r.seg.header.flags.fin = false)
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
    (hq1 : r.d.queued = boardSeqs b1)
    (hrcvd_eq : nxt = irs + 1 + rcvdData a p)
    (hprev_held : ∀ q, inBoard b0 q →
      (recvOctets a p).held.lookup (UInt32.ofNat q) = some (oldByte q) ∧
      (q - (irs + 1), oldByte q) ∈ acceptedBytes a p) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let byteAt := fun q => if inBoard b0 q then oldByte q else r.seg.data.getD (q - pos) 0
    (∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ k, k < rcvdData a p → (peerOctets a (p ++ [.received r]))[k]? = (peerOctets a p)[k]?) ∧
    (∀ k, k < nxt' - nxt →
      (peerOctets a (p ++ [.received r]))[rcvdData a p + k]? = some (some (byteAt (nxt + k))) ∧
      (rcvdData a p + k, byteAt (nxt + k)) ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ q, inBoard b1 q →
      (recvOctets a (p ++ [.received r])).held.lookup (UInt32.ofNat q) = some (byteAt q) ∧
      (q - (irs + 1), byteAt q) ∈ acceptedBytes a (p ++ [.received r])) := by
  obtain ⟨-, after, -, -⟩ := receiveArrival_open_nofin a p r rs b0 b1 nxt nxt' edge
    hverd hact hnosyn (Or.inl hnofin) hpeer hest hrs hrn hrfd hrfin hb0_win hq0 hnxt hwnd hnxt_ge hle hspan hdlen
    hsa hnxt'_ge hnxt'_le hcov hstop hb1_win hb1_sub hq1
  apply recvOctets_and_acceptedBytes_snoc_process_text a p r rs b0 b1 irs nxt nxt' edge oldByte
    false hverd hact hnosyn hnofin hpeer hrs hrn hrfd
    (fun impossible => Bool.false_ne_true impossible |>.elim)
    (by intros; rw [hrfin]) (queue := boardSeqs b1) (by simpa [hrfin] using after)
    (fun _ => boardSeqs_mem_of_inBoard) ?_ hnxt hwnd hnxt_ge hle hspan hdlen hsa
    hnxt'_ge hnxt'_le hcov hb1_win hb1_sub
    hrcvd_eq hprev_held
  intro q lo hi _
  rw [hq0, mem_boardSeqs_iff hb0_win (by omega) lo hi]


/-- Receive octets still extend the stream and retain the queued bytes when
an open receive step stops before the pending peer FIN. -/
theorem recvOctets_and_acceptedBytes_snoc_process_before_pending_fin
    (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (oldBoard remaining : Board) (irs nxt joined finish edge : Nat) (oldByte : Nat → UInt8)
    (verdict : r.d.verdict = .accept) (action : r.d.action = .process)
    (noSyn : r.seg.header.flags.syn = false) (noFin : r.seg.header.flags.fin = false)
    (peer : (peerSyn p).isSome = true)
    (before : receiveState a p = some rs) (next : rs.next = UInt32.ofNat nxt)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat finish))
    (after : receiveState a (p ++ [.received r]) =
      some {
        next := UInt32.ofNat joined,
        queued := boardSeqs remaining ++ [UInt32.ofNat finish],
        fin := some (UInt32.ofNat finish), finDone := false })
    (boardWindow : ∀ run ∈ oldBoard, nxt ≤ run.1 ∧ run.2 ≤ edge)
    (queued : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs oldBoard ∨ y = UInt32.ofNat finish)
    (rxNext : r.d.rcvNxt = UInt32.ofNat nxt) (window : r.d.rcvWnd = edge - nxt)
    (liftable : 4294967296 ≤ nxt) (within : nxt ≤ joined)
    (keepsFin : joined < finish) (finishBound : finish ≤ edge)
    (span : edge - nxt ≤ 1073741824) (dataLength : r.seg.data.length ≤ 1073741824)
    (acks : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (cover : ∀ q, nxt ≤ q → q < joined →
      inBoard oldBoard q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (keptWithin : ∀ run ∈ remaining, joined ≤ run.1 ∧ run.2 ≤ finish)
    (keptFrom : ∀ q, inBoard remaining q →
      inBoard oldBoard q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (byteCount : nxt = irs + 1 + rcvdData a p)
    (held : ∀ q, inBoard oldBoard q →
      (recvOctets a p).held.lookup (UInt32.ofNat q) = some (oldByte q) ∧
      (q - (irs + 1), oldByte q) ∈ acceptedBytes a p) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let byteAt := fun q => if inBoard oldBoard q then oldByte q else r.seg.data.getD (q - pos) 0
    (∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ k, k < rcvdData a p → (peerOctets a (p ++ [.received r]))[k]? = (peerOctets a p)[k]?) ∧
    (∀ k, k < joined - nxt →
      (peerOctets a (p ++ [.received r]))[rcvdData a p + k]? = some (some (byteAt (nxt + k))) ∧
      (rcvdData a p + k, byteAt (nxt + k)) ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ q, inBoard remaining q →
      (recvOctets a (p ++ [.received r])).held.lookup (UInt32.ofNat q) = some (byteAt q) ∧
      (q - (irs + 1), byteAt q) ∈ acceptedBytes a (p ++ [.received r])) := by
  have below : ∀ q, q < joined ∨ inBoard remaining q → q < finish := by
    rintro q (beforeJoin | ⟨run, member, _, upper⟩)
    · exact beforeJoin.trans keepsFin
    · exact upper.trans_le (keptWithin run member).2
  have beforeMarker : ∀ q, nxt ≤ q → q < joined ∨ inBoard remaining q →
      (match rs.fin with | none => true | some f => lt32 (UInt32.ofNat q) f) = true := by
    intro q lo selected
    have hi := below q selected
    rw [marker]
    change lt32 (UInt32.ofNat q) (UInt32.ofNat finish) = true
    rw [lt32_nat, ofNat32, ofNat32]
    simp only [decide_eq_true_eq]
    omega
  have remainingWindow : ∀ run ∈ remaining, joined ≤ run.1 ∧ run.2 ≤ edge :=
    fun run member => ⟨(keptWithin run member).1, (keptWithin run member).2.trans finishBound⟩
  refine recvOctets_and_acceptedBytes_snoc_process_text a p r rs oldBoard remaining irs nxt joined edge
    oldByte false verdict action noSyn noFin peer before next pending
    (fun impossible => Bool.false_ne_true impossible |>.elim) beforeMarker
    (queue := boardSeqs remaining ++ [UInt32.ofNat finish]) (by simpa [marker] using after)
    ?_ ?_ rxNext window liftable (by omega) span dataLength acks
    within (keepsFin.le.trans finishBound) cover remainingWindow keptFrom byteCount held
  · intro q covered
    exact List.mem_append_left _ (boardSeqs_mem_of_inBoard covered)
  · intro q lower upper selected
    have strict := below q selected
    have distinct : UInt32.ofNat q ≠ UInt32.ofNat finish := by
      intro same
      have modulo := congrArg UInt32.toNat same
      simp only [ofNat32] at modulo
      omega
    rw [queued, mem_boardSeqs_iff boardWindow (by omega) lower upper]
    simp [distinct]

#print axioms recvOctets_and_acceptedBytes_snoc_process_before_pending_fin

/-- Finishing an already backed peer FIN delivers the covered text and
consumes the FIN position without adding it to the byte stream. -/
theorem recvOctets_and_acceptedBytes_snoc_process_backed_fin
    (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (board : Board) (irs nxt finish edge : Nat) (oldByte : Nat → UInt8)
    (verdict : r.d.verdict = .accept) (action : r.d.action = .process)
    (noSyn : r.seg.header.flags.syn = false) (noFin : r.seg.header.flags.fin = false)
    (peer : (peerSyn p).isSome = true)
    (before : receiveState a p = some rs) (next : rs.next = UInt32.ofNat nxt)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat finish))
    (after : receiveState a (p ++ [.received r]) =
      some {
        next := UInt32.ofNat (finish + 1), queued := [],
        fin := some (UInt32.ofNat finish), finDone := true })
    (boardWindow : ∀ run ∈ board, nxt ≤ run.1 ∧ run.2 ≤ edge)
    (queued : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs board ∨ y = UInt32.ofNat finish)
    (rxNext : r.d.rcvNxt = UInt32.ofNat nxt) (window : r.d.rcvWnd = edge - nxt)
    (liftable : 4294967296 ≤ nxt) (within : nxt ≤ finish) (finishBound : finish ≤ edge)
    (span : edge - nxt ≤ 1073741824) (dataLength : r.seg.data.length ≤ 1073741824)
    (acks : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (cover : ∀ q, nxt ≤ q → q < finish →
      inBoard board q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (byteCount : nxt = irs + 1 + rcvdData a p)
    (held : ∀ q, inBoard board q →
      (recvOctets a p).held.lookup (UInt32.ofNat q) = some (oldByte q) ∧
      (q - (irs + 1), oldByte q) ∈ acceptedBytes a p) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let byteAt := fun q => if inBoard board q then oldByte q else r.seg.data.getD (q - pos) 0
    (∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ k, k < rcvdData a p → (peerOctets a (p ++ [.received r]))[k]? = (peerOctets a p)[k]?) ∧
    (∀ k, k < finish - nxt →
      (peerOctets a (p ++ [.received r]))[rcvdData a p + k]? = some (some (byteAt (nxt + k))) ∧
      (rcvdData a p + k, byteAt (nxt + k)) ∈ acceptedBytes a (p ++ [.received r])) := by
  have boardAt : ∀ q, nxt ≤ q → q < edge → (q < finish ∨ inBoard [] q) →
      (UInt32.ofNat q ∈ rs.queued ↔ inBoard board q) := by
    intro q lo hi scope
    have lt : q < finish := by
      rcases scope with beforeFin | ⟨run, noRun, -⟩
      · exact beforeFin
      · cases noRun
    have distinct : UInt32.ofNat q ≠ UInt32.ofNat finish := by
      intro same
      have modulo := congrArg UInt32.toNat same
      simp only [ofNat32] at modulo
      omega
    rw [queued, mem_boardSeqs_iff boardWindow (by omega) lo hi]
    simp [distinct]
  have bytes := recvOctets_and_acceptedBytes_snoc_process_text a p r rs board [] irs nxt finish edge
    oldByte true verdict action noSyn noFin peer before next pending (fun _ => marker)
    (by
      intro q lower scope
      rcases scope with upper | ⟨run, absent, -⟩
      · rw [marker]
        change lt32 (UInt32.ofNat q) (UInt32.ofNat finish) = true
        rw [lt32_nat, ofNat32, ofNat32]
        simp only [decide_eq_true_eq]
        omega
      · cases absent) (queue := []) (by simpa [marker] using after) (by
      rintro _ ⟨run, absent, -⟩
      cases absent) boardAt rxNext window liftable
    (by omega) span dataLength acks within finishBound cover (by simp) (by
      rintro q ⟨run, noRun, -⟩
      cases noRun) byteCount held
  exact ⟨bytes.1, bytes.2.1, bytes.2.2.1⟩

/-! ## Post-FIN `.process` arrivals (`CloseWait`/`Closing`/`LastAck`/`TimeWait`) -/

theorem receive_snoc_process_after_fin (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (hrs : receiveState a p = some rs)
    (hfd : rs.finDone = true)
    (hpfin_some : (peerFinSeq a p).isSome = true)
    (hq : r.d.queued = rs.queued) :
    ReceiveQueueOk a p r ∧
    receiveState a (p ++ [.received r]) = some rs ∧
    peerFinSeq a (p ++ [.received r]) = peerFinSeq a p ∧
    rcvdData a (p ++ [.received r]) = rcvdData a p ∧
    recvOctets a (p ++ [.received r]) = recvOctets a p ∧
    acceptedBytes a (p ++ [.received r]) = acceptedBytes a p ∧
    rcvUpOffset a (p ++ [.received r]) = rcvUpOffset a p := by
  have harr : receiveArrival a p (some rs) r = some rs := by
    unfold receiveArrival
    by_cases ht : (!r.taken) = true
    · simp [ht]
    · simp [ht, hfd]
  have hrq : ReceiveQueueOk a p r := by
    unfold ReceiveQueueOk; rw [hrs, harr, hq]; intro y hy; exact hy
  have hrs' : receiveState a (p ++ [.received r]) = some rs := by
    unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change receiveStep a (receiveState a p) (p, .received r) = some rs
    rw [hrs]
    simp only [receiveStep, harr, Option.map_some, hq]
    cases rs with
    | mk n q f fd =>
      dsimp only at hfd; subst hfd
      cases f <;> simp
  have hpfin : peerFinSeq a (p ++ [.received r]) = peerFinSeq a p := by
    unfold peerFinSeq; rw [hrs', hrs]
  have hsub0 : (rs.next - rs.next).toNat = 0 := by
    change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0; simp
  have hrcvd : rcvdData a (p ++ [.received r]) = rcvdData a p := by
    unfold rcvdData
    rw [withPrefix_snoc, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
    simp only [hrs, hrs', hsub0, hfd, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_zero, Nat.add_zero]
  have hro : recvOctets a (p ++ [.received r]) = recvOctets a p := by
    unfold recvOctets
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change recvOctetStep a (recvOctets a p) (p, .received r) = recvOctets a p
    simp only [recvOctetStep, hrs', hrs, Option.getD_some, hfd, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, hsub0, List.range_zero, List.filterMap_nil]
    cases ho : recvOctets a p with
    | mk held stream =>
      simp only [RecvOctets.mk.injEq, and_true]
      apply List.filter_eq_self.mpr
      intro h hh
      exact recvOctets_held_subset_queued a p rs hrs h (by rw [ho]; exact hh)
  have hab : acceptedBytes a (p ++ [.received r]) = acceptedBytes a p := by
    have hacc_eq : ∀ q_ev, acceptedBytes a q_ev = (acceptedBytesAcc a q_ev).2 := fun _ => rfl
    rw [hacc_eq, hacc_eq]
    unfold acceptedBytesAcc
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hrs]
    by_cases ht : (!r.taken) = true
    · simp only [ht, ↓reduceIte, List.append_nil]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, hfd, List.append_nil]
  have hrup : rcvUpOffset a (p ++ [.received r]) = rcvUpOffset a p := by
    unfold rcvUpOffset
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hpfin_none : (peerFinSeq a p).isNone = false := by
      cases h : peerFinSeq a p <;> simp [h] at hpfin_some ⊢
    simp [hpfin_none]
  exact ⟨hrq, hrs', hpfin, hrcvd, hro, hab, hrup⟩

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
    (hest : established a (p ++ [.received r]) = true)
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
#print axioms acceptedBytes_fst_eq_rcvdData
#print axioms receiveArrival_open_nofin
#print axioms receiveArrival_open_fin_offered
#print axioms receiveQueueOk_open_fin_kept
#print axioms receiveQueueOk_open_fin_discarded
#print axioms receiveArrival_open_fin_taken
#print axioms recvOctets_and_acceptedBytes_snoc_process_nofin
#print axioms recvOctets_and_acceptedBytes_snoc_process_backed_fin
#print axioms receive_snoc_process_after_fin
#print axioms rxUrgentOffset_open
#print axioms rcvUpOffset_snoc_process_open

end TcpLayerTopDataProcRfc

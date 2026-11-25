import TcpLayerTopDataProcBurstObs

/-! # Pure `TcpProtoSpec` retransmission, timer, and probe observer snoc lemmas (`TcpLayerTopDataProcRetransObs`)

Pure `TcpProtoSpec` observer update lemmas for `transmissions`, `stalledSince`,
`probeTransmissions`, `probesAnswered`, `firstTransmissionIdx`, `resentByTimer`,
`rtoRecoveryPoint`, `earliestOutstanding`, and `lastSend` across:
* non-sent / non-received / non-timer entries (`.rtt`, `.wire (.cwndReduced)`,
  `.congestion`, `.report`, `.lossDetected`, `.negativeAdvice`)
* `.timerExpired t`
* `.received x m` (both non-process and `.process`)

100% independent of Aeneas layer structs and `RowMatchesInc`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcLoss
open TcpLayerTopDataProcBurstObs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcRetransObs

variable {Message : Type}

theorem timerResentPosition_snoc_timerExpired (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t : Nat) :
    timerResentPosition a (tr ++ [.timerExpired t]) y =
      let p := proj tr
      let zeroWindow := (peerAckWindow a p).any fun (_, w) => w == 0
      ((earliestOutstanding a p).isSome && (!(sndState a p).synAcked || !zeroWindow),
        (timerResentPosition a tr y).2) := by
  unfold timerResentPosition
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem timerResentPosition_snoc_sent (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (x : Tx) (m : SendMore) :
    timerResentPosition a (tr ++ [.sent x m]) y =
      let p := proj tr
      let zeroWindow := (peerAckWindow a p).any fun (_, w) => w == 0
      let before := timerResentPosition a tr y
      (before.1, before.2 ||
        (before.1 && retransmits a p x.seg y && (!zeroWindow || x.seg.header.flags.syn))) := by
  unfold timerResentPosition
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem timerResentPosition_snoc_received (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (x : Rx) (m : RecvMore) :
    timerResentPosition a (tr ++ [.received x m]) y =
      let p := proj tr
      let before := timerResentPosition a tr y
      (before.1 && !acksNew a p x,
        before.2 && outstanding (sndState a (p ++ [.received x])) y) := by
  unfold timerResentPosition
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## General helpers on `earliestOutstanding` and `firstTransmissionIdx` -/

theorem earliestOutstanding_outstanding (a : Agreed) (p : List Event) (y : UInt32)
    (h : earliestOutstanding a p = some y) :
    outstanding (sndState a p) y = true := by
  unfold earliestOutstanding at h
  cases hiss : (sndState a p).iss.isSome with
  | false => simp [hiss] at h
  | true =>
    cases hne : ((sndState a p).una != (sndState a p).nxt) with
    | false => simp [hiss, hne] at h
    | true =>
      simp only [hiss, hne, Bool.and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      unfold outstanding
      simp only [hiss, Bool.true_and]
      rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq]
      have hu : (sndState a p).una.toNat < 4294967296 := (sndState a p).una.toBitVec.isLt
      rw [show (sndState a p).una.toNat + 4294967296 - (sndState a p).una.toNat = 4294967296 by omega,
          Nat.mod_self]
      have hne' : (sndState a p).una ≠ (sndState a p).nxt := bne_iff_ne.mp hne
      by_contra h0
      have hsub0 : ((sndState a p).nxt - (sndState a p).una).toNat = 0 := by omega
      have hbv : (sndState a p).nxt - (sndState a p).una = 0 := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hsub0
      have heq : (sndState a p).nxt = (sndState a p).una := by
        have h1 : (sndState a p).nxt = ((sndState a p).nxt - (sndState a p).una) + (sndState a p).una := by
          apply UInt32.eq_of_toBitVec_eq; simp [BitVec.sub_add_cancel]
        rw [hbv, UInt32.zero_add] at h1; exact h1
      exact hne' heq.symm

theorem firstTransmissionIdx_lt_length (a : Agreed) (tr : List (Entry Message)) (y : UInt32) :
    ∀ idx, firstTransmissionIdx a tr y = some idx → idx < tr.length := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro idx h; simp [firstTransmissionIdx, prefixes, prefixesAux] at h
  | append_singleton xs e ih =>
    intro idx h
    unfold firstTransmissionIdx at h
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases e with
    | sent x m =>
      dsimp only at h
      split at h
      · have h' : (firstTransmissionIdx a xs y).or (some xs.length) = some idx := h
        cases hprev : firstTransmissionIdx a xs y with
        | some j =>
          rw [hprev] at h'; simp only [Option.some_or, Option.some.injEq] at h'; subst h'
          have := ih j hprev; simp; omega
        | none =>
          rw [hprev] at h'; simp only [Option.none_or, Option.some.injEq] at h'; subst h'
          simp
      · have := ih idx h; simp; omega
    | _ =>
      dsimp only at h
      split at h
      · have := ih idx h; simp; omega
      · cases h

/-! ## Non-sent, non-received, non-timer entries (`.rtt`, `.wire (.cwndReduced)`, `.congestion`, `.report`, `.lossDetected`, `.negativeAdvice`) -/

theorem retrans_obs_snoc_quiet (a : Agreed) (tr : List (Entry Message)) (e : Entry Message)
    (hsnd : sndState a (proj (tr ++ [e])) = sndState a (proj tr))
    (hkind : (match e with | .sent _ _ | .received _ _ | .timerExpired _ => False | _ => True)) :
    (∀ y, transmissions a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then transmissions a tr y else (0, none)) ∧
    (∀ y, stalledSince a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then stalledSince a tr y else none) ∧
    (∀ y, probeTransmissions a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then probeTransmissions a tr y else (0, none)) ∧
    (∀ y, firstTransmissionIdx a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then firstTransmissionIdx a tr y else none) ∧
    rtoRecoveryPoint a (tr ++ [e]) = rtoRecoveryPoint a tr ∧
    resentByTimer a (tr ++ [e]) = resentByTimer a tr := by
  have htr_y : ∀ y, transmissions a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then transmissions a tr y else (0, none) := fun y => by
    conv_lhs => unfold transmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | sent _ _ | received _ _ | timerExpired _ => cases hkind
    | _ => dsimp only; rw [hsnd]; rfl
  have hst_y : ∀ y, stalledSince a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then stalledSince a tr y else none := fun y => by
    conv_lhs => unfold stalledSince
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | sent _ _ | received _ _ | timerExpired _ => cases hkind
    | _ => dsimp only; rw [hsnd]; rfl
  have hpr_y : ∀ y, probeTransmissions a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then probeTransmissions a tr y else (0, none) := fun y => by
    conv_lhs => unfold probeTransmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | sent _ _ | received _ _ | timerExpired _ => cases hkind
    | _ => dsimp only; rw [hsnd]; rfl
  have hft_y : ∀ y, firstTransmissionIdx a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then firstTransmissionIdx a tr y else none := fun y => by
    conv_lhs => unfold firstTransmissionIdx
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | sent _ _ | received _ _ | timerExpired _ => cases hkind
    | _ => dsimp only; rw [hsnd]; rfl
  have hrto : rtoRecoveryPoint a (tr ++ [e]) = rtoRecoveryPoint a tr := by
    conv_lhs => unfold rtoRecoveryPoint
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | sent _ _ | received _ _ | timerExpired _ => cases hkind
    | _ => dsimp only; rfl
  have hres : resentByTimer a (tr ++ [e]) = resentByTimer a tr := by
    unfold resentByTimer
    have heo : earliestOutstanding a (proj (tr ++ [e])) = earliestOutstanding a (proj tr) := by
      unfold earliestOutstanding; rw [hsnd]
    rw [heo]
    cases he : earliestOutstanding a (proj tr) with
    | none => rfl
    | some y =>
      change (timerResentPosition a (tr ++ [e]) y).2 = (timerResentPosition a tr y).2
      unfold timerResentPosition
      rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e with
      | sent _ _ | received _ _ | timerExpired _ => cases hkind
      | _ => rfl
  exact ⟨htr_y, hst_y, hpr_y, hft_y, hrto, hres⟩

theorem probesAnswered_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    probesAnswered a (p ++ [.cwndReduced t]) = probesAnswered a p := by
  unfold probesAnswered peerAckWindow
  rw [sndState_snoc_cwndReduced a p t, withPrefix_snoc, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  cases hgl : ((withPrefix p).filter fun pe => match pe.2 with | .sent x => isProbe a pe.1 x.seg | _ => false).getLast? with
  | none => rfl
  | some last =>
    dsimp only
    have hdrop : (withPrefix p ++ [(p, Event.cwndReduced t)]).drop (last.1.length + 1) =
        (withPrefix p).drop (last.1.length + 1) ++ [(p, Event.cwndReduced t)] := by
      have hmem : last ∈ withPrefix p := (List.mem_filter.mp (List.mem_of_getLast? hgl)).1
      have hlen_wp : (withPrefix p).length = p.length := by
        unfold withPrefix
        have haux : ∀ acc l, (withPrefixAux acc l).length = l.length := fun acc l => by
          induction l generalizing acc with
          | nil => rfl
          | cons _ t ih => simp [withPrefixAux, ih]
        exact haux [] p
      have hlt : last.1.length < p.length := by
        have haux : ∀ acc l, last ∈ withPrefixAux acc l → last.1.length < acc.length + l.length := by
          intro acc l
          induction l generalizing acc with
          | nil => intro hm; cases hm
          | cons a0 t0 ih =>
            intro hm; simp only [withPrefixAux, List.mem_cons] at hm
            rcases hm with rfl | hm
            · simp
            · have := ih (acc ++ [a0]) hm
              simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
              omega
        have := haux [] p hmem; simpa using this
      exact List.drop_append_of_le_length (by rw [hlen_wp]; omega)
    rw [hdrop, List.any_append]
    simp

theorem lastSend_snoc_nonSent_nonRtt (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (e : Entry Message) (y : UInt32)
    (hkind : (match e with | .sent _ _ | .rtt _ _ => False | _ => True)) :
    lastSend p a (tr ++ [e]) y = lastSend p a tr y := by
  conv_lhs => unfold lastSend
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent _ _ | rtt _ _ => cases hkind
  | _ => dsimp only; rfl

theorem lastSend_snoc_rtt (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (t r : Nat) (y : UInt32) :
    lastSend p a (tr ++ [.rtt t r]) y =
      (lastSend p a tr y).map fun (t0, _) => (t0, (rtoAfter p a (tr ++ [.rtt t r])).rto) := by
  conv_lhs => unfold lastSend
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-! ## `.timerExpired t` retransmission / timer observers -/

theorem retrans_obs_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    (∀ y, transmissions a (tr ++ [.timerExpired t]) y =
      if outstanding (sndState a (proj tr)) y then transmissions a tr y else (0, none)) ∧
    (∀ y, stalledSince a (tr ++ [.timerExpired t]) y =
      if outstanding (sndState a (proj tr)) y then stalledSince a tr y else none) ∧
    (∀ y, probeTransmissions a (tr ++ [.timerExpired t]) y =
      if outstanding (sndState a (proj tr)) y then probeTransmissions a tr y else (0, none)) ∧
    (∀ y, firstTransmissionIdx a (tr ++ [.timerExpired t]) y =
      if outstanding (sndState a (proj tr)) y then firstTransmissionIdx a tr y else none) ∧
    rtoRecoveryPoint a (tr ++ [.timerExpired t]) =
      (if (earliestOutstanding a (proj tr)).isSome then
         let nxt := (sndState a (proj tr)).nxt
         match rtoRecoveryPoint a tr with
         | none => some nxt
         | some rp => some (if lt32 rp nxt then nxt else rp)
       else rtoRecoveryPoint a tr) ∧
    resentByTimer a (tr ++ [.timerExpired t]) = resentByTimer a tr := by
  have hproj : proj (tr ++ [.timerExpired t]) = proj tr := proj_snoc_none tr _ rfl
  have htr_y : ∀ y, transmissions a (tr ++ [.timerExpired t]) y =
      if outstanding (sndState a (proj tr)) y then transmissions a tr y else (0, none) := fun y => by
    conv_lhs => unfold transmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj]; rfl
  have hst_y : ∀ y, stalledSince a (tr ++ [.timerExpired t]) y =
      if outstanding (sndState a (proj tr)) y then stalledSince a tr y else none := fun y => by
    conv_lhs => unfold stalledSince
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj]; rfl
  have hpr_y : ∀ y, probeTransmissions a (tr ++ [.timerExpired t]) y =
      if outstanding (sndState a (proj tr)) y then probeTransmissions a tr y else (0, none) := fun y => by
    conv_lhs => unfold probeTransmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj]; rfl
  have hft_y : ∀ y, firstTransmissionIdx a (tr ++ [.timerExpired t]) y =
      if outstanding (sndState a (proj tr)) y then firstTransmissionIdx a tr y else none := fun y => by
    conv_lhs => unfold firstTransmissionIdx
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj]; rfl
  have hrto : rtoRecoveryPoint a (tr ++ [.timerExpired t]) =
      (if (earliestOutstanding a (proj tr)).isSome then
         let nxt := (sndState a (proj tr)).nxt
         match rtoRecoveryPoint a tr with
         | none => some nxt
         | some rp => some (if lt32 rp nxt then nxt else rp)
       else rtoRecoveryPoint a tr) := by
    conv_lhs => unfold rtoRecoveryPoint
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rfl
  refine ⟨htr_y, hst_y, hpr_y, hft_y, hrto, ?_⟩
  unfold resentByTimer
  rw [hproj]
  cases earliestOutstanding a (proj tr) with
  | none => rfl
  | some y =>
    change (timerResentPosition a (tr ++ [.timerExpired t]) y).2 = (timerResentPosition a tr y).2
    rw [timerResentPosition_snoc_timerExpired]

/-! ## `.received x m` retransmission / stall / probe observers -/

theorem retrans_obs_snoc_received (a : Agreed) (tr : List (Entry Message)) (x : Rx) (m : RecvMore) :
    let q := proj tr
    let qAfter := proj tr ++ [.received x]
    let stBefore := sndState a q
    let stAfter := sndState a qAfter
    (∀ y, transmissions a (tr ++ [.received x m]) y =
      if outstanding stAfter y then transmissions a tr y else (0, none)) ∧
    (∀ y, stalledSince a (tr ++ [.received x m]) y =
      let zeroNow :=
        (match peerAckWindow a q with | some (_, 0) => true | _ => false) ||
        (match peerAckWindow a qAfter with | some (_, 0) => true | _ => false)
      if !outstanding stAfter y then none
      else if (stBefore.una != stAfter.una) || (x.seg.header.flags.ack && x.d.action == .process && zeroNow) then some x.t
      else stalledSince a tr y) ∧
    (∀ y, probeTransmissions a (tr ++ [.received x m]) y =
      let zeroNow :=
        (match peerAckWindow a q with | some (_, 0) => true | _ => false) ||
        (match peerAckWindow a qAfter with | some (_, 0) => true | _ => false)
      if !outstanding stAfter y || (x.seg.header.flags.ack && x.d.action == .process && zeroNow) then
        (0, none)
      else probeTransmissions a tr y) ∧
    (∀ y, firstTransmissionIdx a (tr ++ [.received x m]) y =
      if outstanding stAfter y then firstTransmissionIdx a tr y else none) ∧
    rtoRecoveryPoint a (tr ++ [.received x m]) =
      (match rtoRecoveryPoint a tr with
       | none => none
       | some rp => if acksNew a q x && le32 rp stAfter.una then none else some rp) := by
  dsimp only
  have hproj : proj (tr ++ [.received x m]) = proj tr ++ [.received x] := proj_snoc_received tr x m
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, ?_⟩
  · conv_lhs => unfold transmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj]; rfl
  · conv_lhs => unfold stalledSince
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj]; rfl
  · conv_lhs => unfold probeTransmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj]; rfl
  · conv_lhs => unfold firstTransmissionIdx
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj]; rfl
  · conv_lhs => unfold rtoRecoveryPoint
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj]
    change (match rtoRecoveryPoint a tr with
      | none => none
      | some rp =>
        if acksNew a (proj tr) x && le32 rp (sndState a (proj tr ++ [Event.received x])).una
        then none else rtoRecoveryPoint a tr) = _
    cases h : rtoRecoveryPoint a tr <;> rfl

theorem probesAnswered_snoc_received_nonzero (a : Agreed) (p : List Event) (x : Rx)
    (hnz : ∀ u, peerAckWindow a (p ++ [.received x]) ≠ some (u, 0)) :
    probesAnswered a (p ++ [.received x]) = false := by
  unfold probesAnswered
  cases h : peerAckWindow a (p ++ [.received x]) with
  | none => rfl
  | some uw =>
    rcases uw with ⟨u, w⟩
    have hw : w ≠ 0 := fun h0 => hnz u (by rw [h, h0])
    have hbf : (w == 0) = false := beq_false_of_ne hw
    simp [hbf]

#print axioms earliestOutstanding_outstanding
#print axioms firstTransmissionIdx_lt_length
#print axioms retrans_obs_snoc_quiet
#print axioms probesAnswered_snoc_cwndReduced
#print axioms lastSend_snoc_nonSent_nonRtt
#print axioms lastSend_snoc_rtt
#print axioms retrans_obs_snoc_timerExpired
#print axioms retrans_obs_snoc_received
#print axioms probesAnswered_snoc_received_nonzero

end TcpLayerTopDataProcRetransObs

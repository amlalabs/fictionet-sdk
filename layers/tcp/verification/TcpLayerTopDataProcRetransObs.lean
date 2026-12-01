import TcpLayerTopDataRfcTick
import TcpProtoSpec.SendStream
import TcpLayerTopTimersUserTimeout
import TcpProtoSpec.ZeroWindow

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

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcRetransObs

variable {Message : Type}

theorem timerResentPosition_snoc_mark_unchanged (a : Agreed) (tr : List (Entry Message))
    (e : Entry Message) (y : UInt32)
    (kind : match e with | .sent _ _ | .received _ _ => False | _ => True) :
    (timerResentPosition a (tr ++ [e]) y).2 = (timerResentPosition a tr y).2 := by
  unfold timerResentPosition
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent _ _ | received _ _ => cases kind
  | _ => rfl

theorem timerResentPosition_snoc_timerExpired (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t : Nat) :
    timerResentPosition a (tr ++ [.timerExpired t]) y =
      let p := proj tr
      ((earliestOutstanding a p).isSome && !zeroWindowRegime a p,
        (timerResentPosition a tr y).2) := by
  unfold timerResentPosition
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem timerResentPosition_snoc_sent (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (x : Tx) (m : SendMore) :
    timerResentPosition a (tr ++ [.sent x m]) y =
      let p := proj tr
      let zeroWindow := zeroWindowRegime a p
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

/-- Timeout recovery activity is a property of the whole send stream. -/
theorem timerResentPosition_active_independent (a : Agreed) (tr : List (Entry Message))
    (first second : UInt32) :
    (timerResentPosition a tr first).1 = (timerResentPosition a tr second).1 := by
  unfold timerResentPosition
  apply List.foldl_rel (r := fun a b : Bool × Bool => a.1 = b.1) rfl
  intro pair _ left right same
  rcases pair with ⟨before, entry⟩
  cases entry <;> first | exact rfl | exact same | exact congrArg (· && _) same

#print axioms timerResentPosition_active_independent

/-! ## General helpers on `earliestOutstanding` and `firstTransmissionIdx` -/

private theorem outstanding_sndStep_sent (a : Agreed) (st : SndState) (p : List Event)
    (x : Tx) (y : UInt32)
    (flight : (st.nxt - st.una).toNat < 2147483648)
    (old : outstanding st y = true) :
    outstanding (sndStep a st (p, .sent x)) y = true := by
  simp only [sndStep, Prod.snd]
  split
  · exact old
  · cases selected : st.iss with
    | none => simp [outstanding, selected] at old
    | some iss =>
      simp only [selected]
      split
      · rename_i forward
        have hop := (TcpProtoSpec.SendStream.lt32_iff _ _).mp forward
        have split := TcpProtoSpec.SendStream.u32_sub_add_split st.una st.nxt (x.seg.header.seq + UInt32.ofNat x.seg.segLen)
        have grows : (st.nxt - st.una).toNat ≤
            (x.seg.header.seq + UInt32.ofNat x.seg.segLen - st.una).toNat := by
          rw [Nat.mod_eq_of_lt (by omega)] at split
          omega
        simp only [outstanding, selected, Option.isSome_some, Bool.true_and] at old ⊢
        rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at old ⊢
        exact lt_of_lt_of_le old grows
      · simpa only [outstanding, selected] using old

theorem timerResentPosition_outstanding {net : Network} {cfg : LocalConfig} (a : Agreed) :
    ∀ (tr : List (Entry Message)), ShapeOk tr →
      (∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) →
      ∀ y, (timerResentPosition a tr y).2 = true →
        outstanding (sndState a (proj tr)) y = true := by
  refine TcpProtoSpec.SendStream.snoc_induct (by intro _ _ _ h; cases h) ?_
  intro tr e induction shape events y marked
  have shape_before : ShapeOk tr := fun entry member =>
    shape entry (List.mem_append_left _ member)
  have events_before : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe := by
    intro pe member
    rw [TcpProtoSpec.SendStream.proj_append] at events
    exact events pe (TcpProtoSpec.SendStream.withPrefix_append_mem member)
  have prior := induction shape_before events_before y
  have last_shape := shape e (List.mem_append_right _ (List.mem_singleton_self _))
  cases e with
  | sent x m =>
    rw [timerResentPosition_snoc_sent] at marked
    dsimp only at marked
    have old_out : outstanding (sndState a (proj tr)) y = true := by
      rcases (Bool.or_eq_true _ _ |>.mp marked) with old | new
      · exact prior old
      · have retrans := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp new).1).2
        exact (Bool.and_eq_true _ _ |>.mp retrans).2
    have selected : (sndState a (proj tr)).iss.isSome = true :=
      (Bool.and_eq_true _ _ |>.mp old_out).1
    have flight := TcpProtoSpec.SendStream.sndFlight_lt_half_of_eventOk events_before selected
    have step := outstanding_sndStep_sent a _ (proj tr) x y flight old_out
    simpa only [TcpProtoSpec.SendStream.proj_snoc, Entry.event?, Option.toList_some,
      sndState, withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] using step
  | received x m =>
    rw [timerResentPosition_snoc_received] at marked
    have out := (Bool.and_eq_true _ _ |>.mp marked).2
    simpa only [TcpProtoSpec.SendStream.proj_snoc, Entry.event?, Option.toList_some] using out
  | wire ev =>
    rw [timerResentPosition_snoc_mark_unchanged a tr (.wire ev) y trivial] at marked
    have out := prior marked
    cases ev with
    | sent _ | received _ => cases last_shape
    | _ =>
      simpa only [TcpProtoSpec.SendStream.proj_snoc, Entry.event?, Option.toList_some,
        sndState, withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
        sndStep] using out
  | user t call =>
    rw [timerResentPosition_snoc_mark_unchanged a tr (.user t call) y trivial] at marked
    have out := prior marked
    cases call <;>
      simpa only [TcpProtoSpec.SendStream.proj_snoc, Entry.event?, Option.toList_some,
        Option.toList_none, List.append_nil, sndState, withPrefix_snoc,
        List.foldl_append, List.foldl_cons, List.foldl_nil, sndStep] using out
  | _ =>
    rw [timerResentPosition_snoc_mark_unchanged a tr _ y trivial] at marked
    simpa only [TcpProtoSpec.SendStream.proj_snoc, Entry.event?, Option.toList_none,
      List.append_nil] using prior marked

theorem timerResentPosition_unmarked_of_not_outstanding {net : Network} {cfg : LocalConfig}
    (a : Agreed) (tr : List (Entry Message)) (shape : ShapeOk tr)
    (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) (y : UInt32)
    (not_outstanding : outstanding (sndState a (proj tr)) y = false) :
    (timerResentPosition a tr y).2 = false := by
  cases mark : (timerResentPosition a tr y).2
  · rfl
  · have out := timerResentPosition_outstanding a tr shape events y mark
    rw [not_outstanding] at out
    cases out

theorem timerResentPosition_snoc_sent_unmarked_of_new_position {net : Network} {cfg : LocalConfig}
    (a : Agreed) (tr : List (Entry Message)) (shape : ShapeOk tr)
    (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (x : Tx) (m : SendMore) (y : UInt32)
    (not_outstanding : outstanding (sndState a (proj tr)) y = false) :
    (timerResentPosition a (tr ++ [.sent x m]) y).2 = false := by
  rw [timerResentPosition_snoc_sent]
  have old := timerResentPosition_unmarked_of_not_outstanding a tr shape events y not_outstanding
  simp [old, retransmits, not_outstanding]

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
    probesAnswered a (p ++ [.cwndReduced t]) = probesAnswered a p :=
  TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx a p (.cwndReduced t)
    (fun _ eq => by cases eq) (fun _ eq => by cases eq)

/-- A received segment without SYN whose ACK does not pass SND.UNA leaves `established` as it
was: the peer's SYN is unchanged and the ACK advances nothing, so the acknowledgment of our SYN
is unchanged (RFC 9293 section 3.10.7.4: only SND.UNA < SEG.ACK acknowledges new data). -/
theorem established_snoc_rx_noadv (a : Agreed) (p : List Event) (x : Rx)
    (hsyn : x.seg.header.flags.syn = false)
    (hnoadv : lt32 (sndState a p).una x.seg.header.ack = false) :
    established a (p ++ [.received x]) = established a p := by
  have hps : peerSyn (p ++ [.received x]) = peerSyn p := by
    unfold peerSyn rxs
    rw [List.filterMap_append, List.find?_append]
    simp [Event.rx?, Segment.isSyn, hsyn]
  have hsa : (sndState a (p ++ [.received x])).synAcked = (sndState a p).synAcked := by
    rw [TcpProtoSpec.ZeroWindow.sndState_append]
    unfold sndStep
    simp only
    split
    · simp [hnoadv]
    · split <;> rfl
  unfold established
  rw [hps, hsa]

/-- A received segment without SYN whose ACK field is SND.UNA leaves
`established` as it was (`established_snoc_rx_noadv`). -/
theorem established_snoc_rx_at_una (a : Agreed) (p : List Event) (x : Rx)
    (hsyn : x.seg.header.flags.syn = false) (hak : x.seg.header.ack = (sndState a p).una) :
    established a (p ++ [.received x]) = established a p :=
  established_snoc_rx_noadv a p x hsyn (by rw [hak]; exact TcpProtoSpec.SendStream.lt32_self _)

/-- RFC 6298 5.7's re-initialisation does not happen at a received segment
without SYN whose ACK field is SND.UNA. -/
theorem synRtoReinit_rx_false_of_una (p : RtoProfile) (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (hsyn : x.seg.header.flags.syn = false)
    (hak : x.seg.header.ack = (sndState a (proj tr)).una) :
    synRtoReinit p a tr (.received x m) = false := by
  have hproj : proj (tr ++ [Entry.received x m]) = proj tr ++ [.received x] := by
    simp [proj, List.filterMap_append, Entry.event?]
  unfold synRtoReinit
  rw [hproj, established_snoc_rx_at_una a (proj tr) x hsyn hak]
  cases (rtoAfter p a tr).shortSyn <;> cases established a (proj tr) <;> rfl

theorem lastSend_snoc_nonSent_nonRtt (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (e : Entry Message) (y : UInt32)
    (hkind : (match e with | .sent _ _ | .rtt _ _ => False | _ => True))
    (hno : (match e with | .received _ _ => synRtoReinit p a tr e = false | _ => True)) :
    lastSend p a (tr ++ [e]) y = lastSend p a tr y := by
  conv_lhs => unfold lastSend
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent _ _ | rtt _ _ => cases hkind
  | received _ _ => dsimp only; rw [show synRtoReinit p a tr _ = false from hno]; all_goals rfl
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
       else match deferredRtoOrigin a tr with
         | some o =>
           match rtoRecoveryPoint a tr with
           | none => some (o.seq + 1)
           | some rp => some (if lt32 rp (o.seq + 1) then o.seq + 1 else rp)
         | none => rtoRecoveryPoint a tr) ∧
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
       else match deferredRtoOrigin a tr with
         | some o =>
           match rtoRecoveryPoint a tr with
           | none => some (o.seq + 1)
           | some rp => some (if lt32 rp (o.seq + 1) then o.seq + 1 else rp)
         | none => rtoRecoveryPoint a tr) := by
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
        zeroWindowRegime a q ||
        zeroWindowRegime a qAfter
      if !outstanding stAfter y then none
      else if (stBefore.una != stAfter.una) || (x.seg.header.flags.ack && x.d.action == .process && zeroNow) then some x.t
      else stalledSince a tr y) ∧
    (∀ y, probeTransmissions a (tr ++ [.received x m]) y =
      let zeroNow :=
        zeroWindowRegime a q ||
        zeroWindowRegime a qAfter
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

#print axioms earliestOutstanding_outstanding
#print axioms timerResentPosition_outstanding
#print axioms timerResentPosition_unmarked_of_not_outstanding
#print axioms timerResentPosition_snoc_sent_unmarked_of_new_position
#print axioms firstTransmissionIdx_lt_length
#print axioms retrans_obs_snoc_quiet
#print axioms probesAnswered_snoc_cwndReduced
#print axioms lastSend_snoc_nonSent_nonRtt
#print axioms lastSend_snoc_rtt
#print axioms retrans_obs_snoc_timerExpired
#print axioms retrans_obs_snoc_received

end TcpLayerTopDataProcRetransObs

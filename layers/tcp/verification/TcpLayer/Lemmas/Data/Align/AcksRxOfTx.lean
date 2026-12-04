import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SendStream
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Data.Align.RecReadsPrefixProtoAlign

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopDataAgreedIndep TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataAlign

variable {Message : Type}

private theorem withPrefixAux_append (acc xs ys : List Event) :
    withPrefixAux acc (xs ++ ys) = withPrefixAux acc xs ++ withPrefixAux (acc ++ xs) ys := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons a t ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

private theorem withPrefix_append (xs ys : List Event) :
    withPrefix (xs ++ ys) = withPrefix xs ++ withPrefixAux xs ys := by
  simpa [withPrefix] using withPrefixAux_append [] xs ys

theorem ProtoEquiv.sndState_core_eq (a₁ a₂ : Agreed) {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) :
    (sndState a₁ p₁).iss = (sndState a₂ p₂).iss ∧
    (sndState a₁ p₁).nxt = (sndState a₂ p₂).nxt ∧
    (sndState a₁ p₁).una = (sndState a₂ p₂).una ∧
    (sndState a₁ p₁).synAcked = (sndState a₂ p₂).synAcked := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, -⟩
  · exact sndState_core_agreed_indep a₁ a₂ p₁
  · subst h1; subst h2
    induction tail using List.reverseRecOn with
    | nil =>
      simp [sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
    | append_singleton pre e ih =>
      obtain ⟨hiss, hnxt, huna, hsyn⟩ := ih
      have hs1 : Event.received y₁ :: (pre ++ [e]) = (Event.received y₁ :: pre) ++ [e] := rfl
      have hs2 : Event.received y₂ :: (pre ++ [e]) = (Event.received y₂ :: pre) ++ [e] := rfl
      rw [hs1, hs2]
      unfold sndState at hiss hnxt huna hsyn ⊢
      rw [withPrefix_append, withPrefix_append, List.foldl_append, List.foldl_append]
      simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, sndStep]
      generalize (withPrefix (Event.received y₁ :: pre)).foldl (sndStep a₁) SndState.init = s₁ at hiss hnxt huna hsyn ⊢
      generalize (withPrefix (Event.received y₂ :: pre)).foldl (sndStep a₂) SndState.init = s₂ at hiss hnxt huna hsyn ⊢
      cases e with
      | sent t =>
        have hka : keepAliveForm s₁ t.seg = keepAliveForm s₂ t.seg := by
          unfold keepAliveForm; rw [hsyn, huna, hnxt]
        dsimp only; rw [hka]
        by_cases hkr : (t.seg.header.flags.rst || keepAliveForm s₂ t.seg) = true
        · simp only [hkr, ↓reduceIte]; exact ⟨hiss, hnxt, huna, hsyn⟩
        · simp only [hkr, Bool.false_eq_true, ↓reduceIte]
          cases h2s : s₂.iss with
          | none =>
            rw [h2s] at hiss; simp only [hiss, h2s]
            by_cases hsyn_seg : t.seg.isSyn = true
            · simp only [hsyn_seg, ↓reduceIte]; exact ⟨by simp, by simp, by simp, hsyn⟩
            · simp only [hsyn_seg, Bool.false_eq_true, ↓reduceIte]; exact ⟨by simp [hiss, h2s], hnxt, huna, hsyn⟩
          | some i =>
            rw [h2s] at hiss; simp only [hiss, h2s]; exact ⟨by simp [hiss, h2s], by simp [hnxt], huna, hsyn⟩
      | received r =>
        dsimp only; rw [hiss]
        by_cases hproc : (r.d.action == .process && r.seg.header.flags.ack && s₂.iss.isSome) = true
        · simp only [hproc, ↓reduceIte]; exact ⟨by simp [hiss], hnxt, by simp [huna, hnxt], by simp [hsyn, huna, hnxt]⟩
        · simp only [hproc, Bool.false_eq_true, ↓reduceIte]
          by_cases hi1 : (r.d.action == .process && r.seg.isInitialSyn && s₂.iss.isSome && s₁.wnd.isNone) = true <;>
          by_cases hi2 : (r.d.action == .process && r.seg.isInitialSyn && s₂.iss.isSome && s₂.wnd.isNone) = true <;>
          simp only [hi1, hi2, Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨by simp [hiss], hnxt, huna, hsyn⟩
      | _ => exact ⟨hiss, hnxt, huna, hsyn⟩

theorem ProtoEquiv.established_eq (a₁ a₂ : Agreed) {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) :
    established a₁ p₁ = established a₂ p₂ := by
  unfold established
  rw [h.peerSyn_isSome_eq, (h.sndState_core_eq a₁ a₂).2.2.2]

theorem ProtoEquiv.sentAcks_eq {net₁ net₂ : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂)
    (he₁ : ∀ pe ∈ withPrefix p₁, EventOk net₁ cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p₂, EventOk net₂ cfg a₂ pe) :
    sentAcks a₁ p₁ = sentAcks a₂ p₂ := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, _, _, ha, hd1, hd2, _, _⟩
  · induction p₁ using List.reverseRecOn with
    | nil => rfl
    | append_singleton pre e ih =>
      have he₁_pre : ∀ pe ∈ withPrefix pre, EventOk net₁ cfg a₁ pe := fun pe hpe =>
        he₁ pe (by rw [withPrefix_append]; exact List.mem_append_left _ hpe)
      have he₂_pre : ∀ pe ∈ withPrefix pre, EventOk net₂ cfg a₂ pe := fun pe hpe =>
        he₂ pe (by rw [withPrefix_append]; exact List.mem_append_left _ hpe)
      have hpre := ih he₁_pre he₂_pre
      unfold sentAcks at hpre ⊢
      rw [withPrefix_append, List.foldl_append, List.foldl_append]
      simp only [withPrefixAux, List.foldl_cons, List.foldl_nil]
      rw [hpre]
      cases e with
      | sent t =>
        dsimp only
        split
        · by_cases hsyn : t.seg.isSyn = true
          · simp [hsyn]
          · have hsyn_f : t.seg.isSyn = false := Bool.eq_false_iff.mpr hsyn
            have hf_syn : t.seg.header.flags.syn = false := by
              unfold Segment.isSyn at hsyn_f; exact hsyn_f
            have h1w := sendWindow_of_eventOk
              (he₁ (pre, .sent t) (by rw [withPrefix_append]; simp [withPrefixAux])) hf_syn
            have h2w := sendWindow_of_eventOk
              (he₂ (pre, .sent t) (by rw [withPrefix_append]; simp [withPrefixAux])) hf_syn
            have hmul := div_pow2_eq_imp_mul_eq t.loc.rcvWnd
              (rcvShiftNow a₁ pre) (rcvShiftNow a₂ pre)
              t.seg.header.window.toNat h1w.symm h2w.symm
            simp [hsyn_f, hmul]
        · rfl
      | _ => rfl
  · subst h1; subst h2
    induction tail using List.reverseRecOn with
    | nil => simp [sentAcks, withPrefix, withPrefixAux]
    | append_singleton pre e ih =>
      have he₁_pre : ∀ pe ∈ withPrefix (.received y₁ :: pre), EventOk net₁ cfg a₁ pe := by
        intro pe hpe; apply he₁
        have hs : .received y₁ :: (pre ++ [e]) = (.received y₁ :: pre) ++ [e] := rfl
        rw [hs, withPrefix_append]; exact List.mem_append_left _ hpe
      have he₂_pre : ∀ pe ∈ withPrefix (.received y₂ :: pre), EventOk net₂ cfg a₂ pe := by
        intro pe hpe; apply he₂
        have hs : .received y₂ :: (pre ++ [e]) = (.received y₂ :: pre) ++ [e] := rfl
        rw [hs, withPrefix_append]; exact List.mem_append_left _ hpe
      have hpre := ih he₁_pre he₂_pre
      have hs1 : .received y₁ :: (pre ++ [e]) = (.received y₁ :: pre) ++ [e] := rfl
      have hs2 : .received y₂ :: (pre ++ [e]) = (.received y₂ :: pre) ++ [e] := rfl
      rw [hs1, hs2]
      unfold sentAcks at hpre ⊢
      rw [withPrefix_append, withPrefix_append, List.foldl_append, List.foldl_append]
      simp only [withPrefixAux, List.foldl_cons, List.foldl_nil]
      rw [hpre]
      cases e with
      | sent t =>
        dsimp only
        split
        · by_cases hsyn : t.seg.isSyn = true
          · simp [hsyn]
          · have hsyn_f : t.seg.isSyn = false := Bool.eq_false_iff.mpr hsyn
            have hf_syn : t.seg.header.flags.syn = false := by
              unfold Segment.isSyn at hsyn_f; exact hsyn_f
            have h1w := sendWindow_of_eventOk
              (he₁ (.received y₁ :: pre, .sent t) (by rw [hs1, withPrefix_append]; simp [withPrefixAux])) hf_syn
            have h2w := sendWindow_of_eventOk
              (he₂ (.received y₂ :: pre, .sent t) (by rw [hs2, withPrefix_append]; simp [withPrefixAux])) hf_syn
            have hmul := div_pow2_eq_imp_mul_eq t.loc.rcvWnd
              (rcvShiftNow a₁ (.received y₁ :: pre)) (rcvShiftNow a₂ (.received y₂ :: pre))
              t.seg.header.window.toNat h1w.symm h2w.symm
            simp [hsyn_f, hmul]
        · rfl
      | received r =>
        dsimp only
        have hps : (peerSyn (.received y₁ :: pre)).isSome = (peerSyn (.received y₂ :: pre)).isSome := by
          unfold peerSyn rxs
          change ((y₁ :: List.filterMap Event.rx? pre).find? _).isSome =
            ((y₂ :: List.filterMap Event.rx? pre).find? _).isSome
          have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [ha]
          simp only [List.find?_cons, hseg, hd1, hd2]
          split <;> rfl
        rw [hps]
      | _ => rfl

private theorem receiveState_eq_of_eq {net₁ net₂ : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {p : List Event}
    (he₁ : ∀ pe ∈ withPrefix p, EventOk net₁ cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p, EventOk net₂ cfg a₂ pe) :
    receiveState a₁ p = receiveState a₂ p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre e ih =>
    have he₁_pre : ∀ pe ∈ withPrefix pre, EventOk net₁ cfg a₁ pe := fun pe hpe =>
      he₁ pe (by rw [withPrefix_append]; exact List.mem_append_left _ hpe)
    have he₂_pre : ∀ pe ∈ withPrefix pre, EventOk net₂ cfg a₂ pe := fun pe hpe =>
      he₂ pe (by rw [withPrefix_append]; exact List.mem_append_left _ hpe)
    have hpre := ih he₁_pre he₂_pre
    unfold receiveState at hpre ⊢
    rw [withPrefix_append, List.foldl_append, List.foldl_append]
    simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, receiveStep]
    rw [hpre]
    cases e with
    | received r =>
      dsimp only
      unfold receiveArrival receivePositions
      rw [(ProtoEquiv.refl pre).sentAcks_eq he₁_pre he₂_pre, established_agreed_indep a₁ a₂]
    | _ => rfl

theorem withPrefix_take_subset (p : List Event) (i : Nat) :
    ∀ pe ∈ withPrefix (p.take i), pe ∈ withPrefix p := by
  intro pe hpe
  have hsplit : p = p.take i ++ p.drop i := (List.take_append_drop i p).symm
  rw [hsplit, withPrefix_append]
  exact List.mem_append_left _ hpe

private theorem lt32_self_false (x : UInt32) : lt32 x x = false := by
  have h := TcpProtoSpec.SendStream.lt32_pos x (a := 0) (b := 0) (Nat.le_refl _) (by omega)
  simpa using h

theorem withPrefix_getElem?_mem {p : List Event} {i : Nat} {e : Event}
    (hi : p[i]? = some e) : (p.take i, e) ∈ withPrefix p := by
  have hlt : i < p.length := (List.getElem?_eq_some_iff.mp hi).1
  have hsp : p = p.take i ++ e :: p.drop (i + 1) := by
    have h1 := (List.take_append_drop i p).symm
    have h2 : p.drop i = e :: p.drop (i + 1) := List.drop_eq_getElem_cons hlt ▸ by
      have hg := List.getElem?_eq_getElem hlt
      rw [hi] at hg; cases hg; rfl
    rw [h2] at h1; exact h1
  have h0 : (p.take i, e) ∈ withPrefix (p.take i ++ e :: p.drop (i + 1)) := by
    rw [withPrefix_append]; exact List.mem_append_right _ (by simp [withPrefixAux])
  rwa [← hsp] at h0

private theorem synAcked_mono (a : Agreed) (p₁ p₂ : List Event)
    (h : (sndState a p₁).synAcked = true) : (sndState a (p₁ ++ p₂)).synAcked = true := by
  induction p₂ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton pre e ih =>
    rw [← List.append_assoc]
    unfold sndState at ih ⊢
    rw [withPrefix_append, List.foldl_append]
    simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, sndStep]
    generalize (withPrefix (p₁ ++ pre)).foldl (sndStep a) SndState.init = s at ih ⊢
    cases e with
    | sent t =>
      dsimp only
      split
      · exact ih
      · cases s.iss with
        | none => by_cases hsyn : t.seg.isSyn = true <;> simp [hsyn, ih]
        | some _ => dsimp only; exact ih
    | received r =>
      dsimp only
      split
      · simp [ih]
      · split <;> exact ih
    | _ => exact ih

private theorem receiveState_reopen_rel {net₁ net₂ : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {y₁ y₂ : Rx} {tail : List Event}
    (ht : y₁.t = y₂.t) (hb : y₁.bytes = y₂.bytes) (ha : y₁.arrival = y₂.arrival)
    (hd1 : y₁.d.action = .process) (hd2 : y₂.d.action = .process)
    (hq1 : y₁.d.queued = []) (hf1 : y₁.seg.header.flags.fin = false)
    (he₁ : ∀ pe ∈ withPrefix (.received y₁ :: tail), EventOk net₁ cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix (.received y₂ :: tail), EventOk net₂ cfg a₂ pe) :
    ReopenRxRel a₂ y₂ (receiveState a₁ (.received y₁ :: tail)) (receiveState a₂ (.received y₂ :: tail)) := by
  have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [ha]
  have hf2 : y₂.seg.header.flags.fin = false := by rw [← hseg]; exact hf1
  obtain ⟨hsyn1, hv1⟩ := reopen_syn_isSyn_and_verdict
    (he₁ ([], .received y₁) (by simp [withPrefix, withPrefixAux])) hd1
  obtain ⟨hsyn2, hv2⟩ := reopen_syn_isSyn_and_verdict
    (he₂ ([], .received y₂) (by simp [withPrefix, withPrefixAux])) hd2
  induction tail using List.reverseRecOn with
  | nil =>
    have hrq₂ : ReceiveQueueOk a₂ [] y₂ :=
      (he₂ ([], .received y₂) (by simp [withPrefix, withPrefixAux])).2.2.2.2.2.2.2.2.2.2.2.1
    have hq2_sub : ∀ z ∈ y₂.d.queued, z ∈ receivePositions a₂ [] y₂ := by
      intro z hz
      unfold ReceiveQueueOk receiveState receiveArrival at hrq₂
      simp only [withPrefix, withPrefixAux, List.foldl_nil, Rx.taken, hd2, hv2, beq_self_eq_true,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none, hf2,
        Bool.false_and, List.nil_append] at hrq₂
      have hm := hrq₂ z hz
      exact (List.mem_filter.mp (List.mem_filter.mp hm).1).1
    right; left
    refine ⟨{ next := y₁.seg.header.seq + 1, queued := [], fin := none, finDone := false },
      { next := y₂.seg.header.seq + 1, queued := y₂.d.queued, fin := none, finDone := false },
      ?_, ?_, by rw [hseg], rfl, rfl, rfl, rfl, rfl, hq2_sub⟩
    · simp [receiveState, withPrefix, withPrefixAux, receiveStep, receiveArrival, Rx.taken,
        hd1, hv1, hf1, hq1, established, sndState, sndStep, SndState.init, ourFinSeq, txs]
    · simp [receiveState, withPrefix, withPrefixAux, receiveStep, receiveArrival, Rx.taken,
        hd2, hv2, hf2, established, sndState, sndStep, SndState.init, ourFinSeq, txs]
  | append_singleton pre e ih =>
    have hs1 : Event.received y₁ :: (pre ++ [e]) = (Event.received y₁ :: pre) ++ [e] := rfl
    have hs2 : Event.received y₂ :: (pre ++ [e]) = (Event.received y₂ :: pre) ++ [e] := rfl
    have he₁_pre : ∀ pe ∈ withPrefix (.received y₁ :: pre), EventOk net₁ cfg a₁ pe := fun pe hpe =>
      he₁ pe (by rw [hs1, withPrefix_append]; exact List.mem_append_left _ hpe)
    have he₂_pre : ∀ pe ∈ withPrefix (.received y₂ :: pre), EventOk net₂ cfg a₂ pe := fun pe hpe =>
      he₂ pe (by rw [hs2, withPrefix_append]; exact List.mem_append_left _ hpe)
    have hrel := ih he₁_pre he₂_pre
    have hpeq_pre : ProtoEquiv (.received y₁ :: pre) (.received y₂ :: pre) :=
      Or.inr ⟨y₁, y₂, pre, rfl, rfl, ht, hb, ha, hd1, hd2, hq1, hf1⟩
    rw [hs1, hs2]
    unfold receiveState at hrel ⊢
    rw [withPrefix_append, withPrefix_append, List.foldl_append, List.foldl_append]
    simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, receiveStep]
    cases e with
    | sent tx =>
      rcases hrel with h_eq | ⟨s₁, s₂, hq₁, hq₂, hnx, hqu1, hfn1, hfn2, hfd1, hfd2, hsub2⟩ | ⟨s₁, s₂, hq₁, hq₂, hne⟩
      · left; rw [h_eq]
      · right; left
        rw [hq₁, hq₂]
        exact ⟨_, _, rfl, rfl, hnx, by simp [hqu1], hfn1, hfn2, hfd1, hfd2,
          fun z hz => hsub2 z (List.mem_filter.mp hz).1⟩
      · right; right; rw [hq₁, hq₂]; exact ⟨_, _, rfl, rfl, hne⟩
    | received r =>
      have hro₁ : RecvOk net₁ cfg a₁ (.received y₁ :: pre) r :=
        (he₁ (.received y₁ :: pre, .received r) (by rw [hs1, withPrefix_append]; simp [withPrefixAux])).2.2.2.2.2.2
      have hro₂ : RecvOk net₂ cfg a₂ (.received y₂ :: pre) r :=
        (he₂ (.received y₂ :: pre, .received r) (by rw [hs2, withPrefix_append]; simp [withPrefixAux])).2.2.2.2.2.2
      have hsa := hpeq_pre.sentAcks_eq he₁_pre he₂_pre
      have hest := (hpeq_pre.append_right [.received r]).established_eq a₁ a₂
      have hps : (peerSyn (.received y₁ :: pre)).isNone = (peerSyn (.received y₂ :: pre)).isNone := by
        have h1 : (peerSyn (.received y₁ :: pre)).isSome = true := by
          unfold peerSyn rxs; change ((y₁ :: List.filterMap Event.rx? pre).find? _).isSome = true
          simp [List.find?_cons, hsyn1, hd1]
        have h2 : (peerSyn (.received y₂ :: pre)).isSome = true := by
          unfold peerSyn rxs; change ((y₂ :: List.filterMap Event.rx? pre).find? _).isSome = true
          simp [List.find?_cons, hsyn2, hd2]
        cases hp1 : peerSyn (.received y₁ :: pre) <;> cases hp2 : peerSyn (.received y₂ :: pre)
        · rfl
        · rw [hp1] at h1; cases h1
        · rw [hp2] at h2; cases h2
        · rfl
      have hadd : receivePositions a₁ (.received y₁ :: pre) r = receivePositions a₂ (.received y₂ :: pre) r := by
        have hos : ourSyns (.received y₁ :: pre) = ourSyns (.received y₂ :: pre) := rfl
        unfold receivePositions; rw [hps, hos, hsa]
      have hpsS := hpeq_pre.peerSyn_isSome_eq
      have hfs : ourFinSeq (.received y₁ :: pre) = ourFinSeq (.received y₂ :: pre) := rfl
      rcases hrel with h_eq | ⟨s₁, s₂, hq₁, hq₂, hnx, hqu1, hfn1, hfn2, hfd1, hfd2, hsub2⟩ | ⟨s₁, s₂, hq₁, hq₂, hne⟩
      · left; rw [h_eq]; simp only [receiveArrival, hadd, hest, hpsS, hfs]
      · rw [hq₁, hq₂]
        by_cases htk : r.taken = true
        · simp only [receiveArrival, htk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.getD_some, hfd1, hfd2, hfn1, hfn2, hadd, hest, hnx, Option.map_some]
          let positions := receivePositions a₂ (.received y₂ :: pre) r
          let finPosition := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
          let offersFin := r.seg.header.flags.fin && positions.contains finPosition
          let finOpt := if offersFin then some finPosition else none
          let retained (next : UInt32) :=
            if offersFin && (finOpt != none) && !finOpt.any (fun f => lt32 f next) &&
                !r.d.queued.contains finPosition then none
            else finOpt
          have hstep_rel : ∀ (n₁ n₂ : UInt32) (qd : List UInt32),
              ReopenRxRel a₂ y₂
                (some { next := n₁, queued := qd,
                        fin := (retained n₁).filter (fun f => finOpt.any (fun f => lt32 f n₁) || qd.contains f),
                        finDone := finOpt.any (fun f => lt32 f n₁) })
                (some { next := n₂, queued := qd,
                        fin := (retained n₂).filter (fun f => finOpt.any (fun f => lt32 f n₂) || qd.contains f),
                        finDone := finOpt.any (fun f => lt32 f n₂) }) := by
            intro n₁ n₂ qd
            by_cases heqn : n₁ = n₂
            · subst heqn; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, heqn⟩)
          exact hstep_rel _ _ _
        · have htk_f : r.taken = false := Bool.eq_false_iff.mpr htk
          left
          unfold receiveArrival
          simp only [htk_f, Bool.not_false, ↓reduceIte, Option.map_some]
          congr 1; cases s₁; cases s₂
          simp only at hnx hfn1 hfn2 hfd1 hfd2
          subst hnx; subst hfn1; subst hfn2; subst hfd1; subst hfd2; rfl
      · exfalso
        have hsy1 := synced_cons_syn a₁ hsyn1 hd1 pre
        have hsy2 := synced_cons_syn a₂ hsyn2 hd2 pre
        have hrn1 := (hro₁.2.2.2.2.2.2.2.2.2.2 hsy1).2.1
        have hrn2 := (hro₂.2.2.2.2.2.2.2.2.2.2 hsy2).2.1
        unfold RcvNxtOk receiveState at hrn1 hrn2
        rw [hq₁] at hrn1; rw [hq₂] at hrn2
        exact hne (hrn1.symm.trans hrn2)
    | _ => exact hrel

theorem ProtoEquiv.needsAck_imp {net₁ net₂ : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) (i : Nat) (r₁ r₂ : Rx)
    (hi₁ : p₁[i]? = some (.received r₁)) (hi₂ : p₂[i]? = some (.received r₂))
    (he₁ : ∀ pe ∈ withPrefix p₁, EventOk net₁ cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p₂, EventOk net₂ cfg a₂ pe)
    (hneeds : needsAck a₁ (p₁.take i) r₁ = true) :
    needsAck a₂ (p₂.take i) r₂ = true := by
  have h1 : ∀ pe ∈ withPrefix (p₁.take i), EventOk net₁ cfg a₁ pe :=
    fun pe hpe => he₁ pe (withPrefix_take_subset p₁ i pe hpe)
  have h2 : ∀ pe ∈ withPrefix (p₂.take i), EventOk net₂ cfg a₂ pe :=
    fun pe hpe => he₂ pe (withPrefix_take_subset p₂ i pe hpe)
  rcases h with rfl | ⟨y₁, y₂, tail, hp1, hp2, ht, hb, ha, hd1, hd2, hq1, hf1⟩
  · rw [hi₁] at hi₂; cases hi₂
    have hrs := receiveState_eq_of_eq h1 h2
    have hsa := (ProtoEquiv.refl (p₁.take i)).sentAcks_eq h1 h2
    have hest := established_agreed_indep a₁ a₂ (p₁.take i ++ [.received r₁])
    unfold needsAck receiveArrival receivePositions at hneeds ⊢
    rwa [hrs, hsa, hest] at hneeds
  · subst hp1; subst hp2
    cases i with
    | zero =>
      simp at hi₁; subst hi₁
      have hest0 : established a₁ [.received y₁] = false := by
        simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
      simp only [List.take_zero, List.nil_append, needsAck, receiveState, receiveArrival, withPrefix,
        withPrefixAux, List.foldl_nil, Option.map_none, Option.getD_none, hest0,
        show (ourFinSeq ([] : List Event)).isSome = false from rfl, Bool.and_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hneeds
      cases htk : y₁.taken <;> simp [htk, lt32_self_false] at hneeds
    | succ k =>
      simp at hi₁ hi₂; rw [hi₁] at hi₂; cases hi₂
      have htk1 : (Event.received y₁ :: tail).take (k + 1) = .received y₁ :: tail.take k := rfl
      have htk2 : (Event.received y₂ :: tail).take (k + 1) = .received y₂ :: tail.take k := rfl
      rw [htk1] at h1 hneeds; rw [htk2] at h2 ⊢
      have hpeq_tk : ProtoEquiv (.received y₁ :: tail.take k) (.received y₂ :: tail.take k) :=
        Or.inr ⟨y₁, y₂, tail.take k, rfl, rfl, ht, hb, ha, hd1, hd2, hq1, hf1⟩
      have hrel := receiveState_reopen_rel ht hb ha hd1 hd2 hq1 hf1 h1 h2
      have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [ha]
      obtain ⟨hsyn1, _⟩ := reopen_syn_isSyn_and_verdict
        (he₁ ([], .received y₁) (by simp [withPrefix, withPrefixAux])) hd1
      have hsyn2 : y₂.seg.isSyn = true := by rw [← hseg]; exact hsyn1
      have hsa := hpeq_tk.sentAcks_eq h1 h2
      have hest := (hpeq_tk.append_right [.received r₁]).established_eq a₁ a₂
      have hps : (peerSyn (.received y₁ :: tail.take k)).isNone =
          (peerSyn (.received y₂ :: tail.take k)).isNone := by
        have hp1s : (peerSyn (.received y₁ :: tail.take k)).isSome = true := by
          unfold peerSyn rxs; change ((y₁ :: List.filterMap Event.rx? (tail.take k)).find? _).isSome = true
          simp [List.find?_cons, hsyn1, hd1]
        have hp2s : (peerSyn (.received y₂ :: tail.take k)).isSome = true := by
          unfold peerSyn rxs; change ((y₂ :: List.filterMap Event.rx? (tail.take k)).find? _).isSome = true
          simp [List.find?_cons, hsyn2, hd2]
        cases h1' : peerSyn (.received y₁ :: tail.take k) <;>
        cases h2' : peerSyn (.received y₂ :: tail.take k)
        · rfl
        · rw [h1'] at hp1s; cases hp1s
        · rw [h2'] at hp2s; cases hp2s
        · rfl
      have hadd : receivePositions a₁ (.received y₁ :: tail.take k) r₁ =
          receivePositions a₂ (.received y₂ :: tail.take k) r₁ := by
        have hos : ourSyns (.received y₁ :: tail.take k) = ourSyns (.received y₂ :: tail.take k) := rfl
        unfold receivePositions; rw [hps, hos, hsa]
      have hpsS := hpeq_tk.peerSyn_isSome_eq
      have hfs : ourFinSeq (.received y₁ :: tail.take k) = ourFinSeq (.received y₂ :: tail.take k) :=
        rfl
      rcases hrel with h_eq | ⟨s₁, s₂, hq₁, hq₂, hnx, hqu1, hfn1, hfn2, hfd1, hfd2, hsub2⟩ | ⟨s₁, s₂, hq₁, hq₂, hne⟩
      · unfold needsAck receiveArrival at hneeds ⊢
        rwa [h_eq, hadd, hest, hpsS, hfs] at hneeds
      · unfold needsAck at hneeds ⊢
        have htk_r : r₁.taken = true := (Bool.and_eq_true _ _ |>.mp hneeds).1
        rw [hq₁] at hneeds; rw [hq₂]
        simp only [htk_r, Bool.true_and, receiveArrival, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Option.getD_some, Option.map_some, hfd1, hfd2, hfn1, hfn2, hadd, hest,
          hpsS, hfs, hnx, hqu1, List.nil_append] at hneeds ⊢
        by_cases hest_t : (established a₂ ((.received y₂ :: tail.take k) ++ [.received r₁]) ||
            ((peerSyn (.received y₂ :: tail.take k)).isSome &&
              (ourFinSeq (.received y₂ :: tail.take k)).isSome)) = true
        · simp only [hest_t, ↓reduceIte] at hneeds ⊢
          generalize hadd_def : receivePositions a₂ (.received y₂ :: tail.take k) r₁ = add at hneeds ⊢
          let finOpt := if r₁.seg.header.flags.fin && add.contains
              (r₁.seg.header.seq + UInt32.ofNat (r₁.seg.segLen - 1)) then
              some (r₁.seg.header.seq + UInt32.ofNat (r₁.seg.segLen - 1)) else none
          let P : UInt32 → Bool := fun y => le32 s₂.next y && match finOpt with | none => true | some f => le32 y f
          change lt32 s₂.next (consumePositions (add.filter P).length s₂.next (add.filter P)) = true at hneeds
          change lt32 s₂.next (consumePositions ((s₂.queued ++ add).filter P).length s₂.next ((s₂.queued ++ add).filter P)) = true
          have hn_in_qs₁ : s₂.next ∈ add.filter P := by
            by_contra hnin
            have hcf : (add.filter P).contains s₂.next = false := by
              cases hc : (add.filter P).contains s₂.next with
              | false => rfl
              | true => exact absurd (List.contains_iff_mem.mp hc) hnin
            have hcp : consumePositions (add.filter P).length s₂.next (add.filter P) = s₂.next := by
              cases hql : (add.filter P).length with
              | zero => rfl
              | succ f => simp only [consumePositions, hcf, Bool.false_eq_true, ↓reduceIte]
            rw [hcp, lt32_self_false] at hneeds; cases hneeds
          have hn_in_qs₂ : s₂.next ∈ (s₂.queued ++ add).filter P := by
            obtain ⟨hm1, hp1⟩ := List.mem_filter.mp hn_in_qs₁
            exact List.mem_filter.mpr ⟨List.mem_append_right _ hm1, hp1⟩
          have hrec_y₂ : Received net₂ y₂.bytes (.accept y₂.seg) :=
            (he₂ ([], .received y₂) (by simp [withPrefix, withPrefixAux])).2.2.2.2.2.2.1
          have hrec_r : Received net₂ r₁.bytes (.accept r₁.seg) := by
            have hmem := withPrefix_getElem?_mem (p := .received y₂ :: tail) (i := k + 1) (e := .received r₁)
              (by simpa using hi₁)
            exact (he₂ _ hmem).2.2.2.2.2.2.1
          have hsub_qs₂ : ∀ x ∈ (s₂.queued ++ add).filter P, x ∈ receivePositions a₂ [] y₂ ++ add := by
            intro x hx
            rcases List.mem_append.mp (List.mem_filter.mp hx).1 with hs2 | hadd_m
            · exact List.mem_append_left _ (hsub2 x hs2)
            · exact List.mem_append_right _ hadd_m
          have hlen_b : (receivePositions a₂ [] y₂ ++ add).length < 2147483648 := by
            rw [List.length_append, ← hadd_def]
            have hlen1 := receivePositions_len_le (a := a₂) (p := []) hrec_y₂
            have hlen2 := receivePositions_len_le (a := a₂) (p := .received y₂ :: tail.take k) hrec_r
            omega
          exact consumePositions_lt32_of_mem hn_in_qs₂ hsub_qs₂ hlen_b
        · simp only [hest_t, Bool.false_eq_true, ↓reduceIte, lt32_self_false] at hneeds
      · exfalso
        have hmem1 := withPrefix_getElem?_mem (p := .received y₁ :: tail) (i := k + 1) (e := .received r₁)
          (by simpa using hi₁)
        have hmem2 := withPrefix_getElem?_mem (p := .received y₂ :: tail) (i := k + 1) (e := .received r₁)
          (by simpa using hi₁)
        have hro1 := (he₁ _ hmem1).2.2.2.2.2.2
        have hro2 := (he₂ _ hmem2).2.2.2.2.2.2
        have hrn1 := (hro1.2.2.2.2.2.2.2.2.2.2 (synced_cons_syn a₁ hsyn1 hd1 (tail.take k))).2.1
        have hrn2 := (hro2.2.2.2.2.2.2.2.2.2.2 (synced_cons_syn a₂ hsyn2 hd2 (tail.take k))).2.1
        unfold RcvNxtOk at hrn1 hrn2
        rw [htk1, hq₁] at hrn1; rw [htk2, hq₂] at hrn2
        exact hne (hrn1.symm.trans hrn2)

theorem ProtoEquiv.acksRx_of_tx {net₁ net₂ : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) {i k : Nat} {r₁ r₂ : Rx} {tx : Tx}
    (hik : i < k)
    (hi₁ : p₁[i]? = some (.received r₁)) (hi₂ : p₂[i]? = some (.received r₂))
    (hk₁ : p₁[k]? = some (.sent tx)) (hk₂ : p₂[k]? = some (.sent tx))
    (he₁ : ∀ pe ∈ withPrefix p₁, EventOk net₁ cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p₂, EventOk net₂ cfg a₂ pe)
    (hneeds₁ : needsAck a₁ (p₁.take i) r₁ = true)
    (hacks₂ : acksRx a₂ (p₂.take i) r₂ tx = true) :
    acksRx a₁ (p₁.take i) r₁ tx = true := by
  have h1 : ∀ pe ∈ withPrefix (p₁.take i), EventOk net₁ cfg a₁ pe :=
    fun pe hpe => he₁ pe (withPrefix_take_subset p₁ i pe hpe)
  have h2 : ∀ pe ∈ withPrefix (p₂.take i), EventOk net₂ cfg a₂ pe :=
    fun pe hpe => he₂ pe (withPrefix_take_subset p₂ i pe hpe)
  rcases h with rfl | ⟨y₁, y₂, tail, hp1, hp2, ht, hb, ha, hd1, hd2, hq1, hf1⟩
  · rw [hi₁] at hi₂; cases hi₂
    have hrs := receiveState_eq_of_eq h1 h2
    have hsa := (ProtoEquiv.refl (p₁.take i)).sentAcks_eq h1 h2
    have hest := established_agreed_indep a₁ a₂ (p₁.take i ++ [.received r₁])
    unfold acksRx receiveArrival receivePositions at hacks₂ ⊢
    rwa [← hrs, ← hsa, ← hest] at hacks₂
  · subst hp1; subst hp2
    cases i with
    | zero =>
      simp at hi₁; subst hi₁
      have hest0 : established a₁ [.received y₁] = false := by
        simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
      simp only [List.take_zero, List.nil_append, needsAck, receiveState, receiveArrival, withPrefix,
        withPrefixAux, List.foldl_nil, Option.map_none, Option.getD_none, hest0,
        show (ourFinSeq ([] : List Event)).isSome = false from rfl, Bool.and_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte] at hneeds₁
      cases htk : y₁.taken <;> simp [htk, lt32_self_false] at hneeds₁
    | succ m =>
      have hi1_orig := hi₁
      simp at hi₁ hi₂; rw [hi₁] at hi₂; cases hi₂
      have htk_i1 : (Event.received y₁ :: tail).take (m + 2) =
          (Event.received y₁ :: tail).take (m + 1) ++ [.received r₁] := by
        rw [List.take_add_one, hi1_orig]; simp
      have hsr1 : SendRules net₁ cfg a₁ ((Event.received y₁ :: tail).take k) tx :=
        (he₁ _ (withPrefix_getElem?_mem hk₁)).2.2.2.2.2.2.2.1
      have hsr2 : SendRules net₂ cfg a₂ ((Event.received y₂ :: tail).take k) tx :=
        (he₂ _ (withPrefix_getElem?_mem hk₂)).2.2.2.2.2.2.2.1
      have htx_ack : tx.seg.header.flags.ack = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hacks₂).1).1
      have htx_nrst : tx.seg.header.flags.rst = false := by
        have := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hacks₂).1).2
        simpa using this
      have hrn_k1 : RcvNxtOk a₁ ((Event.received y₁ :: tail).take k) tx.seg.header.ack := by
        cases hsy : tx.seg.header.flags.syn with
        | false => exact (hsr1.2.2.2.2.2.2.1 hsy htx_nrst).2.2.2.2
        | true => exact (hsr1.2.2.2.2.2.1 hsy htx_ack).2.2
      have hrn_k2 : RcvNxtOk a₂ ((Event.received y₂ :: tail).take k) tx.seg.header.ack := by
        cases hsy : tx.seg.header.flags.syn with
        | false => exact (hsr2.2.2.2.2.2.2.1 hsy htx_nrst).2.2.2.2
        | true => exact (hsr2.2.2.2.2.2.1 hsy htx_ack).2.2
      have hrel_i1 : ReopenRxRel a₂ y₂
          (receiveState a₁ ((Event.received y₁ :: tail).take (m + 2)))
          (receiveState a₂ ((Event.received y₂ :: tail).take (m + 2))) :=
        receiveState_reopen_rel (tail := tail.take (m + 1)) ht hb ha hd1 hd2 hq1 hf1
          (fun pe hpe => he₁ pe (withPrefix_take_subset _ (m + 2) pe hpe))
          (fun pe hpe => he₂ pe (withPrefix_take_subset _ (m + 2) pe hpe))
      have hnext_eq_i1 : (receiveState a₁ ((Event.received y₁ :: tail).take (m + 2))).map (·.next) =
          (receiveState a₂ ((Event.received y₂ :: tail).take (m + 2))).map (·.next) := by
        rcases hrel_i1 with h_eq | ⟨s₁, s₂, hq₁, hq₂, hnx, -⟩ | ⟨s₁, s₂, hq₁, hq₂, hne⟩
        · rw [h_eq]
        · rw [hq₁, hq₂]; simp [hnx]
        · exfalso
          have hpersist : ∀ n, m + 2 ≤ n → n ≤ k →
              ∃ u₁ u₂, receiveState a₁ ((Event.received y₁ :: tail).take n) = some u₁ ∧
                receiveState a₂ ((Event.received y₂ :: tail).take n) = some u₂ ∧
                u₁.next ≠ u₂.next := by
            intro n hge hle
            induction n with
            | zero => omega
            | succ n' ih =>
              by_cases hbase : n' + 1 = m + 2
              · rw [hbase]; exact ⟨s₁, s₂, hq₁, hq₂, hne⟩
              · obtain ⟨u₁, u₂, hu1, hu2, hune⟩ := ih (by omega) (by omega)
                have hlt_n' : n' < (Event.received y₁ :: tail).length := by
                  have hlt_k := (List.getElem?_eq_some_iff.mp hk₁).1; omega
                have hget1 : (Event.received y₁ :: tail)[n']? = some ((Event.received y₁ :: tail)[n']'hlt_n') :=
                  List.getElem?_eq_getElem hlt_n'
                have hget2 : (Event.received y₂ :: tail)[n']? = some ((Event.received y₁ :: tail)[n']'hlt_n') := by
                  cases n' with
                  | zero => omega
                  | succ n'' => simp [hget1]
                set ev := (Event.received y₁ :: tail)[n']'hlt_n'
                have htk1' : (Event.received y₁ :: tail).take (n' + 1) =
                    (Event.received y₁ :: tail).take n' ++ [ev] := by rw [List.take_add_one, hget1]; simp
                have htk2' : (Event.received y₂ :: tail).take (n' + 1) =
                    (Event.received y₂ :: tail).take n' ++ [ev] := by rw [List.take_add_one, hget2]; simp
                rw [htk1', htk2']
                unfold receiveState at hu1 hu2 ⊢
                rw [withPrefix_append, withPrefix_append, List.foldl_append, List.foldl_append]
                simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, receiveStep]
                rw [hu1, hu2]
                cases hev : ev with
                | sent t0 => exact ⟨_, _, rfl, rfl, hune⟩
                | received r0 =>
                  exfalso
                  obtain ⟨hsyn1, _⟩ := reopen_syn_isSyn_and_verdict
                    (he₁ ([], .received y₁) (by simp [withPrefix, withPrefixAux])) hd1
                  have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [ha]
                  have hsyn2 : y₂.seg.isSyn = true := by rw [← hseg]; exact hsyn1
                  cases n' with
                  | zero => omega
                  | succ n'' =>
                    have hg1 : (Event.received y₁ :: tail)[n'' + 1]? = some (.received r0) := by
                      rw [← hev]; exact hget1
                    have hg2 : (Event.received y₂ :: tail)[n'' + 1]? = some (.received r0) := by
                      rw [← hev]; exact hget2
                    have hro1' : RecvOk net₁ cfg a₁ ((Event.received y₁ :: tail).take (n'' + 1)) r0 :=
                      (he₁ _ (withPrefix_getElem?_mem hg1)).2.2.2.2.2.2
                    have hro2' : RecvOk net₂ cfg a₂ ((Event.received y₂ :: tail).take (n'' + 1)) r0 :=
                      (he₂ _ (withPrefix_getElem?_mem hg2)).2.2.2.2.2.2
                    have hrn1' := (hro1'.2.2.2.2.2.2.2.2.2.2 (synced_cons_syn a₁ hsyn1 hd1 (tail.take n''))).2.1
                    have hrn2' := (hro2'.2.2.2.2.2.2.2.2.2.2 (synced_cons_syn a₂ hsyn2 hd2 (tail.take n''))).2.1
                    unfold RcvNxtOk receiveState at hrn1' hrn2'
                    change (withPrefix ((Event.received y₁ :: tail).take (n'' + 1))).foldl (receiveStep a₁) none = some u₁ at hu1
                    change (withPrefix ((Event.received y₂ :: tail).take (n'' + 1))).foldl (receiveStep a₂) none = some u₂ at hu2
                    rw [hu1] at hrn1'; rw [hu2] at hrn2'
                    exact hune (hrn1'.symm.trans hrn2')
                | _ => exact ⟨u₁, u₂, rfl, rfl, hune⟩
          obtain ⟨u₁, u₂, hu1, hu2, hune⟩ := hpersist k (by omega) (Nat.le_refl _)
          unfold RcvNxtOk at hrn_k1 hrn_k2
          rw [hu1] at hrn_k1; rw [hu2] at hrn_k2
          exact hune (hrn_k1.symm.trans hrn_k2)
      have htk_i2 : (Event.received y₂ :: tail).take (m + 2) =
          (Event.received y₂ :: tail).take (m + 1) ++ [.received r₁] := by
        rw [List.take_add_one]; simp [hi₁]
      have hnext_arr1 : (receiveState a₁ ((Event.received y₁ :: tail).take (m + 2))).map (·.next) =
          (receiveArrival a₁ ((Event.received y₁ :: tail).take (m + 1))
            (receiveState a₁ ((Event.received y₁ :: tail).take (m + 1))) r₁).map (·.next) := by
        rw [htk_i1]
        unfold receiveState
        rw [withPrefix_append, List.foldl_append]
        simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, receiveStep]
        cases receiveArrival a₁ ((Event.received y₁ :: tail).take (m + 1))
            ((withPrefix ((Event.received y₁ :: tail).take (m + 1))).foldl (receiveStep a₁) none) r₁ <;> rfl
      have hnext_arr2 : (receiveState a₂ ((Event.received y₂ :: tail).take (m + 2))).map (·.next) =
          (receiveArrival a₂ ((Event.received y₂ :: tail).take (m + 1))
            (receiveState a₂ ((Event.received y₂ :: tail).take (m + 1))) r₁).map (·.next) := by
        rw [htk_i2]
        unfold receiveState
        rw [withPrefix_append, List.foldl_append]
        simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, receiveStep]
        cases receiveArrival a₂ ((Event.received y₂ :: tail).take (m + 1))
            ((withPrefix ((Event.received y₂ :: tail).take (m + 1))).foldl (receiveStep a₂) none) r₁ <;> rfl
      rw [hnext_arr1, hnext_arr2] at hnext_eq_i1
      unfold acksRx at hacks₂ ⊢
      cases h1a : receiveArrival a₁ ((Event.received y₁ :: tail).take (m + 1))
          (receiveState a₁ ((Event.received y₁ :: tail).take (m + 1))) r₁ with
      | none =>
        cases h2a : receiveArrival a₂ ((Event.received y₂ :: tail).take (m + 1))
            (receiveState a₂ ((Event.received y₂ :: tail).take (m + 1))) r₁ with
        | none =>
          rw [h2a] at hacks₂; simp at hacks₂
        | some q₂ => rw [h1a, h2a] at hnext_eq_i1; cases hnext_eq_i1
      | some q₁ =>
        cases h2a : receiveArrival a₂ ((Event.received y₂ :: tail).take (m + 1))
            (receiveState a₂ ((Event.received y₂ :: tail).take (m + 1))) r₁ with
        | none => rw [h1a, h2a] at hnext_eq_i1; cases hnext_eq_i1
        | some q₂ =>
          rw [h1a, h2a] at hnext_eq_i1
          simp only [Option.map_some, Option.some.injEq] at hnext_eq_i1
          rw [h2a] at hacks₂
          simpa [hnext_eq_i1] using hacks₂

end TcpLayerTopDataAlign

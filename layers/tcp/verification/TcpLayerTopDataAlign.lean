import TcpLayerTopDataAgreedIndep
import TcpLayerTopDataRfc
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SendStream

/-! # Prefix protocol alignment and `Recoverable` extraction (`TcpLayerTopDataAlign`)

Aligns the last non-ended incarnation `last₁` of any `RecReads` decomposition `cs₁`
of `slog₁` with a non-superseded incarnation `c₂` in any `RecReads` decomposition `cs₂`
of `slog₁ ++ slog₂` (where `slog₂` consists of `Own` events at times `≥ t`):
* `ProtoEquiv`: two protocol traces are either equal or differ only in the `RxDecision`
  of an initial reopened SYN (same `t`, `bytes`, `arrival`, `d.action = .process`,
  and `y₁.d.queued = []`, `y₁.seg.header.flags.fin = false`).
* `recReads_prefix_proto_align`: yields `c₂ :: rest₂` inside `cs₂` with
  `¬ Superseded (rest₂.map Inc.toConn)`, `ProtoEquiv last₁.proto (c₂.proto.take last₁.proto.length)`,
  and every suffix event of `c₂.proto` at time `≥ t`.
* `ackDeadlines_and_fresh_of_recoverable`: extracts `AckDeadlinesOkCalls l nm last₁.agreed last₁.proto`
  and `hfresh` at time `t` (with `AckDeferredBelow l nm`) directly from
  `(HostCalls.form ...).Recoverable l t`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopDataAgreedIndep TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataAlign

variable {Message : Type}

/-! ## `ProtoEquiv`: protocol equivalence up to initial reopened SYN decision -/

def ProtoEquiv (p₁ p₂ : List Event) : Prop :=
  p₁ = p₂ ∨
  ∃ y₁ y₂ tail, p₁ = .received y₁ :: tail ∧ p₂ = .received y₂ :: tail ∧
    y₁.t = y₂.t ∧ y₁.bytes = y₂.bytes ∧ y₁.arrival = y₂.arrival ∧
    y₁.d.action = .process ∧ y₂.d.action = .process ∧
    y₁.d.queued = [] ∧ y₁.seg.header.flags.fin = false

theorem ProtoEquiv.refl (p : List Event) : ProtoEquiv p p := Or.inl rfl

theorem ProtoEquiv.append_right {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) (s : List Event) :
    ProtoEquiv (p₁ ++ s) (p₂ ++ s) := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, ht, hb, ha, hd1, hd2, hq1, hf1⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨y₁, y₂, tail ++ s, by rw [h1, List.cons_append], by rw [h2, List.cons_append],
      ht, hb, ha, hd1, hd2, hq1, hf1⟩

theorem ProtoEquiv.length_eq {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) : p₁.length = p₂.length := by
  rcases h with rfl | ⟨_, _, _, h1, h2, -⟩
  · rfl
  · rw [h1, h2]; rfl

theorem ProtoEquiv.take {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) (n : Nat) :
    ProtoEquiv (p₁.take n) (p₂.take n) := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, ht, hb, ha, hd1, hd2, hq1, hf1⟩
  · exact Or.inl rfl
  · cases n with
    | zero => exact Or.inl rfl
    | succ k =>
      exact Or.inr ⟨y₁, y₂, tail.take k, by rw [h1]; rfl, by rw [h2]; rfl, ht, hb, ha, hd1, hd2, hq1, hf1⟩

theorem ProtoEquiv.dropLast {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) :
    ProtoEquiv p₁.dropLast p₂.dropLast := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, ht, hb, ha, hd1, hd2, hq1, hf1⟩
  · exact Or.inl rfl
  · cases tail with
    | nil => rw [h1, h2]; exact Or.inl rfl
    | cons e rest =>
      exact Or.inr ⟨y₁, y₂, (e :: rest).dropLast, by rw [h1]; rfl, by rw [h2]; rfl,
        ht, hb, ha, hd1, hd2, hq1, hf1⟩

private theorem withPrefixAux_append (acc xs ys : List Event) :
    withPrefixAux acc (xs ++ ys) = withPrefixAux acc xs ++ withPrefixAux (acc ++ xs) ys := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons a t ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

private theorem withPrefix_append (xs ys : List Event) :
    withPrefix (xs ++ ys) = withPrefix xs ++ withPrefixAux xs ys := by
  simpa [withPrefix] using withPrefixAux_append [] xs ys

private theorem withPrefixAux_cons_prefix (e : Event) (acc xs : List Event) :
    withPrefixAux (e :: acc) xs = (withPrefixAux acc xs).map (fun pe => (e :: pe.1, pe.2)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a t ih =>
    simp only [withPrefixAux, List.map_cons, List.cons_append]
    exact congrArg (List.cons _) (ih (acc ++ [a]))

private theorem awaitingRstClose_cons_process {y₁ y₂ : Rx}
    (h1 : y₁.d.action = .process) (h2 : y₂.d.action = .process) (pre : List Event) :
    awaitingRstClose (.received y₁ :: pre) = awaitingRstClose (.received y₂ :: pre) := by
  unfold awaitingRstClose lastRxTx
  change (match (Event.received y₁ :: pre.filter (fun e => match e with | .sent _ => true | .received _ => true | _ => false)).getLast? with
      | some (.received r) => r.d.action == RxAction.rstClose | _ => false) =
    (match (Event.received y₂ :: pre.filter (fun e => match e with | .sent _ => true | .received _ => true | _ => false)).getLast? with
      | some (.received r) => r.d.action == RxAction.rstClose | _ => false)
  cases pre.filter (fun e => match e with | .sent _ => true | .received _ => true | _ => false) with
  | nil => simp [h1, h2]
  | cons a rest => rfl

private theorem list_any_eq_of_eq {α : Type} {f g : α → Bool} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.any_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem ProtoEquiv.ended_eq {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) : ended p₁ = ended p₂ := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, _, _, _, hd1, hd2, _, _⟩
  · rfl
  · rw [h1, h2]
    unfold ended withPrefix
    simp only [withPrefixAux, List.nil_append]
    rw [withPrefixAux_cons_prefix (.received y₁) [] tail,
        withPrefixAux_cons_prefix (.received y₂) [] tail]
    simp only [List.any_cons, hd1, hd2, Bool.false_or, List.any_map]
    apply list_any_eq_of_eq
    intro pe _
    simp only [Function.comp_apply]
    cases pe.2 with
    | sent _ => exact awaitingRstClose_cons_process hd1 hd2 pe.1
    | _ => rfl

theorem ProtoEquiv.peerSyn_isSome_eq {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) :
    (peerSyn p₁).isSome = (peerSyn p₂).isSome := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, _, _, ha, hd1, hd2, _, _⟩
  · rfl
  · rw [h1, h2]
    unfold peerSyn rxs
    change ((y₁ :: List.filterMap Event.rx? tail).find? _).isSome =
      ((y₂ :: List.filterMap Event.rx? tail).find? _).isSome
    have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [ha]
    simp only [List.find?_cons, hseg, hd1, hd2]
    split <;> rfl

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

theorem ProtoEquiv.phase_eq (a₁ a₂ : Agreed) {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) :
    phase a₁ p₁ = phase a₂ p₂ := by
  have hest := h.established_eq a₁ a₂
  have hps := h.peerSyn_isSome_eq
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, -⟩
  · exact phase_agreed_indep a₁ a₂ p₁
  · rw [h1, h2] at hest hps ⊢
    unfold phase
    have hos : (ourSyns (.received y₁ :: tail)).isEmpty = (ourSyns (.received y₂ :: tail)).isEmpty := rfl
    have hfin : ourFinSeq (.received y₁ :: tail) = ourFinSeq (.received y₂ :: tail) := rfl
    rw [hest, hps, hos, hfin]

private theorem sendWindow_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {pre : List Event} {t : Tx}
    (hev : EventOk net cfg a (pre, .sent t))
    (hnsyn : t.seg.header.flags.syn = false) :
    t.seg.header.window.toNat = t.loc.rcvWnd / 2 ^ rcvShiftNow a pre := by
  have hsr : SendRules net cfg a pre t := hev.2.2.2.2.2.2.2.1
  have hw := hsr.2.2.2.2.2.2.2.2.2.1
  simp only [hnsyn, Bool.false_eq_true, ↓reduceIte] at hw
  exact hw.1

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

private theorem withPrefix_take_subset (p : List Event) (i : Nat) :
    ∀ pe ∈ withPrefix (p.take i), pe ∈ withPrefix p := by
  intro pe hpe
  have hsplit : p = p.take i ++ p.drop i := (List.take_append_drop i p).symm
  rw [hsplit, withPrefix_append]
  exact List.mem_append_left _ hpe

private theorem lt32_self_false (x : UInt32) : lt32 x x = false := by
  have h := TcpProtoSpec.SendStream.lt32_pos x (a := 0) (b := 0) (Nat.le_refl _) (by omega)
  simpa using h

private theorem withPrefix_getElem?_mem {p : List Event} {i : Nat} {e : Event}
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

private theorem consumePositions_steps (fuel : Nat) (n : UInt32) (qs : List UInt32) :
    ∃ d ≤ fuel, consumePositions fuel n qs = n + UInt32.ofNat d ∧
      ∀ k < d, n + UInt32.ofNat k ∈ qs := by
  induction fuel generalizing n with
  | zero => exact ⟨0, Nat.le_refl _, by simp [consumePositions], fun _ hk => by omega⟩
  | succ f ih =>
    simp only [consumePositions]
    by_cases hc : qs.contains n = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨d, hdf, heq, hmem⟩ := ih (n + 1)
      refine ⟨d + 1, by omega, ?_, ?_⟩
      · rw [heq, TcpProtoSpec.SendStream.pos_one, Nat.add_comm]
      · intro k hk
        cases k with
        | zero => simpa using List.contains_iff_mem.mp hc
        | succ k' =>
          have h1 := hmem k' (by omega)
          rwa [TcpProtoSpec.SendStream.pos_one, Nat.add_comm] at h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0, Nat.zero_le _, by simp, fun _ hk => by omega⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ tl, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnd' hsub'
    rw [List.length_erase_of_mem ha] at hle
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem consumePositions_lt32_of_mem {n : UInt32} {qs bound : List UInt32}
    (hn : n ∈ qs) (hsub : ∀ x ∈ qs, x ∈ bound) (hlen : bound.length < 2147483648) :
    lt32 n (consumePositions qs.length n qs) = true := by
  obtain ⟨d, _, heq, hmem⟩ := consumePositions_steps qs.length n qs
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at heq
    have hlen_pos : 0 < qs.length := List.length_pos_of_mem hn
    cases hql : qs.length with
    | zero => omega
    | succ f =>
      have hc : qs.contains n = true := List.contains_iff_mem.mpr hn
      rw [hql] at heq
      simp only [consumePositions, hc, ↓reduceIte] at heq
      obtain ⟨d', _, heq', hmem'⟩ := consumePositions_steps f (n + 1) qs
      rw [heq', TcpProtoSpec.SendStream.pos_one, Nat.add_comm] at heq
      have hle_b : d' + 1 ≤ bound.length := by
        by_contra hgt
        have hbl : bound.length + 1 ≤ d' + 1 := by omega
        let pts := (List.range (bound.length + 1)).map (fun k => n + UInt32.ofNat k)
        have hnd : pts.Nodup := by
          rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro a ha b hb hab
          rw [List.mem_range] at ha hb
          by_cases hle : a ≤ b
          · exact TcpProtoSpec.SendStream.pos_inj n hab hle (by omega)
          · exact (TcpProtoSpec.SendStream.pos_inj n hab.symm (by omega) (by omega)).symm
        have hsub_pts : ∀ x ∈ pts, x ∈ bound := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
          rw [List.mem_range] at hk
          cases k with
          | zero => simpa using hsub n hn
          | succ k' =>
            have h1 := hmem' k' (by omega)
            rw [TcpProtoSpec.SendStream.pos_one, Nat.add_comm] at h1
            exact hsub _ h1
        have hle2 := nodup_length_le_of_subset hnd hsub_pts
        simp [pts] at hle2
      have h0eq : n + UInt32.ofNat 0 = n + UInt32.ofNat (d' + 1) := by simpa using heq.symm
      have := TcpProtoSpec.SendStream.pos_inj n h0eq (Nat.zero_le _) (by omega)
      omega
  have hd_le : d ≤ bound.length := by
    by_contra hgt
    let pts := (List.range (bound.length + 1)).map (fun k => n + UInt32.ofNat k)
    have hnd : pts.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      by_cases hle : a ≤ b
      · exact TcpProtoSpec.SendStream.pos_inj n hab hle (by omega)
      · exact (TcpProtoSpec.SendStream.pos_inj n hab.symm (by omega) (by omega)).symm
    have hsub_pts : ∀ x ∈ pts, x ∈ bound := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hk
      exact hsub _ (hmem k (by omega))
    have hle2 := nodup_length_le_of_subset hnd hsub_pts
    simp [pts] at hle2
  rw [heq]
  have hlt := TcpProtoSpec.SendStream.lt32_pos n (a := 0) (b := d) (Nat.zero_le _) (by omega)
  simpa [show 0 < d by omega] using hlt

private theorem receivePositions_len_le {net : Network} {a : Agreed} {p : List Event} {r : Rx}
    (hrec : Received net r.bytes (.accept r.seg)) :
    (receivePositions a p r).length ≤ 65537 := by
  have hlen_rp : (receivePositions a p r).length ≤ r.seg.segLen := by
    unfold receivePositions
    calc (((List.range r.seg.segLen).map _).filter _).length
        ≤ ((List.range r.seg.segLen).map _).length := List.length_filter_le _ _
      _ = r.seg.segLen := by simp
  have hmax : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
  have hdata : r.seg.data.length ≤ r.bytes.length := by
    rw [hrec.2.2.2.2.2.2.1]; unfold payload; rw [List.length_drop]; omega
  have hseglen : r.seg.segLen ≤ r.seg.data.length + 2 := by
    unfold Segment.segLen; cases r.seg.header.flags.syn <;> cases r.seg.header.flags.fin <;> simp
  have hbs : r.bytes.length ≤ maxSegmentLen net := hrec.2.1
  omega

private theorem reopen_syn_isSyn_and_verdict {net : Network} {cfg : LocalConfig} {a : Agreed} {y : Rx}
    (hev : EventOk net cfg a ([], .received y)) (hact : y.d.action = .process) :
    y.seg.isSyn = true ∧ y.d.verdict = .accept := by
  have hro : RecvOk net cfg a [] y := hev.2.2.2.2.2.2
  have hsyn : y.seg.isSyn = true := by
    have hact_ok := hro.2.2.2.2.2.2.2.1
    by_cases hdisc : (discardsSyn y.arrival || (y.seg.header.flags.syn && net.localGroup)) = true
    · simp only [hdisc, ↓reduceIte] at hact_ok; rw [hact] at hact_ok; cases hact_ok
    · simp only [hdisc, Bool.false_eq_true, ↓reduceIte] at hact_ok
      unfold ActionOk at hact_ok
      have hph : phase a [] = .start := rfl
      simp only [hph, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hact_ok
      unfold Segment.isSyn
      by_cases hack : y.seg.header.flags.ack = true
      · simp only [hack, ↓reduceIte] at hact_ok
        cases hrf : y.seg.header.flags.rst <;> (simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hact_ok; rw [hact] at hact_ok; cases hact_ok)
      · simp only [hack, ↓reduceIte] at hact_ok
        by_cases hrst : y.seg.header.flags.rst = true
        · simp only [hrst, ↓reduceIte] at hact_ok; rw [hact] at hact_ok; cases hact_ok
        · simp only [hrst, ↓reduceIte] at hact_ok
          by_cases hsyn_f : y.seg.header.flags.syn = true
          · exact hsyn_f
          · simp only [hsyn_f, ↓reduceIte] at hact_ok; rw [hact] at hact_ok; cases hact_ok
  have hver : y.d.verdict = .accept := by
    have hv := hro.2.2.2.1
    rcases hv with hv1 | ⟨_, hmts⟩
    · simp only [rxEffect, tsState, withPrefix, withPrefixAux, List.foldl_nil, peerSyn, rxs,
        List.filterMap_nil, List.find?_nil, Option.isNone_none, ↓reduceIte, hsyn, hact,
        beq_self_eq_true, Bool.and_self] at hv1
      exact hv1
    · exfalso
      have hsy_f : synced a [] = false := rfl
      have hsy_t : synced a [] = true := by
        unfold missingTs at hmts
        exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hmts).1).1).1
      rw [hsy_f] at hsy_t; cases hsy_t
  exact ⟨hsyn, hver⟩

private theorem synced_cons_syn (a : Agreed) {y : Rx} (hsyn : y.seg.isSyn = true)
    (hact : y.d.action = .process) (pre : List Event) :
    synced a (.received y :: pre) = true := by
  have hps : (peerSyn (.received y :: pre)).isSome = true := by
    unfold peerSyn rxs
    change ((y :: List.filterMap Event.rx? pre).find? _).isSome = true
    simp [List.find?_cons, hsyn, hact]
  unfold synced phase
  rw [hps]
  cases established a (.received y :: pre) <;> cases (ourFinSeq (.received y :: pre)).isSome <;> simp

private def ReopenRxRel (a₂ : Agreed) (y₂ : Rx) (q₁ q₂ : Option ReceiveState) : Prop :=
  q₁ = q₂ ∨
  (∃ s₁ s₂, q₁ = some s₁ ∧ q₂ = some s₂ ∧
    s₁.next = s₂.next ∧ s₁.queued = [] ∧
    s₁.fin = none ∧ s₂.fin = none ∧
    s₁.finDone = false ∧ s₂.finDone = false ∧
    ∀ z ∈ s₂.queued, z ∈ receivePositions a₂ [] y₂) ∨
  (∃ s₁ s₂, q₁ = some s₁ ∧ q₂ = some s₂ ∧ s₁.next ≠ s₂.next)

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
        hd1, hv1, hf1, hq1, established, sndState, sndStep, SndState.init]
    · simp [receiveState, withPrefix, withPrefixAux, receiveStep, receiveArrival, Rx.taken,
        hd2, hv2, hf2, established, sndState, sndStep, SndState.init]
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
      rcases hrel with h_eq | ⟨s₁, s₂, hq₁, hq₂, hnx, hqu1, hfn1, hfn2, hfd1, hfd2, hsub2⟩ | ⟨s₁, s₂, hq₁, hq₂, hne⟩
      · left; rw [h_eq]; simp only [receiveArrival, hadd, hest]
      · rw [hq₁, hq₂]
        by_cases htk : r.taken = true
        · simp only [receiveArrival, htk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.getD_some, hfd1, hfd2, hfn1, hfn2, hadd, hest, hnx, Option.map_some]
          have hstep_rel : ∀ (n₁ n₂ : UInt32) (qd : List UInt32) (finOpt : Option UInt32),
              ReopenRxRel a₂ y₂
                (some { next := n₁, queued := qd,
                        fin := finOpt.filter (fun f => finOpt.any (fun f => lt32 f n₁) || qd.contains f),
                        finDone := finOpt.any (fun f => lt32 f n₁) })
                (some { next := n₂, queued := qd,
                        fin := finOpt.filter (fun f => finOpt.any (fun f => lt32 f n₂) || qd.contains f),
                        finDone := finOpt.any (fun f => lt32 f n₂) }) := by
            intro n₁ n₂ qd finOpt
            by_cases heqn : n₁ = n₂
            · subst heqn; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, heqn⟩)
          exact hstep_rel _ _ _ _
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
      rcases hrel with h_eq | ⟨s₁, s₂, hq₁, hq₂, hnx, hqu1, hfn1, hfn2, hfd1, hfd2, hsub2⟩ | ⟨s₁, s₂, hq₁, hq₂, hne⟩
      · unfold needsAck receiveArrival at hneeds ⊢
        rwa [h_eq, hadd, hest] at hneeds
      · unfold needsAck at hneeds ⊢
        have htk_r : r₁.taken = true := (Bool.and_eq_true _ _ |>.mp hneeds).1
        rw [hq₁] at hneeds; rw [hq₂]
        simp only [htk_r, Bool.true_and, receiveArrival, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Option.getD_some, Option.map_some, hfd1, hfd2, hfn1, hfn2, hadd, hest,
          hnx, hqu1, List.nil_append] at hneeds ⊢
        by_cases hest_t : established a₂ ((.received y₂ :: tail.take k) ++ [.received r₁]) = true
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
        Bool.false_eq_true, ↓reduceIte] at hneeds₁
      cases htk : y₁.taken <;> simp [htk, lt32_self_false] at hneeds₁
    | succ m =>
      have hi1_orig := hi₁
      simp at hi₁ hi₂; rw [hi₁] at hi₂; cases hi₂
      have htk_i1 : (Event.received y₁ :: tail).take (m + 2) =
          (Event.received y₁ :: tail).take (m + 1) ++ [.received r₁] := by
        rw [List.take_add_one, hi1_orig]; simp
      have hest_i1 : established a₁ ((Event.received y₁ :: tail).take (m + 2)) = true := by
        rw [htk_i1]
        by_contra hne_e
        have hef : established a₁ ((Event.received y₁ :: tail).take (m + 1) ++ [.received r₁]) = false :=
          Bool.eq_false_iff.mpr hne_e
        unfold needsAck at hneeds₁
        have htk_r : r₁.taken = true := (Bool.and_eq_true _ _ |>.mp hneeds₁).1
        have h2' := (Bool.and_eq_true _ _ |>.mp hneeds₁).2
        unfold receiveArrival at h2'
        simp only [htk_r, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hef] at h2'
        cases hrs : receiveState a₁ ((Event.received y₁ :: tail).take (m + 1)) with
        | none =>
          simp only [hrs, Option.map_none, Option.getD_none, Bool.false_eq_true, ↓reduceIte,
            lt32_self_false] at h2'
        | some s =>
          simp only [hrs, Option.map_some, Option.getD_some] at h2'
          cases hfd : s.finDone <;> simp only [hfd, Bool.false_eq_true, ↓reduceIte, lt32_self_false] at h2'
      have htk_split : (Event.received y₁ :: tail).take k =
          (Event.received y₁ :: tail).take (m + 2) ++
          ((Event.received y₁ :: tail).drop (m + 2)).take (k - (m + 2)) := by
        have h1' : ((Event.received y₁ :: tail).take k).take (m + 2) =
            (Event.received y₁ :: tail).take (m + 2) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have h2' := (List.take_append_drop (m + 2) ((Event.received y₁ :: tail).take k)).symm
        rw [h1', List.drop_take] at h2'; exact h2'
      have hsyn_k1 : (sndState a₁ ((Event.received y₁ :: tail).take k)).synAcked = true := by
        rw [htk_split]
        exact synAcked_mono a₁ _ _ (Bool.and_eq_true _ _ |>.mp hest_i1).2
      have hsr1 : SendRules net₁ cfg a₁ ((Event.received y₁ :: tail).take k) tx :=
        (he₁ _ (withPrefix_getElem?_mem hk₁)).2.2.2.2.2.2.2.1
      have hsr2 : SendRules net₂ cfg a₂ ((Event.received y₂ :: tail).take k) tx :=
        (he₂ _ (withPrefix_getElem?_mem hk₂)).2.2.2.2.2.2.2.1
      have htx_ack : tx.seg.header.flags.ack = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hacks₂).1).1
      have htx_nrst : tx.seg.header.flags.rst = false := by
        have := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hacks₂).1).2
        simpa using this
      have htx_nsyn : tx.seg.header.flags.syn = false := by
        by_contra hsyn_t
        have hsyn_eq : tx.seg.header.flags.syn = true := Bool.eq_true_of_not_eq_false hsyn_t
        have hsa_f := (hsr1.2.2.2.2.2.1 hsyn_eq htx_ack).2.1
        rw [hsyn_k1] at hsa_f; cases hsa_f
      have hrn_k1 : RcvNxtOk a₁ ((Event.received y₁ :: tail).take k) tx.seg.header.ack :=
        (hsr1.2.2.2.2.2.2.1 htx_nsyn htx_nrst).2.2.2.2
      have hrn_k2 : RcvNxtOk a₂ ((Event.received y₂ :: tail).take k) tx.seg.header.ack :=
        (hsr2.2.2.2.2.2.2.1 htx_nsyn htx_nrst).2.2.2.2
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

theorem ProtoEquiv.rx_fields_at {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂)
    {i : Nat} {r₁ : Rx} (hi₁ : p₁[i]? = some (.received r₁)) :
    ∃ r₂, p₂[i]? = some (.received r₂) ∧ r₁.t = r₂.t ∧ r₁.seg = r₂.seg ∧ r₁.d.action = r₂.d.action := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, ht, _, ha, hd1, hd2, _, _⟩
  · exact ⟨r₁, hi₁, rfl, rfl, rfl⟩
  · subst h1; subst h2
    cases i with
    | zero =>
      simp at hi₁; subst hi₁
      exact ⟨y₂, rfl, ht, by unfold Rx.seg; rw [ha], hd1.trans hd2.symm⟩
    | succ k =>
      simp at hi₁
      exact ⟨r₁, by simpa using hi₁, rfl, rfl, rfl⟩

theorem ProtoEquiv.tx_at {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂)
    {i : Nat} {tx : Tx} (hi₂ : p₂[i]? = some (.sent tx)) :
    p₁[i]? = some (.sent tx) := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, -⟩
  · exact hi₂
  · subst h1; subst h2
    cases i with
    | zero => simp at hi₂
    | succ k => simpa using hi₂

/-! ## `RecReads` prefix protocol alignment -/

private theorem proj_entries_append (xs ys : List (Ev Message)) :
    proj (entries (xs ++ ys)) = proj (entries xs) ++ proj (entries ys) := by
  rw [entries_append, proj_append]

private theorem flatten_proj_entries (cs : List (Inc Message)) :
    (cs.map fun c => proj (entries c.own)).flatten =
      proj (entries ((cs.map fun c => c.own).flatten)) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons, proj_entries_append, ih]

private theorem not_ended_strict_prefix {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p₁ p₂ : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a (p₁ ++ p₂))
    (hne : p₂ ≠ []) :
    ended p₁ = false := by
  cases p₂ with
  | nil => exact absurd rfl hne
  | cons e rest =>
    have hmem : (p₁, e) ∈ withPrefix (p₁ ++ e :: rest) := by
      rw [withPrefix_append]
      exact List.mem_append_right _ (by simp [withPrefixAux])
    exact (hv.2.2.2.2.2.2.2.2.2.2 (p₁, e) hmem).2.1

private theorem reopen_action_process {net : Network} {cfg : LocalConfig}
    {aOld aNew : Agreed} {old : List Event} {x y : Rx}
    (hrec_old : RecvOk net cfg aOld old x)
    (hreop : x.d.action = .reopen)
    (harr : y.arrival = x.arrival)
    (hrec_new : RecvOk net cfg aNew [] y) :
    y.d.action = .process := by
  have hnd : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false := by
    have hact := hrec_old.2.2.2.2.2.2.2.1
    cases hb : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup))
    · rfl
    · simp only [hb, ↓reduceIte] at hact
      rw [hreop] at hact; cases hact
  have hchal_ne : ∀ (act : RxAction), act = .reopen → ¬ ChallengeOk cfg act := by
    intro act ha hc; rcases hc with h | ⟨_, h⟩ <;> (rw [ha] at h; cases h)
  have hsync_ne : ∀ (act : RxAction), act = .reopen → ¬ SyncedActionOk cfg aOld old x act := by
    intro act ha hs
    subst ha
    unfold SyncedActionOk ackAction at hs
    dsimp only at hs
    split_ifs at hs <;> simp_all [ChallengeOk]
  have hflags : x.seg.header.flags.syn = true ∧ x.seg.header.flags.ack = false ∧ x.seg.header.flags.rst = false := by
    have hact := hrec_old.2.2.2.2.2.2.2.1
    simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hact
    unfold ActionOk at hact
    dsimp only at hact
    by_cases h0 : (phase aOld old != .start && x.seg.header.flags.rst && !rstEchoAccepted cfg aOld old x) = true
    · simp only [h0, ↓reduceIte] at hact; rw [hreop] at hact; cases hact
    · simp only [h0, ↓reduceIte] at hact
      cases hph : phase aOld old with
      | start =>
        simp only [hph] at hact
        split_ifs at hact <;> (rw [hreop] at hact; cases hact)
      | synSent =>
        simp only [hph] at hact
        split_ifs at hact <;> (rw [hreop] at hact; cases hact)
      | synReceived | synchronized =>
        simp only [hph] at hact
        rcases hact with ⟨_, his, hrst, _⟩ | hr
        · unfold Segment.isInitialSyn at his
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at his
          exact ⟨his.1, his.2, hrst⟩
        · exfalso
          rw [hreop] at hr
          split_ifs at hr <;>
            first
            | exact hsync_ne _ rfl hr
            | (rcases hr with h1 | ⟨_, _, _, _, h2⟩ | ⟨_, _, _, h3⟩
               · exact absurd h1 (by decide)
               · exact hchal_ne _ rfl h2
               · exact hsync_ne _ rfl h3)
  have hseg : y.seg = x.seg := by unfold Rx.seg; rw [harr]
  have hact_new := hrec_new.2.2.2.2.2.2.2.1
  rw [harr, hseg, hnd] at hact_new
  simp only [Bool.false_eq_true, ↓reduceIte] at hact_new
  unfold ActionOk at hact_new
  have hph0 : phase aNew [] = .start := rfl
  simp only [hph0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hseg, hflags.1, hflags.2.1, hflags.2.2] at hact_new
  exact hact_new

private theorem startPrefix_proj_eq_take (a : Agreed) (l : List (Ev Message)) :
    ∃ k, k ≤ (proj (entries l)).length ∧
      proj (entries (startPrefix a l)) = (proj (entries l)).take k ∧
      phase a ((proj (entries l)).take k) = .start ∧
      ∀ m, k < m → m ≤ (proj (entries l)).length → phase a ((proj (entries l)).take m) ≠ .start := by
  let P := proj (entries l)
  let ns := (List.range (l.length + 1)).filter fun n => phase a (proj (entries (l.take n))) == .start
  have h0 : 0 ∈ ns := by
    simp [ns, entries, proj, phase, established, sndState, withPrefix, withPrefixAux,
      SndState.init, peerSyn, rxs, ourSyns, txs]
  have hne : ns ≠ [] := List.ne_nil_of_mem h0
  obtain ⟨n, hn⟩ : ∃ n, ns.getLast? = some n := by
    cases hgl : ns.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
    | some n => exact ⟨n, rfl⟩
  have hsp : startPrefix a l = l.take n := by
    unfold startPrefix
    change l.take (ns.getLast?.getD 0) = l.take n
    rw [hn]; rfl
  have hn_mem : n ∈ ns := List.mem_of_getLast? hn
  have hn_le : n ≤ l.length := by
    have := (List.mem_filter.mp hn_mem).1; rw [List.mem_range] at this; omega
  have hn_ph : phase a (proj (entries (l.take n))) = .start := by
    have := (List.mem_filter.mp hn_mem).2; simpa using this
  have hn_max : ∀ n' ≤ l.length, phase a (proj (entries (l.take n'))) = .start → n' ≤ n := by
    intro n' hn' hph'
    have hmem' : n' ∈ ns := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hph'⟩
    -- `ns` is strictly increasing (filtered from `List.range`)
    have hsorted : ns.Pairwise (· < ·) :=
      List.Pairwise.filter _ (List.pairwise_lt_range)
    have hle : ∀ x ∈ ns, x ≤ n := by
      have hsplit : ns = ns.dropLast ++ [n] := by
        have := List.dropLast_append_getLast hne
        have hgl : ns.getLast hne = n := by
          rw [List.getLast?_eq_some_getLast hne] at hn; exact Option.some.inj hn
        rw [hgl] at this; exact this.symm
      intro x hx
      rw [hsplit] at hx hsorted
      rcases List.mem_append.mp hx with hdl | hlast
      · have hpw := (List.pairwise_append.mp hsorted).2.2 x hdl n (List.mem_singleton_self n)
        omega
      · simp at hlast; omega
    exact hle n' hmem'
  have htake_proj : ∀ n' ≤ l.length,
      proj (entries (l.take n')) = P.take (proj (entries (l.take n'))).length := by
    intro n' _
    have hsplit : l = l.take n' ++ l.drop n' := (List.take_append_drop n' l).symm
    have hp : P = proj (entries (l.take n')) ++ proj (entries (l.drop n')) := by
      change proj (entries l) = _; conv_lhs => rw [hsplit]; rw [proj_entries_append]
    conv_rhs => rw [hp]
    rw [List.take_left]
  refine ⟨(proj (entries (l.take n))).length, ?_, ?_, ?_, ?_⟩
  · have hp : proj (entries l) = proj (entries (l.take n)) ++ proj (entries (l.drop n)) := by
      conv_lhs => rw [← List.take_append_drop n l]; rw [proj_entries_append]
    rw [hp, List.length_append]; omega
  · rw [hsp]; exact htake_proj n hn_le
  · rw [← htake_proj n hn_le]; exact hn_ph
  · intro m hkm hmP hph_m
    -- Find index `n' ≤ l.length` whose `proj (entries (l.take n'))` has length `m`
    have hex : ∃ n' ≤ l.length, (proj (entries (l.take n'))).length = m := by
      have hstep_len : ∀ xs : List (Ev Message), ∀ t ≤ (proj (entries xs)).length,
          ∃ r ≤ xs.length, (proj (entries (xs.take r))).length = t := by
        intro xs
        induction xs with
        | nil => intro t ht; exact ⟨0, Nat.le_refl _, by simp [entries, proj] at ht ⊢; omega⟩
        | cons e rest ih =>
          intro t ht
          have h1 : proj (entries (e :: rest)) = proj (entries [e]) ++ proj (entries rest) :=
            proj_entries_append [e] rest
          have hle1 : (proj (entries [e])).length ≤ 1 := by
            cases e with
            | entry en =>
              change (List.filterMap Entry.event? [en]).length ≤ 1
              cases h : Entry.event? en <;> simp [List.filterMap, h]
            | dropped _ _ _ => simp [entries, proj]
            | reset _ _ _ =>
              change (List.filterMap Entry.event? [Entry.optionReset _ _ _]).length ≤ 1
              simp [List.filterMap, Entry.event?]
          by_cases ht0 : t = 0
          · exact ⟨0, Nat.zero_le _, by simp [ht0, entries, proj]⟩
          · rw [h1, List.length_append] at ht
            by_cases hlen0 : (proj (entries [e])).length = 0
            · rw [hlen0, Nat.zero_add] at ht
              obtain ⟨r, hr, heq⟩ := ih t ht
              refine ⟨r + 1, by simp; omega, ?_⟩
              have htk : (e :: rest).take (r + 1) = [e] ++ rest.take r := rfl
              rw [htk, proj_entries_append, List.length_append, hlen0, Nat.zero_add, heq]
            · have hlen1 : (proj (entries [e])).length = 1 := by omega
              obtain ⟨r, hr, heq⟩ := ih (t - 1) (by omega)
              refine ⟨r + 1, by simp; omega, ?_⟩
              have htk : (e :: rest).take (r + 1) = [e] ++ rest.take r := rfl
              rw [htk, proj_entries_append, List.length_append, hlen1, heq]; omega
      exact hstep_len l m hmP
    obtain ⟨n', hn'_le, hm_eq⟩ := hex
    have hph_n' : phase a (proj (entries (l.take n'))) = .start := by
      rw [htake_proj n' hn'_le, hm_eq]; exact hph_m
    have hn'_le_n : n' ≤ n := hn_max n' hn'_le hph_n'
    have hmono : (proj (entries (l.take n'))).length ≤ (proj (entries (l.take n))).length := by
      have hsub' : l.take n = l.take n' ++ (l.drop n').take (n - n') := by
        have h1 : (l.take n).take n' = l.take n' := by rw [List.take_take, Nat.min_eq_left hn'_le_n]
        have h2 := (List.take_append_drop n' (l.take n)).symm
        rw [h1] at h2; rw [List.drop_take] at h2; exact h2
      rw [hsub', proj_entries_append, List.length_append]; omega
    omega

private theorem startPrefix_protoEquiv (a₁ a₂ : Agreed) {l₁ l₂ : List (Ev Message)}
    (heq : ProtoEquiv (proj (entries l₁)) (proj (entries l₂))) :
    ProtoEquiv (proj (entries (startPrefix a₁ l₁))) (proj (entries (startPrefix a₂ l₂))) := by
  obtain ⟨k₁, hk₁_le, hsp₁, hph₁, hmax₁⟩ := startPrefix_proj_eq_take a₁ l₁
  obtain ⟨k₂, hk₂_le, hsp₂, hph₂, hmax₂⟩ := startPrefix_proj_eq_take a₂ l₂
  have hlen : (proj (entries l₁)).length = (proj (entries l₂)).length := heq.length_eq
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    by_cases hlt : k₁ < k₂
    · have hph12 : phase a₁ ((proj (entries l₁)).take k₂) = .start := by
        rw [(heq.take k₂).phase_eq a₁ a₂]; exact hph₂
      exact hmax₁ k₂ hlt (by omega) hph12
    · have hgt : k₂ < k₁ := by omega
      have hph21 : phase a₂ ((proj (entries l₂)).take k₁) = .start := by
        rw [← (heq.take k₁).phase_eq a₁ a₂]; exact hph₁
      exact hmax₂ k₁ hgt (by omega) hph21
  rw [hsp₁, hsp₂, hk_eq]
  exact heq.take k₂

private theorem proj_entries_filter_empty (f : Ev Message → Bool)
    (hf : ∀ x, f x = true → proj (entries [x]) = []) :
    ∀ xs : List (Ev Message), proj (entries (xs.filter f)) = []
  | [] => rfl
  | x :: xs => by
    have ih := proj_entries_filter_empty f hf xs
    cases hfx : f x with
    | false => simp only [List.filter_cons, hfx, Bool.false_eq_true, ↓reduceIte]; exact ih
    | true =>
      simp only [List.filter_cons, hfx, ↓reduceIte]
      have h1 : x :: xs.filter f = [x] ++ xs.filter f := rfl
      rw [h1, proj_entries_append, hf x hfx, List.nil_append, ih]

private theorem proj_entries_listenCarried (a : Agreed) (l : List (Ev Message)) :
    proj (entries (listenCarried a l)) = proj (entries (startPrefix a l)) := by
  unfold listenCarried
  dsimp only
  rw [proj_entries_append, proj_entries_filter_empty, List.append_nil]
  intro x hx
  cases x with
  | entry en =>
    cases en with
    | user _ c =>
      cases c <;> simp [isListenerSetting] at hx <;> rfl
    | _ => simp at hx
  | _ => simp at hx

private theorem listenCarried_protoEquiv (a₁ a₂ : Agreed) {l₁ l₂ : List (Ev Message)}
    (heq : ProtoEquiv (proj (entries l₁)) (proj (entries l₂))) :
    ProtoEquiv (proj (entries (listenCarried a₁ l₁))) (proj (entries (listenCarried a₂ l₂))) := by
  rw [proj_entries_listenCarried, proj_entries_listenCarried]
  exact startPrefix_protoEquiv a₁ a₂ heq

private theorem nextStart_eq_of_protoEquiv {c₁ c₂ : Inc Message}
    {b₁ b₂ : Option (Inc Message)}
    (hs : c₁.start = c₂.start)
    (hb : b₁.map (fun b => b.start.isReopened) = b₂.map (fun b => b.start.isReopened))
    (heq : ProtoEquiv c₁.proto c₂.proto) :
    nextStart c₁.toConn (b₁.map Inc.toConn) = nextStart c₂.toConn (b₂.map Inc.toConn) := by
  unfold nextStart
  cases b₁ <;> cases b₂ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq] at hb ⊢
  · rcases heq with h | ⟨y₁, y₂, tail, h1, h2, _, _, _, hd1, hd2, _, _⟩
    · change c₁.toConn.proto = c₂.toConn.proto at h
      simp only [h, hs]
    · change c₁.toConn.proto = .received y₁ :: tail at h1
      change c₂.toConn.proto = .received y₂ :: tail at h2
      rw [h1, h2]
      cases tail with
      | nil => simp [hd1, hd2]
      | cons e rest => simp [hs]
  · simp only [Option.some.injEq] at hb
    rcases heq with h | ⟨y₁, y₂, tail, h1, h2, _, _, _, hd1, hd2, _, _⟩
    · change c₁.toConn.proto = c₂.toConn.proto at h
      simp only [h, hs, hb]
    · change c₁.toConn.proto = .received y₁ :: tail at h1
      change c₂.toConn.proto = .received y₂ :: tail at h2
      rw [h1, h2]
      cases tail with
      | nil => simp [hd1, hd2]
      | cons e rest => simp [hs, hb]

private theorem nextStart_fresh_iff (c : Conn Message) (b : Option (Conn Message)) :
    nextStart c b = .fresh ↔ nextStart c none = .fresh := by
  unfold nextStart
  cases c.proto.getLast? with
  | none => rfl
  | some ev =>
    cases ev with
    | received x =>
      by_cases h1 : x.d.action = .toListen
      · simp only [h1, ↓reduceIte]
        by_cases h2 : c.start = .reopened <;> simp [h2]
      · simp only [h1, ↓reduceIte]
    | closed _ cause =>
      cases cause <;> try rfl
      by_cases h2 : c.start = .reopened <;> simp [h2]
    | _ => rfl

private theorem flatten_prefix_split {α : Type} {a b c d : List α}
    (h : a ++ b = c ++ d) :
    (∃ s, a = c ++ s ∧ d = s ++ b) ∨ (∃ s, c = a ++ s ∧ b = s ++ d) := by
  by_cases hle : c.length ≤ a.length
  · left
    have h1 : a.take c.length = c := by
      have := congrArg (List.take c.length) h
      rw [List.take_append_of_le_length hle, List.take_left] at this
      exact this
    have h2 : a = c ++ a.drop c.length := by
      conv_lhs => rw [← List.take_append_drop c.length a, h1]
    refine ⟨a.drop c.length, h2, ?_⟩
    rw [h2, List.append_assoc] at h
    exact (List.append_cancel_left h).symm
  · right
    have hlt : a.length ≤ c.length := by omega
    have h1 : c.take a.length = a := by
      have := congrArg (List.take a.length) h
      rw [List.take_left, List.take_append_of_le_length hlt] at this
      exact this.symm
    have h2 : c = a ++ c.drop a.length := by
      conv_lhs => rw [← List.take_append_drop a.length c, h1]
    refine ⟨c.drop a.length, h2, ?_⟩
    rw [h2, List.append_assoc] at h
    exact List.append_cancel_left h

private theorem proto_eq_car_append_own (c : Inc Message) :
    c.proto = proj (entries c.carried) ++ proj (entries c.own) := by
  unfold Conn.proto Conn.log
  exact proj_entries_append c.carried c.own

private theorem align_incarnations {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {t : Nat} :
    ∀ (cs₁ cs₂ : List (Inc Message))
      (b₁ b₂ : Option (Inc Message)) (extra : List Event),
      Linked (b₁.map Inc.toConn) (cs₁.map Inc.toConn) →
      Linked (b₂.map Inc.toConn) (cs₂.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm cs₁ →
      IncReopens cfgOf secret tolPpm cs₂ →
      (∀ c, cs₂.getLast? = some c → ended c.proto = true → nextStart c.toConn = .fresh) →
      (∀ c ∈ cs₁, c.Ok cfgOf secret tolPpm cfg) →
      (∀ c ∈ cs₂, c.Ok cfgOf secret tolPpm cfg) →
      (∀ c ∈ cs₁, ∀ y m, c.carried = [.entry (.received y m)] →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false) →
      (b₁.map (fun b => b.start.isReopened) = b₂.map (fun b => b.start.isReopened) ∧
       ∀ p₁ p₂, b₁ = some p₁ → b₂ = some p₂ →
        ProtoEquiv p₁.proto p₂.proto ∧
        (∀ c₁ r₁ c₂ r₂, cs₁ = c₁ :: r₁ → cs₂ = c₂ :: r₂ → c₁.start = .reopened →
          (∃ x₁ m₁, p₁.log.getLast? = some (.entry (.received x₁ m₁))) ∧
          (∃ x₂ m₂, p₂.log.getLast? = some (.entry (.received x₂ m₂))))) →
      (cs₂ ≠ []) →
      (∀ c₁ r₁ c₂ r₂, cs₁ = c₁ :: r₁ → cs₂ = c₂ :: r₂ →
        c₁.start = c₂.start ∧ ProtoEquiv (proj (entries c₁.carried)) (proj (entries c₂.carried))) →
      (cs₂.map fun c => proj (entries c.own)).flatten =
        (cs₁.map fun c => proj (entries c.own)).flatten ++ extra →
      (∀ e ∈ extra, (∀ r, e ≠ .received r) ∧ t ≤ e.time) →
      ∀ init last₁, cs₁ = init ++ [last₁] → ended last₁.proto = false →
      last₁.proto = [] ∨
      ∃ c₂ rest₂ suf,
        (∃ pfx₂, cs₂ = pfx₂ ++ c₂ :: rest₂) ∧
        ¬ Superseded (rest₂.map Inc.toConn) ∧
        ProtoEquiv last₁.proto (c₂.proto.take last₁.proto.length) ∧
        c₂.proto = c₂.proto.take last₁.proto.length ++ suf ∧
        ∀ e ∈ suf, t ≤ e.time := by
  intro cs₁
  induction cs₁ with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ init last₁ hnil
    cases init <;> simp at hnil
  | cons c₁ r₁ ih =>
    intro cs₂ b₁ b₂ extra hlink₁ hlink₂ hreop₁ hreop₂ hlast₂ hok₁ hok₂ hreop_clean hb hne₂ hhead hflat hextra init last₁ hcs₁ hend₁
    cases cs₂ with
    | nil => exact absurd rfl hne₂
    | cons c₂ r₂ =>
      obtain ⟨hstart, hcar⟩ := hhead c₁ r₁ c₂ r₂ rfl rfl
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hflat
      obtain ⟨net₁, hnet₁, -, htr₁⟩ := hok₁ c₁ List.mem_cons_self
      obtain ⟨net₂, hnet₂, -, htr₂⟩ := hok₂ c₂ List.mem_cons_self
      have hv₁ := htr₁.2.2.2.2.1
      have hv₂ := htr₂.2.2.2.2.1
      cases r₁ with
      | nil =>
        -- `c₁ = last₁` (since `cs₁ = [c₁] = init ++ [last₁]`)
        have hlast_eq : c₁ = last₁ := by
          cases init with
          | nil => simp at hcs₁; exact hcs₁
          | cons a tl =>
            simp only [List.cons_append, List.cons.injEq] at hcs₁
            cases tl <;> simp at hcs₁
        subst hlast_eq
        simp only [List.map_nil, List.flatten_nil, List.nil_append] at hflat
        -- Show `proj (entries c₁.own)` is a prefix of `proj (entries c₂.own)`
        rcases flatten_prefix_split hflat with ⟨suf, hown₂, hr₂_sub⟩ | ⟨s, hown₁, hrem⟩
        · -- `proj (entries c₂.own) = proj (entries c₁.own) ++ suf`
          have hsuf_extra : ∀ e ∈ suf, (∀ r, e ≠ .received r) ∧ t ≤ e.time := by
            intro e he
            exact hextra e (by rw [hr₂_sub]; exact List.mem_append_left _ he)
          have hpeq_pre : ProtoEquiv c₁.proto (proj (entries c₂.carried) ++ proj (entries c₁.own)) := by
            rw [proto_eq_car_append_own c₁]
            exact hcar.append_right (proj (entries c₁.own))
          have hc₂_split : c₂.proto = (proj (entries c₂.carried) ++ proj (entries c₁.own)) ++ suf := by
            rw [proto_eq_car_append_own c₂, hown₂, List.append_assoc]
          have hlen_pre : (proj (entries c₂.carried) ++ proj (entries c₁.own)).length = c₁.proto.length :=
            hpeq_pre.length_eq.symm
          have htake₂ : c₂.proto.take c₁.proto.length = proj (entries c₂.carried) ++ proj (entries c₁.own) := by
            rw [hc₂_split, ← hlen_pre, List.take_left]
          -- `c₂` cannot be superseded in `c₂ :: r₂` (would require `.reopen` in `c₂.proto`, impossible!)
          have hns : ¬ Superseded (r₂.map Inc.toConn) := by
            intro hsup
            cases r₂ with
            | nil => simp [Superseded] at hsup
            | cons d₂ r₂' =>
              cases r₂' with
              | nil => simp [Superseded] at hsup
              | cons e₂ r₂'' =>
                simp only [List.map_cons, Superseded] at hsup
                have hfol : Follows (b₂.map Inc.toConn) c₂.toConn d₂.toConn := hlink₂.1
                have hns_reop : nextStart c₂.toConn (b₂.map Inc.toConn) = .reopened := by
                  rw [← hfol.2.1]; exact hsup.1
                unfold nextStart at hns_reop
                cases hgl : c₂.toConn.proto.getLast? with
                | none => rw [hgl] at hns_reop; cases hns_reop
                | some ev =>
                  rw [hgl] at hns_reop
                  cases ev with
                  | received rx =>
                    have hmem : Event.received rx ∈ c₂.proto := List.mem_of_getLast? hgl
                    rw [hc₂_split] at hmem
                    rcases List.mem_append.mp hmem with hmem_pre | hmem_suf
                    · -- Cannot be `.reopen` inside `proj (entries c₂.carried) ++ proj (entries c₁.own)` since `ended = false`!
                      have hact_reop : rx.d.action = .reopen := by
                        by_cases htl : rx.d.action = .toListen
                        · simp [htl] at hns_reop
                          split at hns_reop <;> cases hns_reop
                        · simp only [htl, ↓reduceIte] at hns_reop
                          by_cases hrp : rx.d.action = .reopen
                          · exact hrp
                          · simp [hrp] at hns_reop
                      have hend_pre : ended (proj (entries c₂.carried) ++ proj (entries c₁.own)) = false := by
                        rw [← hpeq_pre.ended_eq]; exact hend₁
                      have hwith : ∃ pre, (pre, Event.received rx) ∈
                          withPrefix (proj (entries c₂.carried) ++ proj (entries c₁.own)) := by
                        obtain ⟨a, b, hab⟩ := List.append_of_mem hmem_pre
                        refine ⟨a, ?_⟩
                        rw [hab, withPrefix_append]
                        exact List.mem_append_right _ (by simp [withPrefixAux])
                      obtain ⟨pre, hpre⟩ := hwith
                      have : ended (proj (entries c₂.carried) ++ proj (entries c₁.own)) = true := by
                        unfold ended
                        exact List.any_eq_true.mpr ⟨(pre, .received rx), hpre, by simp [hact_reop]⟩
                      rw [this] at hend_pre; cases hend_pre
                    · exact (hsuf_extra (.received rx) hmem_suf).1 rx rfl
                  | closed t cause =>
                    cases cause with
                    | toListenTimeout => by_cases hcr : c₂.start = .reopened <;> simp [hcr] at hns_reop
                    | _ => cases hns_reop
                  | _ => cases hns_reop
          refine Or.inr ⟨c₂, r₂, suf, ⟨[], rfl⟩, hns, ?_, ?_, fun e he => (hsuf_extra e he).2⟩
          · rw [htake₂]; exact hpeq_pre
          · rw [htake₂]; exact hc₂_split
        · -- `proj (entries c₁.own) = proj (entries c₂.own) ++ s`
          by_cases hs : s = []
          · subst hs
            simp only [List.append_nil] at hown₁
            have hpeq_pre : ProtoEquiv c₁.proto c₂.proto := by
              rw [proto_eq_car_append_own c₁, proto_eq_car_append_own c₂, hown₁]
              exact hcar.append_right (proj (entries c₂.own))
            have htake₂ : c₂.proto.take c₁.proto.length = c₂.proto := by
              rw [hpeq_pre.length_eq, List.take_length]
            have hns : ¬ Superseded (r₂.map Inc.toConn) := by
              intro hsup
              cases r₂ with
              | nil => simp [Superseded] at hsup
              | cons d₂ r₂' =>
                have hend₂ : ended c₂.proto = true := hlink₂.1.1
                rw [← hpeq_pre.ended_eq, hend₁] at hend₂; cases hend₂
            exact Or.inr ⟨c₂, r₂, [], ⟨[], rfl⟩, hns, by rw [htake₂]; exact hpeq_pre,
              by rw [htake₂, List.append_nil], fun _ h => by cases h⟩
          · -- `s ≠ []`: impossible because `c₂` must be followed by `d₂`, so `ended c₂.proto = true`
            -- contradicts `ValidTraceUntimed` on `c₁.proto`!
            cases r₂ with
            | nil =>
              simp only [List.map_nil, List.flatten_nil] at hrem
              have : s = [] := by
                have hlen := congrArg List.length hrem
                simp only [List.length_nil, List.length_append] at hlen
                exact List.eq_nil_of_length_eq_zero (by omega)
              exact absurd this hs
            | cons d₂ r₂' =>
              have hend₂ : ended c₂.proto = true := hlink₂.1.1
              have hpeq_sub : ProtoEquiv (proj (entries c₁.carried) ++ proj (entries c₂.own)) c₂.proto := by
                rw [proto_eq_car_append_own c₂]
                exact hcar.append_right (proj (entries c₂.own))
              have hend₁_pre : ended (proj (entries c₁.carried) ++ proj (entries c₂.own)) = true := by
                rw [hpeq_sub.ended_eq]; exact hend₂
              have hne_end : ended (proj (entries c₁.carried) ++ proj (entries c₂.own)) = false := by
                have hc₁_sp : c₁.proto = (proj (entries c₁.carried) ++ proj (entries c₂.own)) ++ s := by
                  rw [proto_eq_car_append_own c₁, hown₁, List.append_assoc]
                have hv₁' : ValidTraceUntimed cfgOf secret net₁ tolPpm c₁.agreed c₁.proto := hv₁
                rw [hc₁_sp] at hv₁'
                exact not_ended_strict_prefix hv₁' hs
              rw [hend₁_pre] at hne_end; cases hne_end
      | cons d₁ r₁' =>
        -- `c₁` is followed by `d₁`, so `ended c₁.proto = true`!
        have hend_c₁ : ended c₁.proto = true := hlink₁.1.1
        -- Show `proj (entries c₂.own) = proj (entries c₁.own)`!
        have hown_eq : proj (entries c₂.own) = proj (entries c₁.own) := by
          rcases flatten_prefix_split hflat with ⟨s, hown₂, _⟩ | ⟨s, hown₁, hrem⟩
          · by_cases hs : s = []
            · subst hs; simpa using hown₂
            · have hpeq_sub : ProtoEquiv c₁.proto (proj (entries c₂.carried) ++ proj (entries c₁.own)) := by
                rw [proto_eq_car_append_own c₁]
                exact hcar.append_right (proj (entries c₁.own))
              have hend₂_pre : ended (proj (entries c₂.carried) ++ proj (entries c₁.own)) = true := by
                rw [← hpeq_sub.ended_eq]; exact hend_c₁
              have hne_end : ended (proj (entries c₂.carried) ++ proj (entries c₁.own)) = false := by
                have hc₂_sp : c₂.proto = (proj (entries c₂.carried) ++ proj (entries c₁.own)) ++ s := by
                  rw [proto_eq_car_append_own c₂, hown₂, List.append_assoc]
                have hv₂' : ValidTraceUntimed cfgOf secret net₂ tolPpm c₂.agreed c₂.proto := hv₂
                rw [hc₂_sp] at hv₂'
                exact not_ended_strict_prefix hv₂' hs
              rw [hend₂_pre] at hne_end; cases hne_end
          · by_cases hs : s = []
            · subst hs; simpa using hown₁.symm
            · cases r₂ with
              | nil =>
                simp only [List.map_nil, List.flatten_nil] at hrem
                have : s = [] := by
                  have hlen := congrArg List.length hrem
                  simp only [List.length_nil, List.length_append] at hlen
                  exact List.eq_nil_of_length_eq_zero (by omega)
                exact absurd this hs
              | cons d₂ r₂' =>
                have hend₂ : ended c₂.proto = true := hlink₂.1.1
                have hpeq_sub : ProtoEquiv (proj (entries c₁.carried) ++ proj (entries c₂.own)) c₂.proto := by
                  rw [proto_eq_car_append_own c₂]
                  exact hcar.append_right (proj (entries c₂.own))
                have hend₁_pre : ended (proj (entries c₁.carried) ++ proj (entries c₂.own)) = true := by
                  rw [hpeq_sub.ended_eq]; exact hend₂
                have hne_end : ended (proj (entries c₁.carried) ++ proj (entries c₂.own)) = false := by
                  have hc₁_sp : c₁.proto = (proj (entries c₁.carried) ++ proj (entries c₂.own)) ++ s := by
                    rw [proto_eq_car_append_own c₁, hown₁, List.append_assoc]
                  have hv₁' : ValidTraceUntimed cfgOf secret net₁ tolPpm c₁.agreed c₁.proto := hv₁
                  rw [hc₁_sp] at hv₁'
                  exact not_ended_strict_prefix hv₁' hs
                rw [hend₁_pre] at hne_end; cases hne_end
        have hpeq_c : ProtoEquiv c₁.proto c₂.proto := by
          rw [proto_eq_car_append_own c₁, proto_eq_car_append_own c₂, hown_eq]
          exact hcar.append_right (proj (entries c₁.own))
        have hend_c₂ : ended c₂.proto = true := by rw [← hpeq_c.ended_eq]; exact hend_c₁
        have hns_eq : nextStart c₁.toConn (b₁.map Inc.toConn) = nextStart c₂.toConn (b₂.map Inc.toConn) :=
          nextStart_eq_of_protoEquiv hstart hb.1 hpeq_c
        rw [hown_eq] at hflat
        have hflat' : (r₂.map fun c => proj (entries c.own)).flatten =
            ((d₁ :: r₁').map fun c => proj (entries c.own)).flatten ++ extra :=
          List.append_cancel_left hflat
        -- Peel `init` for the recursive call (`init = c₁ :: init'`)
        have ⟨init', hinit'⟩ : ∃ init', d₁ :: r₁' = init' ++ [last₁] := by
          cases init with
          | nil => simp at hcs₁
          | cons a tl =>
            simp only [List.cons_append, List.cons.injEq] at hcs₁
            exact ⟨tl, hcs₁.2⟩
        cases r₂ with
        | nil =>
          -- `c₂` is the last element of `cs₂`, so `nextStart c₂ = .fresh`, hence `d₁.start = .fresh`,
          -- `d₁.carried = []`, and `proj (entries d₁.own) = []`, so `d₁.proto = []`, `r₁' = []`, `last₁ = d₁`!
          have hfresh₂ : nextStart c₂.toConn = .fresh := hlast₂ c₂ rfl hend_c₂
          have hd₁_start : d₁.start = .fresh := by
            rw [hlink₁.1.2.1, hns_eq, nextStart_fresh_iff]; exact hfresh₂
          have hd₁_car : d₁.carried = [] := by
            have hf := hlink₁.1.2.2; rw [hd₁_start] at hf; exact hf
          simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at hflat'
          have hd₁_own : proj (entries d₁.own) = [] := by
            have hlen := congrArg List.length hflat'
            simp only [List.length_nil, List.length_append] at hlen
            exact List.eq_nil_of_length_eq_zero (by omega)
          have hd₁_proto : d₁.proto = [] := by
            rw [proto_eq_car_append_own d₁, hd₁_car, hd₁_own]; rfl
          cases r₁' with
          | nil =>
            have : d₁ = last₁ := by
              cases init' with
              | nil => simp at hinit'; exact hinit'
              | cons _ tl =>
                simp only [List.cons_append, List.cons.injEq] at hinit'
                cases tl <;> simp at hinit'
            subst this
            exact Or.inl hd₁_proto
          | cons e₁ r₁'' =>
            have hend_d₁ : ended d₁.proto = true := hlink₁.2.1.1
            rw [hd₁_proto] at hend_d₁; cases hend_d₁
        | cons d₂ r₂' =>
          -- Step both lists forward! Prove `d₁.start = d₂.start` and `ProtoEquiv` of their `carried`!
          have hd_start : d₁.start = d₂.start := by
            rw [hlink₁.1.2.1, hlink₂.1.2.1, hns_eq]
          have hd_car : ProtoEquiv (proj (entries d₁.carried)) (proj (entries d₂.carried)) := by
            have hf₁ := hlink₁.1.2.2
            have hf₂ := hlink₂.1.2.2
            cases hds : d₁.start with
            | fresh =>
              rw [hds] at hf₁ hd_start; rw [← hd_start] at hf₂
              rw [hf₁, hf₂]; exact ProtoEquiv.refl _
            | listen =>
              rw [hds] at hf₁ hd_start; rw [← hd_start] at hf₂
              rw [hf₁, hf₂]
              exact listenCarried_protoEquiv c₁.agreed c₂.agreed hpeq_c
            | resumed _ =>
              rw [hds] at hf₁ hd_start; rw [← hd_start] at hf₂
              obtain ⟨b1c, hb1c, hcar1, _, _⟩ := hf₁
              obtain ⟨b2c, hb2c, hcar2, _, _⟩ := hf₂
              cases b₁ with
              | none => simp at hb1c
              | some p₁ =>
                cases b₂ with
                | none => simp at hb2c
                | some p₂ =>
                  simp only [Option.map_some, Option.some.injEq] at hb1c hb2c
                  subst hb1c; subst hb2c
                  obtain ⟨hp_eq, hreop_last⟩ := hb.2 p₁ p₂ rfl rfl
                  have hc₁_reop : c₁.start = .reopened := by
                    have hns₁ := hlink₁.1.2.1; rw [hds] at hns₁
                    unfold nextStart at hns₁
                    cases hgl : c₁.toConn.proto.getLast? with
                    | none => rw [hgl] at hns₁; cases hns₁
                    | some ev =>
                      rw [hgl] at hns₁
                      cases ev with
                      | received rx =>
                        by_cases htl : rx.d.action = .toListen
                        · simp only [htl, ↓reduceIte] at hns₁
                          by_cases hcr : c₁.toConn.start = .reopened
                          · exact hcr
                          · simp [hcr] at hns₁
                        · simp only [htl, ↓reduceIte] at hns₁
                          split at hns₁ <;> cases hns₁
                      | closed t cause =>
                        cases cause <;> (try cases hns₁)
                        by_cases hcr : c₁.toConn.start = .reopened
                        · exact hcr
                        · simp [hcr] at hns₁
                      | _ => cases hns₁
                  have hdrop_proj : ∀ (l : List (Ev Message)) (x : Rx) (m : RecvMore),
                      l.getLast? = some (.entry (.received x m)) →
                      proj (entries l.dropLast) = (proj (entries l)).dropLast := by
                    intro l x m hgl
                    have hne : l ≠ [] := fun h => by subst h; cases hgl
                    have hsp : l = l.dropLast ++ [.entry (.received x m)] := by
                      have h1 := List.dropLast_append_getLast hne
                      have h2 : l.getLast hne = .entry (.received x m) := by
                        rw [List.getLast?_eq_some_getLast hne] at hgl; exact Option.some.inj hgl
                      rw [h2] at h1; exact h1.symm
                    conv_rhs => rw [hsp, proj_entries_append]
                    simp [entries, proj, Entry.event?]
                  obtain ⟨⟨x₁, m₁, hgl₁⟩, ⟨x₂, m₂, hgl₂⟩⟩ :=
                    hreop_last c₁ (d₁ :: r₁') c₂ (d₂ :: r₂') rfl rfl hc₁_reop
                  rw [hcar1, hcar2, hdrop_proj _ x₁ m₁ hgl₁, hdrop_proj _ x₂ m₂ hgl₂]
                  exact hp_eq.dropLast
            | reopened =>
              rw [hds] at hf₁ hd_start; rw [← hd_start] at hf₂
              obtain ⟨x₁, y₁, m₁, hgl₁, hcar₁⟩ := hf₁
              obtain ⟨x₂, y₂, m₂, hgl₂, hcar₂⟩ := hf₂
              rw [hcar₁, hcar₂]
              simp only [entries, proj, Entry.event?]
              -- From `IncReopens`, `y₁` and `y₂` match `c₁.proto.getLast?` and `c₂.proto.getLast?`!
              have hr₁_ok := hreop₁.1 hds net₁ hnet₁
              have hr₂_ok := hreop₂.1 hd_start.symm net₂ hnet₂
              obtain ⟨x₁', y₁', tail₁, hglp₁, hact₁, hop₁, ht₁, hby₁, har₁⟩ := hr₁_ok.2.2.1
              obtain ⟨x₂', y₂', tail₂, hglp₂, hact₂, hop₂, ht₂, hby₂, har₂⟩ := hr₂_ok.2.2.1
              have hy₁_eq : y₁ = y₁' := by
                have hp₁ : d₁.proto = .received y₁ :: proj (entries d₁.own) := by
                  rw [proto_eq_car_append_own d₁, hcar₁]; rfl
                rw [hp₁] at hop₁; cases hop₁; rfl
              have hy₂_eq : y₂ = y₂' := by
                have hp₂ : d₂.proto = .received y₂ :: proj (entries d₂.own) := by
                  rw [proto_eq_car_append_own d₂, hcar₂]; rfl
                rw [hp₂] at hop₂; cases hop₂; rfl
              subst hy₁_eq; subst hy₂_eq
              have hx_eq : x₁' = x₂' := by
                rcases hpeq_c with heq | ⟨u₁, u₂, tl, h1, h2, _, _, _, hu1, hu2, _, _⟩
                · rw [heq] at hglp₁; rw [hglp₁] at hglp₂; cases hglp₂; rfl
                · rw [h1] at hglp₁; rw [h2] at hglp₂
                  cases tl with
                  | nil =>
                    simp at hglp₁; subst hglp₁; rw [hact₁] at hu1; cases hu1
                  | cons e rest =>
                    simp at hglp₁ hglp₂; rw [hglp₁] at hglp₂; cases hglp₂; rfl
              subst hx_eq
              -- Get `y₁.d.action = .process` and `y₂.d.action = .process` via `reopen_action_process`!
              have hrec_old₁ : RecvOk net₁ (cfgOf secret) c₁.agreed c₁.proto.dropLast x₁' := by
                have hne : c₁.proto ≠ [] := fun h => by rw [h] at hglp₁; cases hglp₁
                have hsp : c₁.proto = c₁.proto.dropLast ++ [.received x₁'] := by
                  have h1 := List.dropLast_append_getLast hne
                  have h2 : c₁.proto.getLast hne = .received x₁' := by
                    rw [List.getLast?_eq_some_getLast hne] at hglp₁; exact Option.some.inj hglp₁
                  rw [h2] at h1; exact h1.symm
                have hmem : (c₁.proto.dropLast, Event.received x₁') ∈ withPrefix c₁.proto := by
                  have h0 : (c₁.proto.dropLast, Event.received x₁') ∈
                      withPrefix (c₁.proto.dropLast ++ [.received x₁']) := by
                    rw [withPrefix_append]; exact List.mem_append_right _ (by simp [withPrefixAux])
                  rwa [← hsp] at h0
                exact (hv₁.2.2.2.2.2.2.2.2.2.2 _ hmem).2.2.2.2.2.2
              have hrec_old₂ : RecvOk net₂ (cfgOf secret) c₂.agreed c₂.proto.dropLast x₁' := by
                have hne : c₂.proto ≠ [] := fun h => by rw [h] at hglp₂; cases hglp₂
                have hsp : c₂.proto = c₂.proto.dropLast ++ [.received x₁'] := by
                  have h1 := List.dropLast_append_getLast hne
                  have h2 : c₂.proto.getLast hne = .received x₁' := by
                    rw [List.getLast?_eq_some_getLast hne] at hglp₂; exact Option.some.inj hglp₂
                  rw [h2] at h1; exact h1.symm
                have hmem : (c₂.proto.dropLast, Event.received x₁') ∈ withPrefix c₂.proto := by
                  have h0 : (c₂.proto.dropLast, Event.received x₁') ∈
                      withPrefix (c₂.proto.dropLast ++ [.received x₁']) := by
                    rw [withPrefix_append]; exact List.mem_append_right _ (by simp [withPrefixAux])
                  rwa [← hsp] at h0
                exact (hv₂.2.2.2.2.2.2.2.2.2.2 _ hmem).2.2.2.2.2.2
              have hrec_new₁ : RecvOk net₁ (cfgOf secret) d₁.agreed [] y₁ := by
                have hmem : ([], Event.received y₁) ∈ withPrefix d₁.proto := by
                  rw [hop₁]; simp [withPrefix, withPrefixAux]
                exact (hr₁_ok.2.1.2.2.2.2.2.2.2.2.2.2 _ hmem).2.2.2.2.2.2
              have hrec_new₂ : RecvOk net₂ (cfgOf secret) d₂.agreed [] y₂ := by
                have hmem : ([], Event.received y₂) ∈ withPrefix d₂.proto := by
                  rw [hop₂]; simp [withPrefix, withPrefixAux]
                exact (hr₂_ok.2.1.2.2.2.2.2.2.2.2.2.2 _ hmem).2.2.2.2.2.2
              have hd1p : y₁.d.action = .process := reopen_action_process hrec_old₁ hact₁ har₁ hrec_new₁
              have hd2p : y₂.d.action = .process := reopen_action_process hrec_old₂ hact₂ har₂ hrec_new₂
              have ⟨hy1q, hy1f⟩ := hreop_clean d₁ (List.mem_cons_of_mem _ List.mem_cons_self) y₁ m₁ hcar₁
              exact Or.inr ⟨y₁, y₂, [], rfl, rfl, ht₁.trans ht₂.symm, hby₁.trans hby₂.symm,
                har₁.trans har₂.symm, hd1p, hd2p, hy1q, hy1f⟩
          obtain hres := ih (d₂ :: r₂') (some c₁) (some c₂) extra
            hlink₁.2 hlink₂.2 hreop₁.2 hreop₂.2
            (fun c hc => hlast₂ c (by simpa using hc))
            (fun c hc => hok₁ c (List.mem_cons_of_mem _ hc))
            (fun c hc => hok₂ c (List.mem_cons_of_mem _ hc))
            (fun c hc => hreop_clean c (List.mem_cons_of_mem _ hc))
            ⟨by simp [hstart], fun p₁ p₂ h1 h2 => by
              cases h1; cases h2
              refine ⟨hpeq_c, fun a₁ b₁' a₂ b₂' ha₁ ha₂ hreop => ?_⟩
              cases ha₁; cases ha₂
              have hf₁ := hlink₁.1.2.2; rw [hreop] at hf₁
              have hf₂ := hlink₂.1.2.2; rw [← hd_start, hreop] at hf₂
              obtain ⟨x₁, _, m₁, hgl₁, _⟩ := hf₁
              obtain ⟨x₂, _, m₂, hgl₂, _⟩ := hf₂
              exact ⟨⟨x₁, m₁, hgl₁⟩, ⟨x₂, m₂, hgl₂⟩⟩⟩
            (List.cons_ne_nil _ _)
            (fun a₁ b₁' a₂ b₂' h1 h2 => by cases h1; cases h2; exact ⟨hd_start, hd_car⟩)
            hflat' hextra init' last₁ hinit' hend₁
          rcases hres with hnil | ⟨c_fin, rest_fin, suf, ⟨pfx₂, hpfx₂⟩, hns, hpeq_fin, hcfin_sp, hsuf⟩
          · exact Or.inl hnil
          · exact Or.inr ⟨c_fin, rest_fin, suf, ⟨c₂ :: pfx₂, by rw [hpfx₂]; rfl⟩,
              hns, hpeq_fin, hcfin_sp, hsuf⟩

/-! ## Top-level `RecReads` alignment and `Recoverable` ACK-deadline extraction -/

theorem recReads_prefix_proto_align {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {slog₁ slog₂ : List (Tagged Message)} {cs₁ cs₂ : List (Inc Message)}
    {init : List (Inc Message)} {last₁ : Inc Message} {t : Nat}
    (h1 : RecReads cfgOf secret tolPpm cfg slog₁ cs₁)
    (h2 : RecReads cfgOf secret tolPpm cfg (slog₁ ++ slog₂) cs₂)
    (hcs₁ : cs₁ = init ++ [last₁])
    (hend₁ : ended last₁.proto = false)
    (hreop_clean : ∀ c ∈ cs₁, ∀ y m, c.carried = [.entry (.received y m)] →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false)
    (hown₂ : ∀ x ∈ slog₂, x.ev.below = [])
    (hfrom₂ : ∀ x ∈ slog₂, ∀ te, x.ev.time = some te → t ≤ te) :
    last₁.proto = [] ∨
    ∃ c₂ rest₂ suf,
      (∃ pfx₂, cs₂ = pfx₂ ++ c₂ :: rest₂) ∧
      ¬ Superseded (rest₂.map Inc.toConn) ∧
      ProtoEquiv last₁.proto (c₂.proto.take last₁.proto.length) ∧
      c₂.proto = c₂.proto.take last₁.proto.length ++ suf ∧
      ∀ e ∈ suf, t ≤ e.time := by
  obtain ⟨⟨c₁₀, r₁₀, hne₁, hst₁, hcar₁⟩, hlink₁, _, hreop₁, _, hmap₁, _, _, hok₁⟩ := h1
  obtain ⟨⟨c₂₀, r₂₀, hne₂, hst₂, hcar₂⟩, hlink₂, _, hreop₂, hlast₂, hmap₂, _, _, hok₂⟩ := h2
  have hflat : (cs₂.map fun c => proj (entries c.own)).flatten =
      (cs₁.map fun c => proj (entries c.own)).flatten ++ proj (entries (slog₂.map Tagged.ev)) := by
    rw [flatten_proj_entries, flatten_proj_entries, ← hmap₁, ← hmap₂,
      List.map_append, proj_entries_append]
  have hextra : ∀ e ∈ proj (entries (slog₂.map Tagged.ev)), (∀ r, e ≠ .received r) ∧ t ≤ e.time := by
    intro e he
    obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp he
    have hmem_ev : ∀ xs : List (Tagged Message), ent ∈ entries (xs.map Tagged.ev) →
        ∃ x ∈ xs, (x.ev = .entry ent ∨ ∃ t0 s err, x.ev = .reset t0 s err ∧ ent = .optionReset t0 s.bytes err) := by
      intro xs
      induction xs with
      | nil => intro h; cases h
      | cons x rest ih =>
        intro h
        cases hx : x.ev with
        | entry en =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inl hx⟩
          · obtain ⟨y, hy, hyev⟩ := ih hr
            exact ⟨y, List.mem_cons_of_mem _ hy, hyev⟩
        | dropped _ _ _ =>
          simp only [List.map_cons, hx, entries] at h
          obtain ⟨y, hy, hyev⟩ := ih h
          exact ⟨y, List.mem_cons_of_mem _ hy, hyev⟩
        | reset t0 s err =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inr ⟨t0, s, err, hx, rfl⟩⟩
          · obtain ⟨y, hy, hyev⟩ := ih hr
            exact ⟨y, List.mem_cons_of_mem _ hy, hyev⟩
    obtain ⟨x, hx, hxe⟩ := hmem_ev slog₂ hent
    rcases hxe with hxe | ⟨t0, s, err, hxe, rfl⟩
    · have hbl := hown₂ x hx
      rw [hxe] at hbl
      have hxt : x.ev.time = some ent.time := by rw [hxe]; rfl
      have htle : t ≤ ent.time := hfrom₂ x hx ent.time hxt
      cases ent with
      | received r m => simp [Ev.below] at hbl
      | sent tx m =>
        simp [Entry.event?] at hev; subst hev
        exact ⟨(fun _ h => by cases h), htle⟩
      | wire w =>
        simp [Entry.event?] at hev; subst hev
        refine ⟨fun r hw => ?_, htle⟩
        subst hw
        have hx_in : x.ev ∈ (cs₂.map (·.own)).flatten := by
          rw [← hmap₂]
          exact List.mem_map.mpr ⟨x, List.mem_append_right _ hx, rfl⟩
        obtain ⟨ow, how_m, hx_ow⟩ := List.mem_flatten.mp hx_in
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp how_m
        have hent_in : Entry.wire (.received r) ∈ entries c.log := by
          unfold Conn.log; rw [entries_append]
          apply List.mem_append_right
          have hmem_e : ∀ ys : List (Ev Message), Ev.entry (Entry.wire (.received r)) ∈ ys →
              Entry.wire (.received r) ∈ entries ys := by
            intro ys
            induction ys with
            | nil => intro h; cases h
            | cons a tl ihy =>
              intro h
              rcases List.mem_cons.mp h with rfl | htl
              · exact List.mem_cons_self
              · cases a <;> simp only [entries]
                · exact List.mem_cons_of_mem _ (ihy htl)
                · exact ihy htl
                · exact List.mem_cons_of_mem _ (ihy htl)
          exact hmem_e c.own (hxe ▸ hx_ow)
        obtain ⟨_, _, _, htr_c⟩ := hok₂ c hc
        exact htr_c.1 _ hent_in
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact ⟨(fun _ h => by cases h), htle⟩
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
    · simp [Entry.event?] at hev
  exact align_incarnations cs₁ cs₂ none none (proj (entries (slog₂.map Tagged.ev)))
    hlink₁ hlink₂ hreop₁ hreop₂ hlast₂ hok₁ hok₂ hreop_clean
    ⟨rfl, fun _ _ h => by cases h⟩
    (by rw [hne₂]; exact List.cons_ne_nil _ _)
    (fun a₁ b₁' a₂ b₂' ha₁ ha₂ => by
      rw [hne₁] at ha₁; rw [hne₂] at ha₂; cases ha₁; cases ha₂
      rw [hst₁, hst₂, hcar₁, hcar₂]; exact ⟨rfl, ProtoEquiv.refl _⟩)
    hflat hextra init last₁ hcs₁ hend₁

private theorem incLive_of_split {P : Inc Message → Prop} :
    ∀ {pfx : List (Inc Message)} {c : Inc Message} {rest : List (Inc Message)},
      IncLive P (pfx ++ c :: rest) → ¬ Superseded (rest.map Inc.toConn) → P c
  | [], _, _, ⟨hc, _⟩, hns => hc hns
  | _ :: _, _, _, ⟨_, htl⟩, hns => incLive_of_split htl hns

private theorem ended_of_prefix_ended {p₁ p₂ : List Event} (h : ended p₁ = true) :
    ended (p₁ ++ p₂) = true := by
  induction p₂ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton pre e ih =>
    rw [← List.append_assoc, ResetProgress.ended_append, ih]; rfl

/-- Master extraction from `(HostCalls.form ...).Recoverable l t`:
for any record `nm ∈ names (toHostLog l)` whose last incarnation `last_l` in `cs_l` is live
(`ended last_l.proto = false`) with all protocol event times `≤ t`, extracts BOTH:
1. `AckDeadlinesOkCalls l nm last_l.agreed last_l.proto`, AND
2. `hfresh` at time `t` (with `D := AckDeferredBelow l nm`). -/
theorem ackDeadlines_and_fresh_of_recoverable {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {cs_l : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last_l : Inc Message} {t : Nat}
    (hrec : (HostCalls.form Message cfgOf secret tolPpm cfg).Recoverable l t)
    (hreads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs_l)
    (hnm : nm ∈ names (toHostLog l))
    (hcs : cs_l nm = init ++ [last_l])
    (hend : ended last_l.proto = false)
    (hreop_clean : ∀ c ∈ cs_l nm, ∀ y m, c.carried = [.entry (.received y m)] →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false)
    (hproto_le : ∀ e ∈ last_l.proto, e.time ≤ t) :
    AckDeadlinesOkCalls l nm last_l.agreed last_l.proto ∧
    ∀ i r, last_l.proto[i]? = some (.received r) →
      needsAck last_l.agreed (last_l.proto.take i) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, i < k ∧ k < last_l.proto.length ∧ last_l.proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx last_l.agreed (last_l.proto.take i) r tx = true) ∨
      AckDeferredBelow l nm r := by
  obtain ⟨ext, hown, hfrom, ⟨⟨cs_fin, hreads_fin, hack_fin, hlive_fin⟩, -, -, -⟩⟩ := hrec
  have hnm_fin : nm ∈ names (toHostLog (l ++ ext)) := by
    rw [toHostLog_append, names_append]; exact List.mem_append_left _ hnm
  have hrec_l := hreads.1 nm hnm
  have hrec_fin := hreads_fin.1 nm hnm_fin
  rw [toHostLog_append, subLog_append] at hrec_fin
  have htag_ext : ∀ x ∈ subLog nm (toHostLog ext), x.ev.below = [] ∧ ∀ te, x.ev.time = some te → t ≤ te := by
    have htags : ∀ x ∈ subLog nm (toHostLog ext), ∃ p, TagOk p x := by
      intro x hx
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      have hk := hrec_fin.2.2.2.2.2.2.2.1 ((subLog nm (toHostLog l)).length + j) x (by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hj)
      obtain ⟨c, _, htag⟩ := hk
      exact ⟨c.pair, htag⟩
    intro x hx
    obtain ⟨p, htag⟩ := htags x hx
    have hmem_ext : ∀ xs : List (CallsEv Message), x ∈ subLog nm (toHostLog xs) →
        (∀ e ∈ xs, (HostCalls.form Message cfgOf secret tolPpm cfg).Own e) →
        (∀ e ∈ xs, ∀ te, e.time = some te → t ≤ te) →
        x.ev.below = [] ∧ ∀ te, x.ev.time = some te → t ≤ te := by
      intro xs
      induction xs with
      | nil => intro h _ _; cases h
      | cons e rest ih =>
        intro h hown_s hfrom_s
        have hown_r := fun a ha => hown_s a (List.mem_cons_of_mem _ ha)
        have hfrom_r := fun a ha => hfrom_s a (List.mem_cons_of_mem _ ha)
        have he_own := hown_s e List.mem_cons_self
        have he_from := hfrom_s e List.mem_cons_self
        cases e with
        | host hev =>
          cases hev with
          | conn n y =>
            simp only [toHostLog, subLog] at h
            by_cases hn : n = nm
            · subst hn; simp only [↓reduceIte, List.mem_cons] at h
              rcases h with rfl | hr
              · refine ⟨?_, fun te hte => he_from te hte⟩
                have h1 : CallsEv.below (CallsEv.host (HostEv.conn n x)) = [] := he_own.1
                simp only [CallsEv.below, HostEv.below, Tagged.below, List.map_eq_nil_iff] at h1
                cases hbl : x.ev.below with
                | nil => rfl
                | cons b bs =>
                  rw [hbl] at h1; simp only [List.flatMap_cons, List.append_eq_nil_iff] at h1
                  cases b with
                  | segment s =>
                    have haddr : x.ev.addressed = true := by
                      cases hxe : x.ev with
                      | entry en =>
                        cases en with
                        | received _ _ => rfl
                        | wire w => cases w <;> simp [hxe, Ev.below] at hbl
                        | _ => simp [hxe, Ev.below] at hbl
                      | dropped _ _ _ => rfl
                      | reset _ _ _ => rfl
                    have hp_some : x.pair = some p := htag.2.1 haddr
                    rw [hp_some] at h1; simp at h1
                  | _ => simp at h1
              · exact ih hr hown_r hfrom_r
            · simp only [hn, ↓reduceIte] at h; exact ih h hown_r hfrom_r
          | closed _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | listen _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | ignored _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | discarded _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | refused _ _ _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above, HostEv.above] at h1
        | queueReport n t0 rep =>
          simp only [toHostLog, subLog] at h
          by_cases hn : n = nm
          · subst hn; simp only [↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · refine ⟨rfl, fun te hte => ?_⟩
              simp only [Ev.time, Entry.time, Option.some.injEq] at hte; subst hte
              exact he_from t0 rfl
            · exact ih hr hown_r hfrom_r
          · simp only [hn, ↓reduceIte] at h; exact ih h hown_r hfrom_r
        | negativeAdvice n _ t0 =>
          simp only [toHostLog, subLog] at h
          by_cases hn : n = nm
          · subst hn; simp only [↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · refine ⟨rfl, fun te hte => ?_⟩
              simp only [Ev.time, Entry.time, Option.some.injEq] at hte; subst hte
              exact he_from t0 rfl
            · exact ih hr hown_r hfrom_r
          · simp only [hn, ↓reduceIte] at h; exact ih h hown_r hfrom_r
        | closedOwe _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | listenOwe _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | connRstOwe _ _ _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | abortOwe _ _ _ _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | unsentReply _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unsentConnReply _ _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unsentSeg _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unmatchedIcmp _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unmatchedPath _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | hostRefused _ _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | localSetting _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | upperRefusal _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | flushAbort _ _ | sendReply _ _ _ _ | sendConnReply _ _ _ _ _
        | deferred _ _ | pullReport _ _ _ | clockTick _ =>
          simp only [toHostLog] at h; exact ih h hown_r hfrom_r
    exact hmem_ext ext hx hown hfrom
  rcases recReads_prefix_proto_align hrec_l hrec_fin hcs hend hreop_clean
      (fun x hx => (htag_ext x hx).1) (fun x hx => (htag_ext x hx).2) with
    hnil | ⟨c₂, rest₂, suf, ⟨pfx₂, hpfx₂⟩, hns, hpeq, hc₂_sp, hsuf⟩
  · rw [hnil]
    exact ⟨fun i _ _ _ hi => by simp at hi, fun i _ hi => by simp at hi⟩
  · have hc₂_mem : c₂ ∈ cs_fin nm := by rw [hpfx₂]; exact List.mem_append_right _ List.mem_cons_self
    have hdead₂ : AckDeadlinesOkCalls (l ++ ext) nm c₂.agreed c₂.proto := hack_fin nm hnm_fin c₂ hc₂_mem
    have hfin₂ : IncFinishedCalls cfgOf secret tolPpm cfg (l ++ ext) nm c₂ := by
      have hl := hlive_fin nm hnm_fin; rw [hpfx₂] at hl
      exact incLive_of_split hl hns
    obtain ⟨_, _, _, _, _, _, hfinAck₂, -⟩ := hfin₂
    obtain ⟨net₁, _, _, htr₁⟩ := hrec_l.2.2.2.2.2.2.2.2 last_l (by rw [hcs]; simp)
    obtain ⟨net₂, _, _, htr₂⟩ := hrec_fin.2.2.2.2.2.2.2.2 c₂ hc₂_mem
    have he₁ : ∀ pe ∈ withPrefix last_l.proto, EventOk net₁ (cfgOf secret) last_l.agreed pe :=
      htr₁.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
    have he₂ : ∀ pe ∈ withPrefix (c₂.proto.take last_l.proto.length), EventOk net₂ (cfgOf secret) c₂.agreed pe :=
      fun pe hpe => htr₂.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 pe (withPrefix_take_subset c₂.proto last_l.proto.length pe hpe)
    have hlen_pre : (c₂.proto.take last_l.proto.length).length = last_l.proto.length := hpeq.length_eq.symm
    have hdef_down : ∀ r₁ r₂ : Rx, r₁.t = r₂.t → r₁.t + ackDelayMs ≤ t →
        AckDeferredBelow (l ++ ext) nm r₂ → AckDeferredBelow l nm r₁ := by
      intro r₁ r₂ ht_eq hle ⟨t_def, hmem, hrle, hlt⟩
      rw [← ht_eq] at hrle hlt
      rcases List.mem_append.mp hmem with hl | hext
      · exact ⟨t_def, hl, hrle, hlt⟩
      · have hge := hfrom (.deferred t_def nm) hext t_def rfl
        omega
    have hget_pre : ∀ k, k < last_l.proto.length →
        c₂.proto[k]? = (c₂.proto.take last_l.proto.length)[k]? := by
      intro k hk
      conv_lhs => rw [hc₂_sp]
      rw [List.getElem?_append_left (by omega)]
    have htake_pre : ∀ k, k ≤ last_l.proto.length →
        c₂.proto.take k = (c₂.proto.take last_l.proto.length).take k := by
      intro k hk
      rw [List.take_take, Nat.min_eq_left hk]
    refine ⟨?_, ?_⟩
    · -- 1. `AckDeadlinesOkCalls l nm last_l.agreed last_l.proto`
      intro i j r₁ hij hi₁ hneeds₁ ⟨e₁, hj₁, hge₁⟩
      have hj_lt : j < last_l.proto.length := (List.getElem?_eq_some_iff.mp hj₁).1
      have hi_lt : i < last_l.proto.length := by omega
      obtain ⟨r₂, hi₂_pre, hrt, _, _⟩ := hpeq.rx_fields_at hi₁
      have hi₂ : c₂.proto[i]? = some (.received r₂) := by rw [hget_pre i hi_lt]; exact hi₂_pre
      have hneeds₂ : needsAck c₂.agreed (c₂.proto.take i) r₂ = true := by
        rw [htake_pre i (Nat.le_of_lt hi_lt)]
        exact hpeq.needsAck_imp i r₁ r₂ hi₁ hi₂_pre he₁ he₂ hneeds₁
      have hj₂ : c₂.proto[j]? = some e₁ := by
        rw [hget_pre j hj_lt]
        rcases hpeq with h | ⟨y₁, y₂, tail, h1, h2, -⟩
        · rw [← h]; exact hj₁
        · rw [h1] at hj₁; rw [h2]
          cases j with
          | zero => omega
          | succ j' => simpa using hj₁
      have he₁_le_t : e₁.time ≤ t := hproto_le e₁ (List.mem_of_getElem? hj₁)
      have hge₂ : ∃ e, c₂.proto[j]? = some e ∧ r₂.t + ackDelayMs ≤ e.time :=
        ⟨e₁, hj₂, by omega⟩
      rcases hdead₂ i j r₂ hij hi₂ hneeds₂ hge₂ with ⟨k, tx, hik, hkj, hk₂, htk, hacks₂⟩ | hdef₂
      · have hk_lt : k < last_l.proto.length := by omega
        have hk₂_pre : (c₂.proto.take last_l.proto.length)[k]? = some (.sent tx) := by
          rw [← hget_pre k hk_lt]; exact hk₂
        have hk₁ : last_l.proto[k]? = some (.sent tx) := hpeq.tx_at hk₂_pre
        have hacks₁ : acksRx last_l.agreed (last_l.proto.take i) r₁ tx = true := by
          rw [htake_pre i (Nat.le_of_lt hi_lt)] at hacks₂
          exact hpeq.acksRx_of_tx hik hi₁ hi₂_pre hk₁ hk₂_pre he₁ he₂ hneeds₁ hacks₂
        exact Or.inl ⟨k, tx, hik, hkj, hk₁, by omega, hacks₁⟩
      · exact Or.inr (hdef_down r₁ r₂ hrt (by omega) hdef₂)
    · -- 2. `hfresh` at time `t`
      intro i r₁ hi₁ hneeds₁ hle₁
      have hi_lt : i < last_l.proto.length := (List.getElem?_eq_some_iff.mp hi₁).1
      obtain ⟨r₂, hi₂_pre, hrt, _, _⟩ := hpeq.rx_fields_at hi₁
      have hi₂ : c₂.proto[i]? = some (.received r₂) := by rw [hget_pre i hi_lt]; exact hi₂_pre
      have hneeds₂ : needsAck c₂.agreed (c₂.proto.take i) r₂ = true := by
        rw [htake_pre i (Nat.le_of_lt hi_lt)]
        exact hpeq.needsAck_imp i r₁ r₂ hi₁ hi₂_pre he₁ he₂ hneeds₁
      rcases hfinAck₂ i r₂ hi₂ hneeds₂ with ⟨k, tx, hik, hk₂, htime_or_def, hacks₂⟩ | ⟨k, e, hik, hk₂, htime_or_def, hend_tk⟩
      · rcases htime_or_def with htk | hdef₂
        · have hk_lt : k < last_l.proto.length := by
            by_contra hge
            have hk_ge : (c₂.proto.take last_l.proto.length).length ≤ k := by omega
            rw [hc₂_sp, List.getElem?_append_right hk_ge] at hk₂
            have hge_t := hsuf (.sent tx) (List.mem_of_getElem? hk₂)
            change t ≤ tx.t at hge_t
            omega
          have hk₂_pre : (c₂.proto.take last_l.proto.length)[k]? = some (.sent tx) := by
            rw [← hget_pre k hk_lt]; exact hk₂
          have hk₁ : last_l.proto[k]? = some (.sent tx) := hpeq.tx_at hk₂_pre
          have hacks₁ : acksRx last_l.agreed (last_l.proto.take i) r₁ tx = true := by
            rw [htake_pre i (Nat.le_of_lt hi_lt)] at hacks₂
            exact hpeq.acksRx_of_tx hik hi₁ hi₂_pre hk₁ hk₂_pre he₁ he₂ hneeds₁ hacks₂
          exact Or.inl ⟨k, tx, hik, hk_lt, hk₁, by omega, hacks₁⟩
        · exact Or.inr (hdef_down r₁ r₂ hrt hle₁ hdef₂)
      · rcases htime_or_def with het | hdef₂
        · have hk_lt : k < last_l.proto.length := by
            by_contra hge
            have hk_ge : (c₂.proto.take last_l.proto.length).length ≤ k := by omega
            rw [hc₂_sp, List.getElem?_append_right hk_ge] at hk₂
            have hge_t := hsuf e (List.mem_of_getElem? hk₂)
            omega
          have htk_eq : c₂.proto.take (k + 1) = (c₂.proto.take last_l.proto.length).take (k + 1) :=
            htake_pre (k + 1) (by omega)
          rw [htk_eq] at hend_tk
          have hend_pre : ended (last_l.proto.take (k + 1)) = true := by
            rw [(hpeq.take (k + 1)).ended_eq]; exact hend_tk
          have hend_all : ended last_l.proto = true := by
            conv_lhs => rw [← List.take_append_drop (k + 1) last_l.proto]
            exact ended_of_prefix_ended hend_pre
          rw [hend_all] at hend; cases hend
        · exact Or.inr (hdef_down r₁ r₂ hrt hle₁ hdef₂)

#print axioms recReads_prefix_proto_align
#print axioms ackDeadlines_and_fresh_of_recoverable

/-! ## Closed-incarnation alignment & timed `FinishedAckOkCalls` extraction -/

theorem finishedAckOkCalls_of_ended_ackDeadlines {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {l : List (CallsEv Message)} {nm : Nat} {a : Agreed} {p : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = true)
    (hdead : AckDeadlinesOkCalls l nm a p) :
    FinishedAckOkCalls l nm a p := by
  intro i r hi hneeds
  have hilt : i < p.length := (List.getElem?_eq_some_iff.mp hi).1
  have hne : p ≠ [] := fun h => by subst h; simp at hilt
  let j := p.length - 1
  have hjlt : j < p.length := by omega
  have hj : p[j]? = some (p[j]'hjlt) := List.getElem?_eq_getElem hjlt
  set e_last := p[j]'hjlt
  have hij : i < j := by
    by_contra hge
    have heq : i = j := by omega
    subst heq
    have hsp : p = p.take j ++ [.received r] := by
      have h1 := List.take_append_drop j p
      have h2 : p.drop j = [e_last] := by
        have hlen_d : (p.drop j).length = 1 := by simp [j]; omega
        cases hd : p.drop j with
        | nil => rw [hd] at hlen_d; simp at hlen_d
        | cons x xs =>
          rw [hd] at hlen_d
          simp only [List.length_cons] at hlen_d
          have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hxs
          have hx : (p.drop j)[0]? = some x := by rw [hd]; rfl
          rw [List.getElem?_drop, Nat.add_zero, hj] at hx
          cases hx; rfl
      have her : e_last = .received r := by rw [hj] at hi; exact Option.some.inj hi
      conv_lhs => rw [← h1]
      rw [h2, her]
    have hev_j : EventOk net (cfgOf secret) a (p.take j, .received r) :=
      hv.2.2.2.2.2.2.2.2.2.2 _ (withPrefix_getElem?_mem hi)
    have hend_pre : ended (p.take j) = false := hev_j.2.1
    have hend' : ended (p.take j ++ [.received r]) = true := hsp ▸ hend
    rw [ResetProgress.ended_append, hend_pre, Bool.false_or] at hend'
    have htk_f : r.taken = false := by
      unfold Rx.taken
      cases hact : r.d.action <;> simp [hact] at hend' ⊢
    unfold needsAck at hneeds
    rw [htk_f, Bool.false_and] at hneeds
    cases hneeds
  have hend_j : ended (p.take (j + 1)) = true := by
    have hjl : j + 1 = p.length := by omega
    rw [hjl, List.take_length]; exact hend
  by_cases hlt : e_last.time < r.t + ackDelayMs
  · exact Or.inr ⟨j, e_last, hij, hj, Or.inl hlt, hend_j⟩
  · rcases hdead i j r hij hi hneeds ⟨e_last, hj, by omega⟩ with
      ⟨k, tx, hik, _, hk, htk, hacks⟩ | hdef
    · exact Or.inl ⟨k, tx, hik, hk, Or.inl htk, hacks⟩
    · exact Or.inr ⟨j, e_last, hij, hj, Or.inr hdef, hend_j⟩

private theorem align_ended_incarnations {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {t : Nat} :
    ∀ (cs₁ cs₂ : List (Inc Message))
      (b₁ b₂ : Option (Inc Message))
      (extra : List Event),
      Linked (b₁.map Inc.toConn) (cs₁.map Inc.toConn) →
      Linked (b₂.map Inc.toConn) (cs₂.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm cs₁ →
      IncReopens cfgOf secret tolPpm cs₂ →
      (∀ c, cs₂.getLast? = some c → ended c.proto = true → nextStart c.toConn = .fresh) →
      (∀ c ∈ cs₁, c.Ok cfgOf secret tolPpm cfg) →
      (∀ c ∈ cs₂, c.Ok cfgOf secret tolPpm cfg) →
      (∀ c ∈ cs₁, ∀ y m, c.carried = [.entry (.received y m)] →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false) →
      (b₁.map (fun b => b.start.isReopened) = b₂.map (fun b => b.start.isReopened) ∧
       ∀ p₁ p₂, b₁ = some p₁ → b₂ = some p₂ →
        ProtoEquiv p₁.proto p₂.proto ∧
        ∀ a₁ r₁ a₂ r₂, cs₁ = a₁ :: r₁ → cs₂ = a₂ :: r₂ → a₁.start = .reopened →
          (∃ x₁ m₁, p₁.log.getLast? = some (.entry (.received x₁ m₁))) ∧
          (∃ x₂ m₂, p₂.log.getLast? = some (.entry (.received x₂ m₂)))) →
      cs₂ ≠ [] →
      (∀ a₁ r₁ a₂ r₂, cs₁ = a₁ :: r₁ → cs₂ = a₂ :: r₂ →
        a₁.start = a₂.start ∧ ProtoEquiv (proj (entries a₁.carried)) (proj (entries a₂.carried))) →
      (cs₂.map fun c => proj (entries c.own)).flatten =
        (cs₁.map fun c => proj (entries c.own)).flatten ++ extra →
      (∀ e ∈ extra, (∀ r, e ≠ .received r) ∧ t ≤ e.time) →
      ∀ c₁ ∈ cs₁, ended c₁.proto = true → ∃ c₂ ∈ cs₂, ProtoEquiv c₁.proto c₂.proto := by
  intro cs₁
  induction cs₁ with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc; cases hc
  | cons c₁ r₁ ih =>
    intro cs₂ b₁ b₂ extra hlink₁ hlink₂ hreop₁ hreop₂ hlast₂ hok₁ hok₂ hreop_clean hb hne₂ hhead hflat hextra targ htarg hend_t
    cases cs₂ with
    | nil => exact absurd rfl hne₂
    | cons c₂ r₂ =>
      obtain ⟨hstart, hcar⟩ := hhead c₁ r₁ c₂ r₂ rfl rfl
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hflat
      obtain ⟨net₁, hnet₁, -, htr₁⟩ := hok₁ c₁ List.mem_cons_self
      obtain ⟨net₂, hnet₂, -, htr₂⟩ := hok₂ c₂ List.mem_cons_self
      have hv₁ := htr₁.2.2.2.2.1
      have hv₂ := htr₂.2.2.2.2.1
      have hown_eq_of_ended : ended c₁.proto = true → proj (entries c₂.own) = proj (entries c₁.own) := by
        intro hend_c₁
        rcases flatten_prefix_split hflat with ⟨s, hown₂, _⟩ | ⟨s, hown₁, hrem⟩
        · by_cases hs : s = []
          · subst hs; simpa using hown₂
          · have hpeq_sub : ProtoEquiv c₁.proto (proj (entries c₂.carried) ++ proj (entries c₁.own)) := by
              rw [proto_eq_car_append_own c₁]
              exact hcar.append_right (proj (entries c₁.own))
            have hend₂_pre : ended (proj (entries c₂.carried) ++ proj (entries c₁.own)) = true := by
              rw [← hpeq_sub.ended_eq]; exact hend_c₁
            have hne_end : ended (proj (entries c₂.carried) ++ proj (entries c₁.own)) = false := by
              have hc₂_sp : c₂.proto = (proj (entries c₂.carried) ++ proj (entries c₁.own)) ++ s := by
                rw [proto_eq_car_append_own c₂, hown₂, List.append_assoc]
              have hv₂' : ValidTraceUntimed cfgOf secret net₂ tolPpm c₂.agreed c₂.proto := hv₂
              rw [hc₂_sp] at hv₂'
              exact not_ended_strict_prefix hv₂' hs
            rw [hend₂_pre] at hne_end; cases hne_end
        · by_cases hs : s = []
          · subst hs; simpa using hown₁.symm
          · cases r₂ with
            | nil =>
              simp only [List.map_nil, List.flatten_nil] at hrem
              have : s = [] := by
                have hlen := congrArg List.length hrem
                simp only [List.length_nil, List.length_append] at hlen
                exact List.eq_nil_of_length_eq_zero (by omega)
              exact absurd this hs
            | cons d₂ r₂' =>
              have hend₂ : ended c₂.proto = true := hlink₂.1.1
              have hpeq_sub : ProtoEquiv (proj (entries c₁.carried) ++ proj (entries c₂.own)) c₂.proto := by
                rw [proto_eq_car_append_own c₂]
                exact hcar.append_right (proj (entries c₂.own))
              have hend₁_pre : ended (proj (entries c₁.carried) ++ proj (entries c₂.own)) = true := by
                rw [hpeq_sub.ended_eq]; exact hend₂
              have hne_end : ended (proj (entries c₁.carried) ++ proj (entries c₂.own)) = false := by
                have hc₁_sp : c₁.proto = (proj (entries c₁.carried) ++ proj (entries c₂.own)) ++ s := by
                  rw [proto_eq_car_append_own c₁, hown₁, List.append_assoc]
                have hv₁' : ValidTraceUntimed cfgOf secret net₁ tolPpm c₁.agreed c₁.proto := hv₁
                rw [hc₁_sp] at hv₁'
                exact not_ended_strict_prefix hv₁' hs
              rw [hend₁_pre] at hne_end; cases hne_end
      rcases List.mem_cons.mp htarg with rfl | htarg_r
      · have hown_eq := hown_eq_of_ended hend_t
        have hpeq_c : ProtoEquiv targ.proto c₂.proto := by
          rw [proto_eq_car_append_own targ, proto_eq_car_append_own c₂, hown_eq]
          exact hcar.append_right (proj (entries targ.own))
        exact ⟨c₂, List.mem_cons_self, hpeq_c⟩
      · cases r₁ with
        | nil => cases htarg_r
        | cons d₁ r₁' =>
          have hend_c₁ : ended c₁.proto = true := hlink₁.1.1
          have hown_eq := hown_eq_of_ended hend_c₁
          have hpeq_c : ProtoEquiv c₁.proto c₂.proto := by
            rw [proto_eq_car_append_own c₁, proto_eq_car_append_own c₂, hown_eq]
            exact hcar.append_right (proj (entries c₁.own))
          have hend_c₂ : ended c₂.proto = true := by rw [← hpeq_c.ended_eq]; exact hend_c₁
          have hns_eq : nextStart c₁.toConn (b₁.map Inc.toConn) = nextStart c₂.toConn (b₂.map Inc.toConn) :=
            nextStart_eq_of_protoEquiv hstart hb.1 hpeq_c
          rw [hown_eq] at hflat
          have hflat' : (r₂.map fun c => proj (entries c.own)).flatten =
              ((d₁ :: r₁').map fun c => proj (entries c.own)).flatten ++ extra :=
            List.append_cancel_left hflat
          cases r₂ with
          | nil =>
            have hfresh₂ : nextStart c₂.toConn = .fresh := hlast₂ c₂ rfl hend_c₂
            have hd₁_start : d₁.start = .fresh := by
              rw [hlink₁.1.2.1, hns_eq, nextStart_fresh_iff]; exact hfresh₂
            have hd₁_car : d₁.carried = [] := by
              have hf := hlink₁.1.2.2; rw [hd₁_start] at hf; exact hf
            simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at hflat'
            have hd₁_own : proj (entries d₁.own) = [] := by
              have hlen := congrArg List.length hflat'
              simp only [List.length_nil, List.length_append] at hlen
              exact List.eq_nil_of_length_eq_zero (by omega)
            have hd₁_proto : d₁.proto = [] := by
              rw [proto_eq_car_append_own d₁, hd₁_car, hd₁_own]; rfl
            rcases List.mem_cons.mp htarg_r with rfl | htr'
            · rw [hd₁_proto] at hend_t; cases hend_t
            · cases r₁' with
              | nil => cases htr'
              | cons _ _ =>
                have hend_d₁ : ended d₁.proto = true := hlink₁.2.1.1
                rw [hd₁_proto] at hend_d₁; cases hend_d₁
          | cons d₂ r₂' =>
            have hd_start : d₁.start = d₂.start := by
              rw [hlink₁.1.2.1, hlink₂.1.2.1, hns_eq]
            have hd_car : ProtoEquiv (proj (entries d₁.carried)) (proj (entries d₂.carried)) := by
              have hf₁ := hlink₁.1.2.2
              have hf₂ := hlink₂.1.2.2
              cases hds : d₁.start with
              | fresh =>
                rw [hds] at hf₁ hd_start; rw [← hd_start] at hf₂
                rw [hf₁, hf₂]; exact ProtoEquiv.refl _
              | listen =>
                rw [hds] at hf₁ hd_start; rw [← hd_start] at hf₂
                rw [hf₁, hf₂]
                exact listenCarried_protoEquiv c₁.agreed c₂.agreed hpeq_c
              | resumed _ =>
                rw [hds] at hf₁ hd_start; rw [← hd_start] at hf₂
                obtain ⟨b1c, hb1c, hcar1, _, _⟩ := hf₁
                obtain ⟨b2c, hb2c, hcar2, _, _⟩ := hf₂
                cases b₁ with
                | none => simp at hb1c
                | some p₁ =>
                  cases b₂ with
                  | none => simp at hb2c
                  | some p₂ =>
                    simp only [Option.map_some, Option.some.injEq] at hb1c hb2c
                    subst hb1c; subst hb2c
                    obtain ⟨hp_eq, hreop_last⟩ := hb.2 p₁ p₂ rfl rfl
                    have hc₁_reop : c₁.start = .reopened := by
                      have hns₁ := hlink₁.1.2.1; rw [hds] at hns₁
                      unfold nextStart at hns₁
                      cases hgl : c₁.toConn.proto.getLast? with
                      | none => rw [hgl] at hns₁; cases hns₁
                      | some ev =>
                        rw [hgl] at hns₁
                        cases ev with
                        | received rx =>
                          by_cases htl : rx.d.action = .toListen
                          · simp only [htl, ↓reduceIte] at hns₁
                            by_cases hcr : c₁.toConn.start = .reopened
                            · exact hcr
                            · simp [hcr] at hns₁
                          · simp only [htl, ↓reduceIte] at hns₁
                            split at hns₁ <;> cases hns₁
                        | closed t cause =>
                          cases cause <;> (try cases hns₁)
                          by_cases hcr : c₁.toConn.start = .reopened
                          · exact hcr
                          · simp [hcr] at hns₁
                        | _ => cases hns₁
                    have hdrop_proj : ∀ (l : List (Ev Message)) (x : Rx) (m : RecvMore),
                        l.getLast? = some (.entry (.received x m)) →
                        proj (entries l.dropLast) = (proj (entries l)).dropLast := by
                      intro l x m hgl
                      have hne : l ≠ [] := fun h => by subst h; cases hgl
                      have hsp : l = l.dropLast ++ [.entry (.received x m)] := by
                        have h1 := List.dropLast_append_getLast hne
                        have h2 : l.getLast hne = .entry (.received x m) := by
                          rw [List.getLast?_eq_some_getLast hne] at hgl; exact Option.some.inj hgl
                        rw [h2] at h1; exact h1.symm
                      conv_rhs => rw [hsp, proj_entries_append]
                      simp [entries, proj, Entry.event?]
                    obtain ⟨⟨x₁, m₁, hgl₁⟩, ⟨x₂, m₂, hgl₂⟩⟩ :=
                      hreop_last c₁ (d₁ :: r₁') c₂ (d₂ :: r₂') rfl rfl hc₁_reop
                    rw [hcar1, hcar2, hdrop_proj _ x₁ m₁ hgl₁, hdrop_proj _ x₂ m₂ hgl₂]
                    exact hp_eq.dropLast
              | reopened =>
                rw [hds] at hf₁ hd_start; rw [← hd_start] at hf₂
                obtain ⟨x₁, y₁, m₁, hgl₁, hcar₁⟩ := hf₁
                obtain ⟨x₂, y₂, m₂, hgl₂, hcar₂⟩ := hf₂
                rw [hcar₁, hcar₂]
                simp only [entries, proj, Entry.event?]
                have hr₁_ok := hreop₁.1 hds net₁ hnet₁
                have hr₂_ok := hreop₂.1 hd_start.symm net₂ hnet₂
                obtain ⟨x₁', y₁', tail₁, hglp₁, hact₁, hop₁, ht₁, hby₁, har₁⟩ := hr₁_ok.2.2.1
                obtain ⟨x₂', y₂', tail₂, hglp₂, hact₂, hop₂, ht₂, hby₂, har₂⟩ := hr₂_ok.2.2.1
                have hy₁_eq : y₁ = y₁' := by
                  have hp₁ : d₁.proto = .received y₁ :: proj (entries d₁.own) := by
                    rw [proto_eq_car_append_own d₁, hcar₁]; rfl
                  rw [hp₁] at hop₁; cases hop₁; rfl
                have hy₂_eq : y₂ = y₂' := by
                  have hp₂ : d₂.proto = .received y₂ :: proj (entries d₂.own) := by
                    rw [proto_eq_car_append_own d₂, hcar₂]; rfl
                  rw [hp₂] at hop₂; cases hop₂; rfl
                subst hy₁_eq; subst hy₂_eq
                have hx_eq : x₁' = x₂' := by
                  rcases hpeq_c with heq | ⟨u₁, u₂, tl, h1, h2, _, _, _, hu1, hu2, _, _⟩
                  · rw [heq] at hglp₁; rw [hglp₁] at hglp₂; cases hglp₂; rfl
                  · rw [h1] at hglp₁; rw [h2] at hglp₂
                    cases tl with
                    | nil => simp at hglp₁; subst hglp₁; rw [hact₁] at hu1; cases hu1
                    | cons e rest => simp at hglp₁ hglp₂; rw [hglp₁] at hglp₂; cases hglp₂; rfl
                subst hx_eq
                have hrec_old₁ : RecvOk net₁ (cfgOf secret) c₁.agreed c₁.proto.dropLast x₁' := by
                  have hne : c₁.proto ≠ [] := fun h => by rw [h] at hglp₁; cases hglp₁
                  have hsp : c₁.proto = c₁.proto.dropLast ++ [.received x₁'] := by
                    have h1 := List.dropLast_append_getLast hne
                    have h2 : c₁.proto.getLast hne = .received x₁' := by
                      rw [List.getLast?_eq_some_getLast hne] at hglp₁; exact Option.some.inj hglp₁
                    rw [h2] at h1; exact h1.symm
                  have hmem : (c₁.proto.dropLast, Event.received x₁') ∈ withPrefix c₁.proto := by
                    have h0 : (c₁.proto.dropLast, Event.received x₁') ∈
                        withPrefix (c₁.proto.dropLast ++ [.received x₁']) := by
                      rw [withPrefix_append]; exact List.mem_append_right _ (by simp [withPrefixAux])
                    rwa [← hsp] at h0
                  exact (hv₁.2.2.2.2.2.2.2.2.2.2 _ hmem).2.2.2.2.2.2
                have hrec_old₂ : RecvOk net₂ (cfgOf secret) c₂.agreed c₂.proto.dropLast x₁' := by
                  have hne : c₂.proto ≠ [] := fun h => by rw [h] at hglp₂; cases hglp₂
                  have hsp : c₂.proto = c₂.proto.dropLast ++ [.received x₁'] := by
                    have h1 := List.dropLast_append_getLast hne
                    have h2 : c₂.proto.getLast hne = .received x₁' := by
                      rw [List.getLast?_eq_some_getLast hne] at hglp₂; exact Option.some.inj hglp₂
                    rw [h2] at h1; exact h1.symm
                  have hmem : (c₂.proto.dropLast, Event.received x₁') ∈ withPrefix c₂.proto := by
                    have h0 : (c₂.proto.dropLast, Event.received x₁') ∈
                        withPrefix (c₂.proto.dropLast ++ [.received x₁']) := by
                      rw [withPrefix_append]; exact List.mem_append_right _ (by simp [withPrefixAux])
                    rwa [← hsp] at h0
                  exact (hv₂.2.2.2.2.2.2.2.2.2.2 _ hmem).2.2.2.2.2.2
                have hrec_new₁ : RecvOk net₁ (cfgOf secret) d₁.agreed [] y₁ := by
                  have hmem : ([], Event.received y₁) ∈ withPrefix d₁.proto := by
                    rw [hop₁]; simp [withPrefix, withPrefixAux]
                  exact (hr₁_ok.2.1.2.2.2.2.2.2.2.2.2.2 _ hmem).2.2.2.2.2.2
                have hrec_new₂ : RecvOk net₂ (cfgOf secret) d₂.agreed [] y₂ := by
                  have hmem : ([], Event.received y₂) ∈ withPrefix d₂.proto := by
                    rw [hop₂]; simp [withPrefix, withPrefixAux]
                  exact (hr₂_ok.2.1.2.2.2.2.2.2.2.2.2.2 _ hmem).2.2.2.2.2.2
                have hd1p : y₁.d.action = .process := reopen_action_process hrec_old₁ hact₁ har₁ hrec_new₁
                have hd2p : y₂.d.action = .process := reopen_action_process hrec_old₂ hact₂ har₂ hrec_new₂
                have ⟨hy1q, hy1f⟩ := hreop_clean d₁ (List.mem_cons_of_mem _ List.mem_cons_self) y₁ m₁ hcar₁
                exact Or.inr ⟨y₁, y₂, [], rfl, rfl, ht₁.trans ht₂.symm, hby₁.trans hby₂.symm,
                  har₁.trans har₂.symm, hd1p, hd2p, hy1q, hy1f⟩
            obtain ⟨c_fin, hc_fin, hpeq_fin⟩ := ih (d₂ :: r₂') (some c₁) (some c₂) extra
              hlink₁.2 hlink₂.2 hreop₁.2 hreop₂.2
              (fun c hc => hlast₂ c (by simpa using hc))
              (fun c hc => hok₁ c (List.mem_cons_of_mem _ hc))
              (fun c hc => hok₂ c (List.mem_cons_of_mem _ hc))
              (fun c hc => hreop_clean c (List.mem_cons_of_mem _ hc))
              ⟨by simp [hstart], fun p₁ p₂ h1 h2 => by
                cases h1; cases h2
                refine ⟨hpeq_c, fun a₁ b₁' a₂ b₂' ha₁ ha₂ hreop => ?_⟩
                cases ha₁; cases ha₂
                have hf₁ := hlink₁.1.2.2; rw [hreop] at hf₁
                have hf₂ := hlink₂.1.2.2; rw [← hd_start, hreop] at hf₂
                obtain ⟨x₁, _, m₁, hgl₁, _⟩ := hf₁
                obtain ⟨x₂, _, m₂, hgl₂, _⟩ := hf₂
                exact ⟨⟨x₁, m₁, hgl₁⟩, ⟨x₂, m₂, hgl₂⟩⟩⟩
              (List.cons_ne_nil _ _)
              (fun a₁ b₁' a₂ b₂' h1 h2 => by cases h1; cases h2; exact ⟨hd_start, hd_car⟩)
              hflat' hextra targ htarg_r hend_t
            exact ⟨c_fin, List.mem_cons_of_mem _ hc_fin, hpeq_fin⟩

/-- Master closed-incarnation timed extractor from `(HostCalls.form ...).Recoverable l t`:
for ANY ended incarnation `inc ∈ cs_l nm` (superseded or not!) whose protocol events all
have time `≤ t`, extracts BOTH `AckDeadlinesOkCalls l nm inc.agreed inc.proto` AND
`FinishedAckOkCalls l nm inc.agreed inc.proto`! -/
theorem closed_inc_ackDeadlines_and_finished_of_recoverable {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {cs_l : Nat → List (Inc Message)}
    {nm : Nat} {inc : Inc Message} {t : Nat}
    (hrec : (HostCalls.form Message cfgOf secret tolPpm cfg).Recoverable l t)
    (hreads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs_l)
    (hnm : nm ∈ names (toHostLog l))
    (hinc : inc ∈ cs_l nm)
    (hend : ended inc.proto = true)
    (hreop_clean : ∀ c ∈ cs_l nm, ∀ y m, c.carried = [.entry (.received y m)] →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false)
    (hproto_le : ∀ e ∈ inc.proto, e.time ≤ t) :
    AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧
    FinishedAckOkCalls l nm inc.agreed inc.proto := by
  obtain ⟨ext, hown, hfrom, ⟨⟨cs_fin, hreads_fin, hack_fin, -⟩, -, -, -⟩⟩ := hrec
  have hnm_fin : nm ∈ names (toHostLog (l ++ ext)) := by
    rw [toHostLog_append, names_append]; exact List.mem_append_left _ hnm
  have hrec_l := hreads.1 nm hnm
  have hrec_fin := hreads_fin.1 nm hnm_fin
  rw [toHostLog_append, subLog_append] at hrec_fin
  have htag_ext : ∀ x ∈ subLog nm (toHostLog ext), x.ev.below = [] ∧ ∀ te, x.ev.time = some te → t ≤ te := by
    have htags : ∀ x ∈ subLog nm (toHostLog ext), ∃ p, TagOk p x := by
      intro x hx
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      have hk := hrec_fin.2.2.2.2.2.2.2.1 ((subLog nm (toHostLog l)).length + j) x (by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hj)
      obtain ⟨c, _, htag⟩ := hk
      exact ⟨c.pair, htag⟩
    intro x hx
    obtain ⟨p, htag⟩ := htags x hx
    have hmem_ext : ∀ xs : List (CallsEv Message), x ∈ subLog nm (toHostLog xs) →
        (∀ e ∈ xs, (HostCalls.form Message cfgOf secret tolPpm cfg).Own e) →
        (∀ e ∈ xs, ∀ te, e.time = some te → t ≤ te) →
        x.ev.below = [] ∧ ∀ te, x.ev.time = some te → t ≤ te := by
      intro xs
      induction xs with
      | nil => intro h _ _; cases h
      | cons e rest ih =>
        intro h hown_s hfrom_s
        have hown_r := fun a ha => hown_s a (List.mem_cons_of_mem _ ha)
        have hfrom_r := fun a ha => hfrom_s a (List.mem_cons_of_mem _ ha)
        have he_own := hown_s e List.mem_cons_self
        have he_from := hfrom_s e List.mem_cons_self
        cases e with
        | host hev =>
          cases hev with
          | conn n y =>
            simp only [toHostLog, subLog] at h
            by_cases hn : n = nm
            · subst hn; simp only [↓reduceIte, List.mem_cons] at h
              rcases h with rfl | hr
              · refine ⟨?_, fun te hte => he_from te hte⟩
                have h1 : CallsEv.below (CallsEv.host (HostEv.conn n x)) = [] := he_own.1
                simp only [CallsEv.below, HostEv.below, Tagged.below, List.map_eq_nil_iff] at h1
                cases hbl : x.ev.below with
                | nil => rfl
                | cons b bs =>
                  rw [hbl] at h1; simp only [List.flatMap_cons, List.append_eq_nil_iff] at h1
                  cases b with
                  | segment s =>
                    have haddr : x.ev.addressed = true := by
                      cases hxe : x.ev with
                      | entry en =>
                        cases en with
                        | received _ _ => rfl
                        | wire w => cases w <;> simp [hxe, Ev.below] at hbl
                        | _ => simp [hxe, Ev.below] at hbl
                      | dropped _ _ _ => rfl
                      | reset _ _ _ => rfl
                    have hp_some : x.pair = some p := htag.2.1 haddr
                    rw [hp_some] at h1; simp at h1
                  | _ => simp at h1
              · exact ih hr hown_r hfrom_r
            · simp only [hn, ↓reduceIte] at h; exact ih h hown_r hfrom_r
          | closed _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | listen _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | ignored _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | discarded _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below, HostEv.below] at h1
          | refused _ _ _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above, HostEv.above] at h1
        | queueReport n t0 rep =>
          simp only [toHostLog, subLog] at h
          by_cases hn : n = nm
          · subst hn; simp only [↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · refine ⟨rfl, fun te hte => ?_⟩
              simp only [Ev.time, Entry.time, Option.some.injEq] at hte; subst hte
              exact he_from t0 rfl
            · exact ih hr hown_r hfrom_r
          · simp only [hn, ↓reduceIte] at h; exact ih h hown_r hfrom_r
        | negativeAdvice n _ t0 =>
          simp only [toHostLog, subLog] at h
          by_cases hn : n = nm
          · subst hn; simp only [↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · refine ⟨rfl, fun te hte => ?_⟩
              simp only [Ev.time, Entry.time, Option.some.injEq] at hte; subst hte
              exact he_from t0 rfl
            · exact ih hr hown_r hfrom_r
          · simp only [hn, ↓reduceIte] at h; exact ih h hown_r hfrom_r
        | closedOwe _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | listenOwe _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | connRstOwe _ _ _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | abortOwe _ _ _ _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | unsentReply _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unsentConnReply _ _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unsentSeg _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unmatchedIcmp _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | unmatchedPath _ _ _ _ _ => have h1 := he_own.1; simp [HostCalls.form, CallsEv.below] at h1
        | hostRefused _ _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | localSetting _ _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | upperRefusal _ => have h1 := he_own.2; simp [HostCalls.form, CallsEv.above] at h1
        | flushAbort _ _ | sendReply _ _ _ _ | sendConnReply _ _ _ _ _
        | deferred _ _ | pullReport _ _ _ | clockTick _ =>
          simp only [toHostLog] at h; exact ih h hown_r hfrom_r
    exact hmem_ext ext hx hown hfrom
  obtain ⟨⟨c₁₀, r₁₀, hne₁, hst₁, hcar₁⟩, hlink₁, _, hreop₁, _, hmap₁, _, _, hok₁⟩ := hrec_l
  obtain ⟨⟨c₂₀, r₂₀, hne₂, hst₂, hcar₂⟩, hlink₂, _, hreop₂, hlast₂, hmap₂, _, _, hok₂⟩ := hrec_fin
  have hflat : ((cs_fin nm).map fun c => proj (entries c.own)).flatten =
      ((cs_l nm).map fun c => proj (entries c.own)).flatten ++
        proj (entries ((subLog nm (toHostLog ext)).map Tagged.ev)) := by
    rw [flatten_proj_entries, flatten_proj_entries, ← hmap₁, ← hmap₂,
      List.map_append, proj_entries_append]
  have hextra : ∀ e ∈ proj (entries ((subLog nm (toHostLog ext)).map Tagged.ev)),
      (∀ r, e ≠ .received r) ∧ t ≤ e.time := by
    intro e he
    obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp he
    have hmem_ev : ∀ xs : List (Tagged Message), ent ∈ entries (xs.map Tagged.ev) →
        ∃ x ∈ xs, (x.ev = .entry ent ∨ ∃ t0 s err, x.ev = .reset t0 s err ∧ ent = .optionReset t0 s.bytes err) := by
      intro xs
      induction xs with
      | nil => intro h; cases h
      | cons x rest ih =>
        intro h
        cases hx : x.ev with
        | entry en =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inl hx⟩
          · obtain ⟨y, hy, hyev⟩ := ih hr; exact ⟨y, List.mem_cons_of_mem _ hy, hyev⟩
        | dropped _ _ _ =>
          simp only [List.map_cons, hx, entries] at h
          obtain ⟨y, hy, hyev⟩ := ih h; exact ⟨y, List.mem_cons_of_mem _ hy, hyev⟩
        | reset t0 s err =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inr ⟨t0, s, err, hx, rfl⟩⟩
          · obtain ⟨y, hy, hyev⟩ := ih hr; exact ⟨y, List.mem_cons_of_mem _ hy, hyev⟩
    obtain ⟨x, hx, hxe⟩ := hmem_ev _ hent
    rcases hxe with hxe | ⟨t0, s, err, hxe, rfl⟩
    · have hbl := (htag_ext x hx).1; rw [hxe] at hbl
      have htle : t ≤ ent.time := (htag_ext x hx).2 ent.time (by rw [hxe]; rfl)
      cases ent with
      | received r m => simp [Ev.below] at hbl
      | sent tx m => simp [Entry.event?] at hev; subst hev; exact ⟨(fun _ h => by cases h), htle⟩
      | wire w =>
        simp [Entry.event?] at hev; subst hev
        refine ⟨fun r hw => ?_, htle⟩
        subst hw
        have hx_in : x.ev ∈ ((cs_fin nm).map (·.own)).flatten := by
          rw [← hmap₂]; exact List.mem_map.mpr ⟨x, List.mem_append_right _ hx, rfl⟩
        obtain ⟨ow, how_m, hx_ow⟩ := List.mem_flatten.mp hx_in
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp how_m
        have hent_in : Entry.wire (.received r) ∈ entries c.log := by
          unfold Conn.log; rw [entries_append]; apply List.mem_append_right
          have hmem_e : ∀ ys : List (Ev Message), Ev.entry (Entry.wire (.received r)) ∈ ys →
              Entry.wire (.received r) ∈ entries ys := by
            intro ys
            induction ys with
            | nil => intro h; cases h
            | cons a tl ihy =>
              intro h
              rcases List.mem_cons.mp h with rfl | htl
              · exact List.mem_cons_self
              · cases a <;> simp only [entries]
                · exact List.mem_cons_of_mem _ (ihy htl)
                · exact ihy htl
                · exact List.mem_cons_of_mem _ (ihy htl)
          exact hmem_e c.own (hxe ▸ hx_ow)
        obtain ⟨_, _, _, htr_c⟩ := hok₂ c hc
        exact htr_c.1 _ hent_in
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact ⟨(fun _ h => by cases h), htle⟩
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
    · simp [Entry.event?] at hev
  obtain ⟨c₂, hc₂_mem, hpeq⟩ := align_ended_incarnations (cs_l nm) (cs_fin nm) none none
    (proj (entries ((subLog nm (toHostLog ext)).map Tagged.ev)))
    hlink₁ hlink₂ hreop₁ hreop₂ hlast₂ hok₁ hok₂ hreop_clean
    ⟨rfl, fun _ _ h => by cases h⟩
    (by rw [hne₂]; exact List.cons_ne_nil _ _)
    (fun a₁ b₁' a₂ b₂' ha₁ ha₂ => by
      rw [hne₁] at ha₁; rw [hne₂] at ha₂; cases ha₁; cases ha₂
      rw [hst₁, hst₂, hcar₁, hcar₂]; exact ⟨rfl, ProtoEquiv.refl _⟩)
    hflat hextra inc hinc hend
  have hdead₂ : AckDeadlinesOkCalls (l ++ ext) nm c₂.agreed c₂.proto := hack_fin nm hnm_fin c₂ hc₂_mem
  obtain ⟨net₁, _, _, htr₁⟩ := hok₁ inc hinc
  obtain ⟨net₂, _, _, htr₂⟩ := hok₂ c₂ hc₂_mem
  have he₁ : ∀ pe ∈ withPrefix inc.proto, EventOk net₁ (cfgOf secret) inc.agreed pe :=
    htr₁.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have he₂ : ∀ pe ∈ withPrefix c₂.proto, EventOk net₂ (cfgOf secret) c₂.agreed pe :=
    htr₂.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have hdead₁ : AckDeadlinesOkCalls l nm inc.agreed inc.proto := by
    intro i j r₁ hij hi₁ hneeds₁ ⟨e₁, hj₁, hge₁⟩
    obtain ⟨r₂, hi₂, hrt, _, _⟩ := hpeq.rx_fields_at hi₁
    have hneeds₂ : needsAck c₂.agreed (c₂.proto.take i) r₂ = true :=
      hpeq.needsAck_imp i r₁ r₂ hi₁ hi₂ he₁ he₂ hneeds₁
    have hj₂ : c₂.proto[j]? = some e₁ := by
      rcases hpeq with h | ⟨y₁, y₂, tail, h1, h2, -⟩
      · rw [← h]; exact hj₁
      · rw [h1] at hj₁; rw [h2]
        cases j with
        | zero => omega
        | succ j' => simpa using hj₁
    have he₁_le_t : e₁.time ≤ t := hproto_le e₁ (List.mem_of_getElem? hj₁)
    rcases hdead₂ i j r₂ hij hi₂ hneeds₂ ⟨e₁, hj₂, by omega⟩ with ⟨k, tx, hik, hkj, hk₂, htk, hacks₂⟩ | hdef₂
    · have hk₁ : inc.proto[k]? = some (.sent tx) := hpeq.tx_at hk₂
      have hacks₁ : acksRx inc.agreed (inc.proto.take i) r₁ tx = true :=
        hpeq.acksRx_of_tx hik hi₁ hi₂ hk₁ hk₂ he₁ he₂ hneeds₁ hacks₂
      exact Or.inl ⟨k, tx, hik, hkj, hk₁, by omega, hacks₁⟩
    · obtain ⟨t_def, hmem, hrle, hlt⟩ := hdef₂
      rw [← hrt] at hrle hlt
      rcases List.mem_append.mp hmem with hl | hext
      · exact Or.inr ⟨t_def, hl, hrle, hlt⟩
      · have hge := hfrom (.deferred t_def nm) hext t_def rfl
        omega
  exact ⟨hdead₁, finishedAckOkCalls_of_ended_ackDeadlines htr₁.2.2.2.2.1 hend hdead₁⟩

#print axioms finishedAckOkCalls_of_ended_ackDeadlines
#print axioms closed_inc_ackDeadlines_and_finished_of_recoverable

end TcpLayerTopDataAlign

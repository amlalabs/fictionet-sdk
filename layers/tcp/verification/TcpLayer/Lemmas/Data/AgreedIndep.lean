import RfcFormTcpCalls

import RfcFormTcpCalls.Bridge
/-! # `Agreed`-independence of `sndState` core, `sentAcks`, `receiveState`, and `AckDeadlinesOkCalls`

Proves via a 10-line `Nat` division lemma on `SendRules` (`W / 2^k₁ = W / 2^k₂ = v → v * 2^k₁ = v * 2^k₂`)
that for ANY two `a₁, a₂ : Agreed` witnessing `EventOk` on the same protocol trace `p`:
* `(sndState a₁ p).{iss, nxt, una, synAcked} = (sndState a₂ p).{iss, nxt, una, synAcked}`
* `established a₁ p = established a₂ p`, `phase a₁ p = phase a₂ p`, `synced a₁ p = synced a₂ p`
* `sentAcks a₁ p = sentAcks a₂ p`
* `receiveState a₁ p = receiveState a₂ p` and `receiveArrival a₁ p st rx = receiveArrival a₂ p st rx`
* `needsAck a₁ p rx = needsAck a₂ p rx` and `acksRx a₁ p rx tx = acksRx a₂ p rx tx`
* `AckDeadlinesOk a₁ p ↔ AckDeadlinesOk a₂ p`
* `AckDeadlinesOkCalls log nm a₁ p ↔ AckDeadlinesOkCalls log nm a₂ p`
* `FinishedAckOkCalls log nm a₁ p ↔ FinishedAckOkCalls log nm a₂ p`
-/

open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataAgreedIndep

variable {Message : Type}

/-! ## Elementary division lemma for window scale uniqueness -/

theorem div_pow2_eq_imp_mul_eq (W k1 k2 v : Nat)
    (h1 : W / 2 ^ k1 = v) (h2 : W / 2 ^ k2 = v) :
    v * 2 ^ k1 = v * 2 ^ k2 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hlt_contra : ∀ a b, W / 2 ^ a = v → W / 2 ^ b = v → a < b → False := by
      intro a b ha hb hlt
      have hd : b = a + (b - a) := by omega
      have hge1 : 1 ≤ b - a := by omega
      have h2ge : 2 ≤ 2 ^ (b - a) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (b - a) := Nat.pow_le_pow_right (by decide) hge1
      have hpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by
        rw [← Nat.pow_add, ← hd]
      have hdiv : W / 2 ^ b = (W / 2 ^ a) / 2 ^ (b - a) := by
        rw [hpow, Nat.div_div_eq_div_mul]
      rw [ha, hb] at hdiv
      have hltv : v / 2 ^ (b - a) < v := Nat.div_lt_self (by omega) (by omega)
      omega
    have heq : k1 = k2 := by
      by_cases h12 : k1 < k2
      · exact False.elim (hlt_contra k1 k2 h1 h2 h12)
      · by_cases h21 : k2 < k1
        · exact False.elim (hlt_contra k2 k1 h2 h1 h21)
        · omega
    rw [heq]

/-! ## `sndState` core fields are completely independent of `Agreed` -/

private theorem withPrefixAux_append (acc xs ys : List Event) :
    withPrefixAux acc (xs ++ ys) = withPrefixAux acc xs ++ withPrefixAux (acc ++ xs) ys := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons a t ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

private theorem withPrefix_append (xs ys : List Event) :
    withPrefix (xs ++ ys) = withPrefix xs ++ withPrefixAux xs ys := by
  simpa [withPrefix] using withPrefixAux_append [] xs ys

theorem sndState_core_agreed_indep (a₁ a₂ : Agreed) (p : List Event) :
    (sndState a₁ p).iss = (sndState a₂ p).iss ∧
    (sndState a₁ p).nxt = (sndState a₂ p).nxt ∧
    (sndState a₁ p).una = (sndState a₂ p).una ∧
    (sndState a₁ p).synAcked = (sndState a₂ p).synAcked := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | append_singleton pre e ih =>
    obtain ⟨hiss, hnxt, huna, hsyn⟩ := ih
    unfold sndState at hiss hnxt huna hsyn ⊢
    rw [withPrefix_append, List.foldl_append, List.foldl_append]
    simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, sndStep]
    cases e with
    | sent t =>
      have hka : keepAliveForm ((withPrefix pre).foldl (sndStep a₁) SndState.init) t.seg =
          keepAliveForm ((withPrefix pre).foldl (sndStep a₂) SndState.init) t.seg := by
        unfold keepAliveForm; rw [hsyn, huna, hnxt]
      dsimp only
      rw [hka]
      by_cases hkr : (t.seg.header.flags.rst || keepAliveForm ((withPrefix pre).foldl (sndStep a₂) SndState.init) t.seg) = true
      · simp only [hkr, ↓reduceIte]
        exact ⟨hiss, hnxt, huna, hsyn⟩
      · simp only [hkr, Bool.false_eq_true, ↓reduceIte]
        cases h2 : (List.foldl (sndStep a₂) SndState.init (withPrefix pre)).iss with
        | none =>
          rw [h2] at hiss
          simp only [hiss, h2]
          by_cases hsyn_seg : t.seg.isSyn = true
          · simp only [hsyn_seg, ↓reduceIte]
            exact ⟨trivial, trivial, trivial, hsyn⟩
          · simp only [hsyn_seg, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by rw [hiss, h2], hnxt, huna, hsyn⟩
        | some i =>
          rw [h2] at hiss
          simp only [hiss, h2]
          exact ⟨trivial, by rw [hnxt], huna, hsyn⟩
    | received r =>
      dsimp only
      rw [hiss]
      by_cases hproc : (r.d.action == .process && r.seg.header.flags.ack &&
          (List.foldl (sndStep a₂) SndState.init (withPrefix pre)).iss.isSome) = true
      · simp only [hproc, ↓reduceIte]
        exact ⟨trivial, hnxt, by rw [huna, hnxt], by rw [hsyn, huna, hnxt]⟩
      · simp only [hproc, Bool.false_eq_true, ↓reduceIte]
        by_cases hinit1 : (r.d.action == .process && r.seg.isInitialSyn &&
            (List.foldl (sndStep a₂) SndState.init (withPrefix pre)).iss.isSome &&
            (List.foldl (sndStep a₁) SndState.init (withPrefix pre)).wnd.isNone) = true <;>
        by_cases hinit2 : (r.d.action == .process && r.seg.isInitialSyn &&
            (List.foldl (sndStep a₂) SndState.init (withPrefix pre)).iss.isSome &&
            (List.foldl (sndStep a₂) SndState.init (withPrefix pre)).wnd.isNone) = true <;>
        simp only [hinit1, hinit2, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨by first | exact trivial | exact hiss, hnxt, huna, hsyn⟩
    | _ => exact ⟨hiss, hnxt, huna, hsyn⟩

/-- Whether a position is outstanding does not read the agreed parameters. -/
theorem outstanding_agreed (a b : Agreed) (p : List Event) (y : UInt32) :
    outstanding (sndState a p) y = outstanding (sndState b p) y := by
  obtain ⟨iss, nxt, una, -⟩ := sndState_core_agreed_indep a b p
  unfold outstanding
  rw [iss, nxt, una]

theorem established_agreed_indep (a₁ a₂ : Agreed) (p : List Event) :
    established a₁ p = established a₂ p := by
  unfold established
  rw [(sndState_core_agreed_indep a₁ a₂ p).2.2.2]

theorem phase_agreed_indep (a₁ a₂ : Agreed) (p : List Event) :
    phase a₁ p = phase a₂ p := by
  unfold phase
  rw [established_agreed_indep a₁ a₂ p]

/-- Whether a SYN-RECEIVED connection goes back reads `Agreed` only through
`phase`. -/
theorem relistens_agreed_indep (a₁ a₂ : Agreed) (p : List Event) :
    relistens a₁ p = relistens a₂ p := by
  unfold relistens
  rw [phase_agreed_indep a₁ a₂ p]

theorem passiveSynRetry_agreed_indep (a₁ a₂ : Agreed) (p : List Event) (x : Rx) :
    passiveSynRetry a₁ p x = passiveSynRetry a₂ p x := by
  simp only [passiveSynRetry, relistens_agreed_indep a₁ a₂ p]

theorem demandedReply_agreed_indep (a a' : Agreed) (p : List Event) (x : Rx) :
    demandedReply a p x = demandedReply a' p x := by
  cases action : x.d.action with
  | replyAck =>
    have same := passiveSynRetry_agreed_indep a a' p x
    cases retry : passiveSynRetry a p x with
    | false => rw [demandedReply_ordinary action retry, demandedReply_ordinary action (same.symm.trans retry)]
    | true => rw [demandedReply_retry action retry, demandedReply_retry action (same.symm.trans retry)]
  | _ => simp only [demandedReply, action, phase_agreed_indep a a' p]

theorem repeatsOutstandingSynAck_agreed_indep (a₁ a₂ : Agreed) (p : List Event) (s : Segment) :
    repeatsOutstandingSynAck a₁ p s = repeatsOutstandingSynAck a₂ p s := by
  obtain ⟨_, _, _, synAcked⟩ := sndState_core_agreed_indep a₁ a₂ p
  simp only [repeatsOutstandingSynAck, synAcked]

theorem synced_agreed_indep (a₁ a₂ : Agreed) (p : List Event) :
    synced a₁ p = synced a₂ p := by
  unfold synced
  rw [phase_agreed_indep a₁ a₂ p]

theorem ourFinAcked_agreed_indep (a₁ a₂ : Agreed) (p : List Event) :
    ourFinAcked a₁ p = ourFinAcked a₂ p := by
  unfold ourFinAcked
  rw [(sndState_core_agreed_indep a₁ a₂ p).2.2.1]

/-! ## `sentAcks`, `receiveState`, `needsAck`, `acksRx`, and `AckDeadlinesOkCalls` independence -/

private theorem sendWindow_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {pre : List Event} {t : Tx}
    (hev : EventOk net cfg a (pre, .sent t))
    (hnsyn : t.seg.header.flags.syn = false) :
    t.seg.header.window.toNat = t.loc.rcvWnd / 2 ^ rcvShiftNow a pre := by
  have hsr : SendRules net cfg a pre t := hev.2.2.2.2.2.2.2.1
  have hw := hsr.2.2.2.2.2.2.2.2.2.1
  simp only [hnsyn, Bool.false_eq_true, ↓reduceIte] at hw
  exact hw.1

theorem sentAcks_agreed_indep {net : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {p : List Event}
    (he₁ : ∀ pe ∈ withPrefix p, EventOk net cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p, EventOk net cfg a₂ pe) :
    sentAcks a₁ p = sentAcks a₂ p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre e ih =>
    have he₁_pre : ∀ pe ∈ withPrefix pre, EventOk net cfg a₁ pe :=
      fun pe hpe => he₁ pe (by rw [withPrefix_append]; exact List.mem_append_left _ hpe)
    have he₂_pre : ∀ pe ∈ withPrefix pre, EventOk net cfg a₂ pe :=
      fun pe hpe => he₂ pe (by rw [withPrefix_append]; exact List.mem_append_left _ hpe)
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
          have h1 := sendWindow_of_eventOk
            (he₁ (pre, .sent t) (by rw [withPrefix_append]; simp [withPrefixAux])) hf_syn
          have h2 := sendWindow_of_eventOk
            (he₂ (pre, .sent t) (by rw [withPrefix_append]; simp [withPrefixAux])) hf_syn
          have hmul := div_pow2_eq_imp_mul_eq t.loc.rcvWnd
            (rcvShiftNow a₁ pre) (rcvShiftNow a₂ pre) t.seg.header.window.toNat h1.symm h2.symm
          simp [hsyn_f, hmul]
      · rfl
    | _ => rfl

theorem receivePositions_agreed_indep {net : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {p : List Event} (r : Rx)
    (he₁ : ∀ pe ∈ withPrefix p, EventOk net cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p, EventOk net cfg a₂ pe) :
    receivePositions a₁ p r = receivePositions a₂ p r := by
  unfold receivePositions
  rw [sentAcks_agreed_indep he₁ he₂]

theorem receiveArrival_agreed_indep {net : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {p : List Event} (st : Option ReceiveState) (r : Rx)
    (he₁ : ∀ pe ∈ withPrefix p, EventOk net cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p, EventOk net cfg a₂ pe) :
    receiveArrival a₁ p st r = receiveArrival a₂ p st r := by
  unfold receiveArrival
  rw [receivePositions_agreed_indep r he₁ he₂, established_agreed_indep a₁ a₂]

theorem receiveState_agreed_indep {net : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {p : List Event}
    (he₁ : ∀ pe ∈ withPrefix p, EventOk net cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p, EventOk net cfg a₂ pe) :
    receiveState a₁ p = receiveState a₂ p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre e ih =>
    have he₁_pre : ∀ pe ∈ withPrefix pre, EventOk net cfg a₁ pe :=
      fun pe hpe => he₁ pe (by rw [withPrefix_append]; exact List.mem_append_left _ hpe)
    have he₂_pre : ∀ pe ∈ withPrefix pre, EventOk net cfg a₂ pe :=
      fun pe hpe => he₂ pe (by rw [withPrefix_append]; exact List.mem_append_left _ hpe)
    have hpre := ih he₁_pre he₂_pre
    unfold receiveState at hpre ⊢
    rw [withPrefix_append, List.foldl_append, List.foldl_append]
    simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, receiveStep]
    rw [hpre]
    cases e with
    | received r =>
      dsimp only
      rw [receiveArrival_agreed_indep _ r he₁_pre he₂_pre]
    | _ => rfl

private theorem withPrefix_take_subset (p : List Event) (i : Nat) :
    ∀ pe ∈ withPrefix (p.take i), pe ∈ withPrefix p := by
  intro pe hpe
  have hsplit : p = p.take i ++ p.drop i := (List.take_append_drop i p).symm
  rw [hsplit, withPrefix_append]
  exact List.mem_append_left _ hpe

theorem needsAck_agreed_indep {net : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {p : List Event} (i : Nat) (r : Rx)
    (he₁ : ∀ pe ∈ withPrefix p, EventOk net cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p, EventOk net cfg a₂ pe) :
    needsAck a₁ (p.take i) r = needsAck a₂ (p.take i) r := by
  have h1 : ∀ pe ∈ withPrefix (p.take i), EventOk net cfg a₁ pe :=
    fun pe hpe => he₁ pe (withPrefix_take_subset p i pe hpe)
  have h2 : ∀ pe ∈ withPrefix (p.take i), EventOk net cfg a₂ pe :=
    fun pe hpe => he₂ pe (withPrefix_take_subset p i pe hpe)
  unfold needsAck
  rw [receiveState_agreed_indep h1 h2, receiveArrival_agreed_indep _ r h1 h2]

theorem acksRx_agreed_indep {net : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {p : List Event} (i : Nat) (r : Rx) (tx : Tx)
    (he₁ : ∀ pe ∈ withPrefix p, EventOk net cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p, EventOk net cfg a₂ pe) :
    acksRx a₁ (p.take i) r tx = acksRx a₂ (p.take i) r tx := by
  have h1 : ∀ pe ∈ withPrefix (p.take i), EventOk net cfg a₁ pe :=
    fun pe hpe => he₁ pe (withPrefix_take_subset p i pe hpe)
  have h2 : ∀ pe ∈ withPrefix (p.take i), EventOk net cfg a₂ pe :=
    fun pe hpe => he₂ pe (withPrefix_take_subset p i pe hpe)
  unfold acksRx
  rw [receiveState_agreed_indep h1 h2, receiveArrival_agreed_indep _ r h1 h2]

theorem ackDeadlinesOkCalls_agreed_indep {net : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {log : List (CallsEv Message)} {nm : Nat} {p : List Event}
    (he₁ : ∀ pe ∈ withPrefix p, EventOk net cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p, EventOk net cfg a₂ pe)
    (h : AckDeadlinesOkCalls log nm a₁ p) :
    AckDeadlinesOkCalls log nm a₂ p := by
  intro i j r hij hri hneeds hge
  rw [← needsAck_agreed_indep i r he₁ he₂] at hneeds
  rcases h i j r hij hri hneeds hge with ⟨k, tx, hik, hkj, hk, htk, hacks⟩ | hdef
  · rw [acksRx_agreed_indep i r tx he₁ he₂] at hacks
    exact Or.inl ⟨k, tx, hik, hkj, hk, htk, hacks⟩
  · exact Or.inr hdef

theorem finishedAckOkCalls_agreed_indep {net : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    {log : List (CallsEv Message)} {nm : Nat} {p : List Event}
    (he₁ : ∀ pe ∈ withPrefix p, EventOk net cfg a₁ pe)
    (he₂ : ∀ pe ∈ withPrefix p, EventOk net cfg a₂ pe)
    (h : FinishedAckOkCalls log nm a₁ p) :
    FinishedAckOkCalls log nm a₂ p := by
  intro i r hri hneeds
  rw [← needsAck_agreed_indep i r he₁ he₂] at hneeds
  rcases h i r hri hneeds with ⟨k, tx, hik, hk, htk, hacks⟩ | hcl
  · rw [acksRx_agreed_indep i r tx he₁ he₂] at hacks
    exact Or.inl ⟨k, tx, hik, hk, htk, hacks⟩
  · exact Or.inr hcl

#print axioms div_pow2_eq_imp_mul_eq
#print axioms sndState_core_agreed_indep
#print axioms sentAcks_agreed_indep
#print axioms receiveState_agreed_indep
#print axioms ackDeadlinesOkCalls_agreed_indep
#print axioms finishedAckOkCalls_agreed_indep

end TcpLayerTopDataAgreedIndep

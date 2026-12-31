import LinkLayer.Lemmas.Progress.OverdueBack

/-! # An accepted Neighbor Discovery message at `T` keeps or starts deadlines at `T`

`Back` across `Accepts`: a solicitation for a tentative address counts it
(its solicitations sent unchanged) or ends its test; an advertisement or a
solicitation sets an entry; a Router Advertisement stamps RetransTimer's
anchor at `T` when it changes it, and lists its router until `T` plus its
lifetime. -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

theorem routerUpdate_ge {now lifetime : Nat} {o : Option Nat} {d : Nat}
    (h : routerUpdate now lifetime o = some d) : now ≤ d := by
  cases o <;> (simp only [routerUpdate] at h; split at h) <;> (try cases h) <;> omega

theorem back_accepts {c : _root_.Link.Calls.Config} {T : Nat} {n n' : _root_.Link.Calls.NdState}
    {ip : IpFields} {icmp : List UInt8} {body : Body} {os : List Option'} {declined : Bool}
    (hk : NsKind n) (hnd : OwnNodup n)
    {selected : Option Ip6}
    (h : _root_.Link.Calls.Accepts c n T ip icmp body os n' declined selected) : Back c T n n' := by
  cases body with
  | ns target =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    split at h
    · rename_i d hd
      split at h
      · exact h.elim
      · split at h
        · split at h
          · rw [h]; exact back_refl c T n
          · exact back_ends hnd h
        · have hst : Back c T n (n.setTest target (dadOnNs c.loopback ip.src d).1) :=
            back_setTest fun d0 h0 => by
              rw [hd] at h0; cases h0; exact (dadOnNs_sent _ _ _).symm
          split at h
          · rw [h]; exact hst
          · exact hst.trans (back_ends (ownNodup_setTest hnd _ _) h)
    · split at h
      · obtain ⟨-, h⟩ := h
        have hob := back_observe (c := c) (T := T) hk ip.src
          (nsLearn ip.src (_root_.Link.Calls.slla os) (n.cache ip.src)) declined
        split at h
        · split at h
          · rw [h]; exact hob.trans (by back_same)
          · split at h
            · rw [h]; exact hob.trans (by back_same)
            · rw [h]; exact hob
        · rw [h]; exact hob.trans (by back_same)
      · split at h
        · exact h.elim
        · rw [h]; exact back_refl c T n
  | na router solicited override target =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · split at h
      · exact back_ends hnd h
      · split at h
        · rw [h]; exact back_refl c T n
        · obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_ifRoutersChanged h; rw [h]
          exact (((back_setEntry hk target _ _).trans (by back_same)).trans
            (back_act (cap := none)
              (fun hns => absurd hns (naUpdate_no_ns _ _ _ _ _))
              (fun hns => absurd hns (naUpdate_no_ns _ _ _ _ _)))).trans (by back_same)
  | ra hop a b lifetime reachable retrans =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨sample, vars', -, -, -, h⟩ := h
    have hob := back_observe (c := c) (T := T) hk ip.src
      (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined
    have hbase : ∀ n₂ : _root_.Link.Calls.NdState,
        n₂.ipv6Disabled = (n.observe T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).ipv6Disabled →
        n₂.own = (n.observe T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).own →
        n₂.dadTimes = (n.observe T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).dadTimes →
        n₂.cache = (n.observe T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).cache →
        n₂.since = (n.observe T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).since →
        n₂.owedNs = (n.observe T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).owedNs →
        n₂.entered = (n.observe T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).entered →
        n₂.sent = (n.observe T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).sent →
        n₂.nsTimes = (n.observe T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).nsTimes →
        n₂.vars = vars' →
        n₂.retransChangedAt = (if vars'.retransTimer ≠ n.vars.retransTimer then T
          else n.retransChangedAt) →
        (∀ x dd, n₂.routers x = some dd → T ≤ dd ∨ n.routers x = some dd) →
        Back c T (n.observe T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined) n₂ := by
      intro n₂ hi ho hd hc hs hn hent hse ht hv hr hro
      have hv1 := _root_.Link.Calls.NdState.observe_vars n T ip.src
        (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined
      have hr1 := _root_.Link.Calls.NdState.observe_retransChangedAt n T ip.src
        (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined
      have hro1 := observe_routers n T ip.src (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined
      have htest : ∀ x, n₂.test x = (n.observe T ip.src
          (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).test x := by
        intro x; unfold _root_.Link.Calls.NdState.test; rw [ho]
      have hvars : T ≤ n₂.retransChangedAt ∨ (n₂.vars.retransTimer = (n.observe T ip.src
          (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).vars.retransTimer ∧
          n₂.retransChangedAt = (n.observe T ip.src
            (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined).retransChangedAt) := by
        by_cases hrt : vars'.retransTimer ≠ n.vars.retransTimer
        · left; rw [hr]; simp [hrt]
        · right
          rw [hv, hv1, hr, hr1]
          exact ⟨Classical.not_not.mp hrt, by simp [hrt]⟩
      refine ⟨fun h => hi ▸ h, hvars, fun x d' h => ?_, fun x en' h => ?_, ?_,
        fun x dd h => ?_, fun p hp => ?_⟩
      · rw [htest] at h
        exact Or.inr (Or.inr ⟨d', h, rfl, by rw [hd]⟩)
      · rw [hc] at h
        exact Or.inr ⟨en', h, rfl, by rw [hs], fun act hp => hn ▸ hp⟩
      · refine nsFine_intro fun p hp => ?_
        rw [hn] at hp
        rcases hvars with h | ⟨h1, h2⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hp, by rw [hs], by rw [ht], h1, h2⟩)
      · rw [hro1]; exact hro x dd h
      · rcases hvars with h | ⟨h1, h2⟩
        · left; unfold nsUnsendableDue; omega
        · right; left
          refine ⟨hn ▸ hp, ?_⟩
          unfold nsUnsendableDue _root_.Link.Calls.NdState.unsendableBase
          rw [hent, hse, ht, h1, h2]
    rcases h with ⟨-, -, -, -, h⟩ | ⟨-, -, h⟩
    · obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_tellIf h
      rw [h]
      exact hob.trans (hbase _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun x dd h => Or.inr h)
    · obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_tellIf h
      rw [h]
      refine hob.trans (hbase _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun x dd h => ?_)
      dsimp only at h
      split at h
      · exact Or.inl (routerUpdate_ge h)
      · exact Or.inr h
  | redirect target destination =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨-, h⟩ := h
    rw [h]
    exact (back_observe hk target _ declined).trans (by back_same)
  | rs =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · rw [h]; exact back_refl c T n

end LinkLayerProgress

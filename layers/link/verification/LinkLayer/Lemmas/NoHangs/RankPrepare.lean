import LinkLayer.Lemmas.NoHangs.RankArp
import LinkLayer.Lemmas.NoHangs.RankTimers
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.NewTick

/-! # `prepare` does not raise `nhRank`

Every answer of `prepare` runs the prefix: the clock (which the rank does
not read), the timers and the prune (`settle_rank`). Then it answers the
head owed frame or an ND frame and changes nothing more; or it stores
`next_due` (`with_next_due_rank`: the ND flag goes down) and answers the
ARP step, which is nothing or `request_header` (`arp_step_rank`); or, with
a deferral at the clock, nothing, maybe after storing `next_due`. So no
answer raises the rank (`prepare_rank`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress LinkLayerNdCore LinkLayerArp

set_option autoImplicit false

namespace LinkNoHangs

/-- **The prefix of `prepare` does not raise the rank.** -/
theorem settle_rank {c : _root_.Link.Calls.Config} {s s1 s2 s3 : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q) (settle : LinkEffect.PrepareSettle Mem s now s1 s2 s3) :
    nhRank s3 ≤ nhRank s ∧ (∃ q3, StateInv c s3 q3) ∧ s3.now = s1.now ∧
      s1.now.val = max s.now.val (min now.val (U64.max - 1)) := by
  have hadv := settle.advance
  rw [advance_spec, ok.injEq] at hadv
  have hval := advance_now_val s now
  have hle : s.now.val ≤ (if callNow now > s.now then callNow now else s.now).val := by
    rw [hval]; omega
  have inv1 : StateInv c s1 (q.at (if callNow now > s.now then callNow now else s.now).val) := by
    rw [← hadv]; exact inv.tick _ hle
  have r1 : nhRank s1 = nhRank s := by rw [← hadv]; rfl
  have hn1 : s1.now.val = max s.now.val (min now.val (U64.max - 1)) := by rw [← hadv]; exact hval
  obtain ⟨q2, inv2, hn2, r2⟩ : ∃ q2, StateInv c s2 q2 ∧ s2.now = s1.now ∧ nhRank s2 ≤ nhRank s1 := by
    cases settle.timers with
    | due hge run =>
      have hdue : s1.due.val ≤ s1.now.val := hge
      obtain ⟨s2', _, q2, tpost⟩ := timers_spec inv1 hdue
      rw [tpost.run, ok.injEq] at run
      subst run
      exact ⟨q2, tpost.inv, tpost.now_eq, (timers_rank inv1 hdue tpost.run).2.2.2.2⟩
    | early _ => exact ⟨_, inv1, rfl, le_refl _⟩
  obtain ⟨q3, inv3, hn3, r3⟩ : ∃ q3, StateInv c s3 q3 ∧ s3.now = s2.now ∧ nhRank s3 ≤ nhRank s2 := by
    cases settle.prune with
    | owed _ run =>
      rw [← hn2] at run
      obtain ⟨s3', _, q3, ppost⟩ := prune_owed_spec inv2
      rw [ppost.run, ok.injEq] at run
      subst run
      exact ⟨q3, ppost.inv, ppost.now_eq, (prune_rank inv2 ppost.run).2.2.2.2.2⟩
    | empty _ => exact ⟨q2, inv2, rfl, le_refl _⟩
  exact ⟨by omega, ⟨q3, inv3⟩, hn3.trans hn2, hn1⟩

/-- **Storing `next_due` puts the ND flag down.** -/
theorem with_next_due_rank {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {d : U64}
    (inv : StateInv c s q) (hd : discovery.Link.next_due Mem s = ok d) :
    nhRank { s with due := d } ≤ nhRank s ∧ StateInv c { s with due := d } q ∧
      dueFlag { s with due := d } = 0 := by
  obtain ⟨d', hd', hdb, -⟩ := LinkLayerNdCore.next_due_spec s inv.own_len_le
  rw [hd, ok.injEq] at hd'
  subst hd'
  have zero : dueFlag { s with due := d } = 0 :=
    dueFlag_zero (next_due_eq_pureNextDue s inv.own_len_le hd)
  exact ⟨nhRank_le (le_refl _) (le_refl _) (le_refl _) (by rw [zero]; exact Nat.zero_le _),
    inv.with_due hdb, zero⟩

/-- **The ARP step of `prepare` does not raise the rank.** -/
theorem arp_step_rank {c : _root_.Link.Calls.Config} {t s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (inv : StateInv c t q) (arp : LinkEffect.PrepareArp Mem now t o s') :
    nhRank s' ≤ nhRank t ∧ (∃ q', StateInv c s' q') ∧ s'.now = t.now := by
  cases arp with
  | quiet _ => exact ⟨le_refl _, ⟨q, inv⟩, rfl⟩
  | request _ run =>
    obtain ⟨o', s4, _, q4, post⟩ := request_header_spec inv
    have same := post.run
    rw [run, ok.injEq, Prod.mk.injEq] at same
    obtain ⟨-, rfl⟩ := same
    exact ⟨request_header_rank inv.owed_up_start_lt inv.owed_up_len_le run, ⟨q4, post.inv⟩,
      by rw [post.frame]⟩

/-- **`prepare` does not raise the rank**, keeps the invariant, and leaves
the link at the call's clock. -/
theorem prepare_rank {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (inv : StateInv c s q) (hprep : linkTakes.LayerInst.prepare s now = ok (o, s')) :
    nhRank s' ≤ nhRank s ∧ (∃ q', StateInv c s' q') ∧
      s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    Mem s now = _ at hprep
  have run := (LinkEffect.prepare_effect Mem s now o s').mp hprep
  cases run with
  | owed settle _ _ _ _ _ =>
    obtain ⟨r, i, n3, n1⟩ := settle_rank inv settle
    exact ⟨r, i, n3 ▸ n1⟩
  | nd settle _ _ _ _ _ =>
    obtain ⟨r, i, n3, n1⟩ := settle_rank inv settle
    exact ⟨r, i, n3 ▸ n1⟩
  | due settle _ _ _ _ _ hnext arp =>
    obtain ⟨r, ⟨q3, i3⟩, n3, n1⟩ := settle_rank inv settle
    obtain ⟨rd, id, -⟩ := with_next_due_rank i3 hnext
    obtain ⟨ra, ia, na⟩ := arp_step_rank id arp
    exact ⟨by omega, ia, by rw [na]; exact n3 ▸ n1⟩
  | idle settle _ _ _ arp =>
    obtain ⟨r, ⟨q3, i3⟩, n3, n1⟩ := settle_rank inv settle
    obtain ⟨ra, ia, na⟩ := arp_step_rank i3 arp
    exact ⟨by omega, ia, by rw [na]; exact n3 ▸ n1⟩
  | held settle _ tail =>
    obtain ⟨r, ⟨q3, i3⟩, n3, n1⟩ := settle_rank inv settle
    cases tail with
    | owed _ => exact ⟨r, ⟨q3, i3⟩, n3 ▸ n1⟩
    | nd _ _ _ _ => exact ⟨r, ⟨q3, i3⟩, n3 ▸ n1⟩
    | idle _ _ => exact ⟨r, ⟨q3, i3⟩, n3 ▸ n1⟩
    | due _ _ _ _ hnext =>
      obtain ⟨rd, id, -⟩ := with_next_due_rank i3 hnext
      exact ⟨by omega, ⟨q3, id⟩, n3 ▸ n1⟩

end LinkNoHangs

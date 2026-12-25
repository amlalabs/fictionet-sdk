import LinkLayer.Lemmas.NoHangs.SameRank
import LinkLayer.Lemmas.NoHangs.SilentArp
import LinkLayer.Lemmas.NoHangs.RankPrepare

/-! # What `prepare`'s prefix keeps

The prefix of `prepare` (the clock, the timers, the prune) does not raise
`nhRank` (`settle_rank`), never lowers what is owed up, and keeps the ARP
deadline and the ARP replies owed. When it keeps the rank it keeps the next
ND deadline and the ND messages owed, and timers it ran found the ND
deadline exact (`settle_wake`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkLayerProgress LinkLayerNdCore

set_option autoImplicit false

namespace LinkNoHangs

/-- What `prepare`'s prefix from `s` at `now` (clock step to `a`) leaves in
`s3`. -/
structure SettleWake (c : _root_.Link.Calls.Config) (now : U64) (s a s3 : ArrayLink) : Prop where
  rank : nhRank s3 ≤ nhRank s
  inv : ∃ q3, StateInv c s3 q3
  now3 : s3.now = a.now
  nowv : a.now.val = max s.now.val (min now.val (U64.max - 1))
  up : s.owed_up_len.val ≤ s3.owed_up_len.val
  arp_due : s3.arp_due = s.arp_due
  arps : arpOwedCount s3 = arpOwedCount s
  addresses : s3.addresses_len = s.addresses_len
  same : nhRank s ≤ nhRank s3 →
    pureNextDue s3 = pureNextDue s ∧ knownNdCount s3 = knownNdCount s ∧
      (s.due.val ≤ a.now.val → dueFlag s = 0)

/-- **What `prepare`'s prefix keeps.** -/
theorem settle_wake {c : _root_.Link.Calls.Config} {s a s2 s3 : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q) (settle : LinkEffect.PrepareSettle Mem s now a s2 s3) :
    SettleWake c now s a s3 := by
  obtain ⟨r, i3, n3, n1⟩ := settle_rank inv settle
  have hadv := settle.advance
  rw [advance_spec, ok.injEq] at hadv
  have hle : s.now.val ≤ a.now.val := by rw [n1]; omega
  have inv1 : StateInv c a (q.at a.now.val) := by
    have h := inv.tick a.now hle
    have e : ({ s with now := a.now } : ArrayLink) = a := by rw [← hadv]
    rw [e] at h; exact h
  have r1 : nhRank a = nhRank s := by rw [← hadv]; rfl
  have up1 : a.owed_up_len = s.owed_up_len := by rw [← hadv]
  have arp1 : a.arp_due = s.arp_due := by rw [← hadv]
  have due1 : a.due = s.due := by rw [← hadv]
  have addrs1 : a.addresses_len = s.addresses_len := by rw [← hadv]
  have arps1 : arpOwedCount a = arpOwedCount s :=
    arpOwedCount_congr (by rw [← hadv]) (by rw [← hadv]) (by rw [← hadv])
  have kn1 : knownNdCount a = knownNdCount s :=
    knownNdCount_congr (by rw [← hadv]) (by rw [← hadv]) (by rw [← hadv])
  have pn1 : pureNextDue a = pureNextDue s := pureNextDue_congr (by rw [← hadv])
  have df1 : dueFlag a = dueFlag s := dueFlag_congr due1 (by rw [← hadv])
  obtain ⟨q2, inv2, n2, r2, up2, arp2, arps2, addrs2, same2⟩ : ∃ q2, StateInv c s2 q2 ∧ s2.now = a.now ∧
      nhRank s2 ≤ nhRank a ∧ a.owed_up_len.val ≤ s2.owed_up_len.val ∧ s2.arp_due = a.arp_due ∧
      arpOwedCount s2 = arpOwedCount a ∧ s2.addresses_len = a.addresses_len ∧
      (nhRank a ≤ nhRank s2 → pureNextDue s2 = pureNextDue a ∧
        knownNdCount s2 = knownNdCount a ∧ (a.due.val ≤ a.now.val → dueFlag a = 0)) := by
    cases settle.timers with
    | due hge run =>
      have hdue : a.due.val ≤ a.now.val := hge
      obtain ⟨s2', es, q2, tpost⟩ := timers_spec inv1 hdue
      rw [tpost.run, ok.injEq] at run
      subst run
      refine ⟨q2, tpost.inv, tpost.now_eq, (timers_rank inv1 hdue tpost.run).2.2.2.2,
        tpost.fields_kept.2.2.2.2.2.1, tpost.fields_kept.2.2.2.1,
        timers_arp_count inv1 hdue tpost.run, tpost.fields_kept.1, fun eq => ?_⟩
      obtain ⟨d0, pn, kn⟩ := timers_same inv1 hdue tpost.run eq
      exact ⟨pn, kn, fun _ => d0⟩
    | early hnot =>
      exact ⟨_, inv1, rfl, le_refl _, le_refl _, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl, fun h => absurd h hnot⟩⟩
  obtain ⟨r3, up3, arp3, arps3, addrs3, same3⟩ : nhRank s3 ≤ nhRank s2 ∧
      s2.owed_up_len.val ≤ s3.owed_up_len.val ∧ s3.arp_due = s2.arp_due ∧
      arpOwedCount s3 = arpOwedCount s2 ∧ s3.addresses_len = s2.addresses_len ∧
      (nhRank s2 ≤ nhRank s3 → pureNextDue s3 = pureNextDue s2 ∧
        knownNdCount s3 = knownNdCount s2) := by
    cases settle.prune with
    | owed _ run =>
      rw [← n2] at run
      obtain ⟨s3', _, q3', ppost⟩ := prune_owed_spec inv2
      rw [ppost.run, ok.injEq] at run
      subst run
      exact ⟨(prune_rank inv2 ppost.run).2.2.2.2.2, ppost.fields_kept.2.2.2.2.1,
        ppost.fields_kept.2.2.2.1, prune_arp_count inv2 ppost.run,
        ppost.fields_kept.1, prune_same inv2 ppost.run⟩
    | empty _ => exact ⟨le_refl _, le_refl _, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  have upv : a.owed_up_len.val = s.owed_up_len.val := by rw [up1]
  refine ⟨r, i3, n3, n1, by omega, arp3.trans (arp2.trans arp1), arps3.trans (arps2.trans arps1),
    addrs3.trans (addrs2.trans addrs1), fun e => ?_⟩
  obtain ⟨pn2, kn2, dz2⟩ := same2 (by omega)
  obtain ⟨pn3, kn3⟩ := same3 (by omega)
  exact ⟨pn3.trans (pn2.trans pn1), kn3.trans (kn2.trans kn1),
    fun h => by rw [← df1]; exact dz2 (by rw [due1]; exact h)⟩

end LinkNoHangs

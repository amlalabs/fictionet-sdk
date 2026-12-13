import LinkLayer.Lemmas.Nd.Core.NeighbourTimerSpec
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Effect.PullPop
import LinkLayer.Inv.State.NewTick

/-! # A pull keeps the burst from rising

`link_no_hangs` orders the work at one time by the burst `MeetsRfc.progress`
already has (`linkBurst * 2^67 + dadRetryRank`, which `emit` and `unsent`
lower), then the deferral mark at the clock, then the notices left to pull
(`pullsLeft`). A pull that hands a record up runs the timers and the ARP
failure pass at the call's clock and pops one notice: the burst does not
rise (`pull_up_burst`), the deferral marks stay, and the link is left at
the call's clock.

* `arp_scan_frame`: the ARP failure pass changes only the ARP rows and the
  owed-up ring.
* `arp_scan_burst_le`: it does not raise `linkBurst` (a failed row had
  sent its last request) and keeps `dadRetryRank`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

/-- The ARP failure pass changes only the ARP rows and the owed-up ring. -/
theorem arp_scan_frame {now : U64} {k : Nat} {s f : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now k s f failed) :
    f = { s with neighbours := f.neighbours, owed_up := f.owed_up, owed_up_len := f.owed_up_len } := by
  induction scan with
  | done _ => rfl
  | skip _ _ _ ih => exact ih
  | expire st _ ih => rw [ih, st.fields]

/-- The ARP failure pass does not raise `linkBurst` and keeps `dadRetryRank`. -/
theorem arp_scan_burst_le {now : U64} {k : Nat} {s f : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now k s f failed) :
    linkBurst f ≤ linkBurst s ∧ dadRetryRank f = dadRetryRank s := by
  refine ⟨?_, by rw [arp_scan_frame scan]; rfl⟩
  induction scan with
  | done _ => exact le_refl _
  | skip _ _ _ ih => exact ih
  | @expire j sb su sf' rw0 _ st _ ih =>
    have hcore : coreWakeRank su = coreWakeRank sb := by
      unfold coreWakeRank knownNdCount
      rw [st.fields]
    have howed : su.owed_len = sb.owed_len := by rw [st.fields]
    have hdad : dadUnsentCount su = dadUnsentCount sb := by
      unfold dadUnsentCount; rw [st.fields]
    have hrs : rsBurst su = rsBurst sb := by
      unfold rsBurst; rw [st.fields]
    have harp : arpBurst su ≤ arpBurst sb := by
      unfold arpBurst
      rw [st.neighbours]
      have hj : j < sb.neighbours.val.length := (List.getElem?_eq_some_iff.mp st.entry).1
      have hset := sum_map_set_add arpSlotBurst sb.neighbours.val j
        { rw0 with kept := .Empty, «until» := core.num.U64.saturating_add now sb.unreachable_ms,
                   want := .No } hj
      have h0 : arpSlotBurst
          { rw0 with kept := .Empty, «until» := core.num.U64.saturating_add now sb.unreachable_ms,
                     want := .No } = 0 := rfl
      omega
    have hle : linkBurst su ≤ linkBurst sb := by
      unfold linkBurst; rw [hcore, howed, hdad, hrs]; omega
    exact ih.trans hle

/-- **A pull that hands a record up keeps the burst from rising**, keeps the
deferral marks, and leaves the link at the call's clock. -/
theorem pull_up_burst {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (inv : StateInv c s q) (run : linkTakes.pull s now = ok (.Up x, s')) :
    linkBurst s' ≤ linkBurst s ∧ dadRetryRank s' ≤ dadRetryRank s ∧
      s'.deferred = s.deferred ∧ s'.now = (LinkEffect.advancedLink s now).now := by
  obtain ⟨s2, s3, popped, h2, h3, -, e, retry, _⟩ :=
    LinkEffect.pull_owed_pops Mem s now (LinkEffect.pull_up_owed Mem s now run)
  have le : s.now.val ≤ (LinkEffect.advancedLink s now).now.val := by
    change s.now.val ≤ (LinkEffect.advancedNow s.now now).val
    rw [LinkEffect.advancedNow_val]; exact le_max_right _ _
  have inva : StateInv c (LinkEffect.advancedLink s now)
      (q.at (LinkEffect.advancedLink s now).now.val) := inv.tick _ le
  have ha : linkBurst (LinkEffect.advancedLink s now) = linkBurst s := rfl
  have hr : dadRetryRank (LinkEffect.advancedLink s now) = dadRetryRank s := rfl
  obtain ⟨b2, r2, d2, n2, q2, inv2⟩ : linkBurst s2 ≤ linkBurst s ∧ dadRetryRank s2 ≤ dadRetryRank s ∧
      s2.deferred = s.deferred ∧ s2.now = (LinkEffect.advancedLink s now).now ∧
      ∃ q2, StateInv c s2 q2 := by
    split_ifs at h2 with hge
    · have hdue : (LinkEffect.advancedLink s now).due.val ≤ (LinkEffect.advancedLink s now).now.val := hge
      obtain ⟨t, es, q', post⟩ := LinkLayerNdCore.timers_spec inva hdue
      rw [post.run, ok.injEq] at h2
      subst h2
      have b := linkBurst_timers_le inva hdue post.run
      exact ⟨ha ▸ b.1, hr ▸ (b.2.2.2 _ dadRetryWeight_tentOnly : dadRetryRank _ ≤ dadRetryRank _), post.deferred_eq, post.now_eq, q', post.inv⟩
    · rw [ok.injEq] at h2
      subst h2
      exact ⟨le_refl _, le_refl _, rfl, rfl, _, inva⟩
  obtain ⟨b3, r3, d3, n3⟩ : linkBurst s3 ≤ linkBurst s2 ∧ dadRetryRank s3 = dadRetryRank s2 ∧
      s3.deferred = s2.deferred ∧ s3.now = s2.now := by
    split_ifs at h3
    · obtain ⟨final, failed, read, scan⟩ :=
        fail_due_arp_read s2 _ inv2.owed_up_start_lt inv2.owed_up_len_le
      rw [read, ok.injEq] at h3
      subst h3
      have fr := arp_scan_frame scan
      exact ⟨(arp_scan_burst_le scan).1, (arp_scan_burst_le scan).2, by rw [fr], by rw [fr]⟩
    · rw [ok.injEq] at h3
      subst h3
      exact ⟨le_refl _, rfl, rfl, rfl⟩
  have kept := LinkEffect.retryAfterPop_fields Mem (by rw [e]) retry
  have b' : linkBurst s' = linkBurst s3 := by rw [kept, e]; rfl
  have r' : dadRetryRank s' = dadRetryRank s3 := by rw [kept, e]; rfl
  have d' : s'.deferred = s3.deferred := by rw [kept, e]
  have n' : s'.now = s3.now := by rw [kept, e]
  exact ⟨by omega, by omega, d'.trans (d3.trans d2), n'.trans (n3.trans n2)⟩

#print axioms pull_up_burst

end LinkNoHangs

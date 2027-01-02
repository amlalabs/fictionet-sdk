import LinkLayer.Lemmas.Nd.Core.NeighbourTimerSpec
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Effect.Pull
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
* `arp_scan_no_more`: it raises no part of the measures. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The ARP failure pass changes only the ARP rows and the owed-up ring. -/
theorem arp_scan_frame {now : U64} {k : Nat} {s f : lm.State} {failed : List U32}
    (scan : ArpFailureScan now k s f failed) :
    f = { s with neighbours := f.neighbours, owed_up := f.owed_up, owed_up_len := f.owed_up_len } := by
  induction scan with
  | done _ => rfl
  | skip _ _ _ ih => exact ih
  | expire st _ ih => rw [ih, st.fields]

/-- The ARP failure pass raises no part of the measures: a failed row had sent its last request. -/
theorem arp_scan_no_more {now : U64} {k : Nat} {s f : lm.State} {failed : List U32}
    (scan : ArpFailureScan now k s f failed) : NoMore s f := by
  have arp : arpBurst f ≤ arpBurst s := by
    induction scan with
    | done _ => exact le_rfl
    | skip _ _ _ ih => exact ih
    | @expire j sb su _ row _ st _ ih =>
      refine ih.trans ?_
      unfold arpBurst
      rw [st.neighbours]
      have changed := sum_map_set_add arpSlotBurst sb.neighbours.val j
        (LinkEffect.failedRow row (core.num.U64.saturating_add now sb.unreachable_ms)) (List.getElem?_eq_some_iff.mp st.entry).1
      have spent : arpSlotBurst (LinkEffect.failedRow row (core.num.U64.saturating_add now sb.unreachable_ms)) = 0 := rfl
      omega
  rw [arp_scan_frame scan] at arp ⊢
  exact { NoMore.refl s with
    burst_le := Nat.add_le_add_left arp _
    arp_le := arp }

/-- **A pull that hands a record up keeps the burst from rising**, keeps the
deferral marks, and leaves the link at the call's clock. -/
theorem pull_up_burst {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (inv : StateInv c s q) (run : lm.takes.pull s now = ok (.Up x, s')) :
    linkBurst s' ≤ linkBurst s ∧ dadRetryRank s' ≤ dadRetryRank s ∧
      s'.deferred = s.deferred ∧ s'.now = (LinkEffect.advancedLink s now).now := by
  obtain ⟨s2, s3, popped, h2, h3, -, e, retry, _⟩ :=
    LinkEffect.pull_owed_pops lm.mem s now (LinkEffect.pull_up_owed lm.mem s now run)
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
      obtain ⟨t, es, q', post⟩ := LinkLayerNdCore.timers_spec inva
      rw [post.run, ok.injEq] at h2
      subst h2
      have less := timers_no_more inva post.run
      exact ⟨ha ▸ less.burst_le, hr ▸ (less.own_le _ dadRetryWeight_tentOnly : dadRetryRank _ ≤ dadRetryRank _),
        post.deferred_eq, post.now_eq, q', post.inv⟩
    · rw [ok.injEq] at h2
      subst h2
      exact ⟨le_refl _, le_refl _, rfl, rfl, _, inva⟩
  obtain ⟨b3, r3, d3, n3⟩ : linkBurst s3 ≤ linkBurst s2 ∧ dadRetryRank s3 ≤ dadRetryRank s2 ∧
      s3.deferred = s2.deferred ∧ s3.now = s2.now := by
    split_ifs at h3
    · obtain ⟨final, failed, read, scan⟩ :=
        fail_due_arp_read s2 _ inv2.owed_up_start_lt inv2.owed_up_len_le
      rw [read, ok.injEq] at h3
      subst h3
      have fr := arp_scan_frame scan
      have less := arp_scan_no_more scan
      exact ⟨less.burst_le, less.own_le _ dadRetryWeight_tentOnly, by rw [fr], by rw [fr]⟩
    · rw [ok.injEq] at h3
      subst h3
      exact ⟨le_refl _, le_refl _, rfl, rfl⟩
  have kept := LinkEffect.retryAfterPop_fields lm.mem (by rw [e]) retry
  have b' : linkBurst s' = linkBurst s3 := by rw [kept, e]; rfl
  have r' : dadRetryRank s' = dadRetryRank s3 := by rw [kept, e]; rfl
  have d' : s'.deferred = s3.deferred := by rw [kept, e]
  have n' : s'.now = s3.now := by rw [kept, e]
  exact ⟨by omega, by omega, d'.trans (d3.trans d2), n'.trans (n3.trans n2)⟩

#print axioms pull_up_burst

end LinkNoHangs

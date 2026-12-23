import LinkLayer.Effect.FailDueArp
import LinkLayer.Step.Driven.Plan.Rest
import LinkLayer.Step.Driven.Plan.ArpRest
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersQuiet
import LinkLayer.Lemmas.Nd.Core.NeighbourTimerSpec
import LinkLayer.Lemmas.WakeProgress.Timers
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query.Routers
import LinkLayer.Effect.Pull
import LinkLayer.Effect.Constants

/-! # The notices a link hands up at one time come to an end

Each `pull` that hands a notice up first runs the link's timers and its ARP
failure pass, which may queue notices, then pops one (`pull_pops`). The
passes settle at one instant:

* level 1 (`PullsAlmost`): the timers are almost calm when due
  (`TimersAlmost`: only failed holds may still run out at the clock) and no
  resolution is spent when the ARP pass is due (`NoSpent`). Every pull that
  hands up leaves the link there: `timers` leaves its timers almost calm,
  and the ARP pass leaves nothing spent, the owed-up ring having room for
  every live resolution (`ResolutionCapacity`).
* level 2 (`PullsCalm`): the timers calm. A pull from level 1 empties the
  failed rows whose hold ran out (a quiet pass, which queues nothing) and
  leaves level 2. From level 2 a pull consumes a report. If the pop frees
  a place for a pending router report, it queues that report.

The ring holds at most 32 notices. At most one router report waits for
room in that ring. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdBridge LinkLayerNdCore Machines

set_option autoImplicit false

namespace LinkDriven

/-- Level 1: the timers almost calm when due, nothing spent on ARP when its
pass is due, at the link's clock. -/
structure PullsAlmost (s : ArrayLink) : Prop where
  timers : s.now ≥ s.due → TimersAlmost s
  arp : s.now ≥ s.arp_due → NoSpent s s.now

/-- Level 2: the timers calm when due, nothing spent on ARP when its pass is
due, at the link's clock. -/
structure PullsCalm (s : ArrayLink) : Prop where
  timers : s.now ≥ s.due → TimersCalm s
  arp : s.now ≥ s.arp_due → NoSpent s s.now

theorem PullsCalm.almost {s : ArrayLink} (calm : PullsCalm s) : PullsAlmost s :=
  ⟨fun d => (calm.timers d).almost, calm.arp⟩

open Classical in
/-- How settled the link's passes are at its clock: 2, 1 or 0. -/
noncomputable def pullLevel (s : ArrayLink) : Nat :=
  if PullsCalm s then 2 else if PullsAlmost s then 1 else 0

/-- Notices and 33 for each level the timer passes still have to settle. -/
noncomputable def pullsLeft (now : U64) (s : ArrayLink) : Nat :=
  LinkLayerNdCore.noticesLeft (LinkEffect.advancedLink s now) +
    33 * (2 - pullLevel (LinkEffect.advancedLink s now))

theorem pullLevel_calm {s : ArrayLink} (calm : PullsCalm s) : pullLevel s = 2 := by
  unfold pullLevel; rw [ite_eq_left calm]

theorem pullLevel_almost {s : ArrayLink} (almost : PullsAlmost s) : 1 ≤ pullLevel s := by
  unfold pullLevel
  split_ifs <;> omega

/-- A link already at the clock of a call keeps it. -/
theorem advancedLink_at {s : ArrayLink} {now : U64} (le : min now.val (U64.max - 1) ≤ s.now.val) :
    LinkEffect.advancedLink s now = s := by
  unfold LinkEffect.advancedLink LinkEffect.advancedNow
  have h : ¬ (callNow now > s.now) := not_callNow_gt le
  simp only [h, ↓reduceIte]

/-- The facts of a pull that hands a notice up, from a link with the
invariant and room reserved for every live resolution: the timers' pass
from the link at the call's clock, the ARP pass, each with room kept, and
the pop. -/
theorem pull_up_read {c : _root_.Link.Calls.Config} {s s' : ArrayLink} {q : _root_.Link.Calls.State}
    {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : linkTakes.pull s now = ok (.Up x, s')) :
    ∃ s2 s3 popped q1,
      StateInv c (LinkEffect.advancedLink s now) q1 ∧
      ResolutionCapacity (LinkEffect.advancedLink s now) ∧
      (if (LinkEffect.advancedLink s now).now ≥ (LinkEffect.advancedLink s now).due then
          discovery.Link.timers Mem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now
        else ok (LinkEffect.advancedLink s now)) = ok s2 ∧
      (if (LinkEffect.advancedLink s now).now ≥ s2.arp_due then
          Link.fail_due_arp Mem s2 (LinkEffect.advancedLink s now).now else ok s2) = ok s3 ∧
      popped.owed_up_len.val + 1 = s3.owed_up_len.val ∧
      popped = { s3 with owed_up_start := popped.owed_up_start, owed_up_len := popped.owed_up_len } ∧
      LinkEffect.retryAfterPop Mem s3 popped = ok s' ∧
      after s3.owed_up_start 32#usize = ok popped.owed_up_start := by
  have clock : s.now.val ≤ (LinkEffect.advancedLink s now).now.val := by
    unfold LinkEffect.advancedLink
    dsimp only
    rw [LinkEffect.advancedNow_val]
    omega
  have inv1 := inv.tick (LinkEffect.advancedLink s now).now clock
  have cap1 : ResolutionCapacity (LinkEffect.advancedLink s now) := cap.frame rfl rfl (le_refl _)
  obtain ⟨s2, s3, popped, h2, h3, len, e, retry, capacity, read, next⟩ :=
    LinkEffect.pull_owed_pops Mem s now (LinkEffect.pull_up_owed Mem s now run)
  rw [up_capacity_spec, ok.injEq] at read
  subst capacity
  exact ⟨s2, s3, popped, _, inv1, cap1, h2, h3, len, e, retry, next⟩

/-- **A pull that hands up leaves the link at level 1**, its timers' and
ARP passes' facts, with the clock and the ARP timer the passes left. -/
theorem pull_up_almost {c : _root_.Link.Calls.Config} {a s2 s3 popped s' : ArrayLink}
    {q1 : _root_.Link.Calls.State}
    (inv1 : StateInv c a q1) (cap1 : ResolutionCapacity a)
    (h2 : (if a.now ≥ a.due then discovery.Link.timers Mem a a.now else ok a) = ok s2)
    (h3 : (if a.now ≥ s2.arp_due then Link.fail_due_arp Mem s2 a.now else ok s2) = ok s3)
    (pop : popped = { s3 with owed_up_start := popped.owed_up_start, owed_up_len := popped.owed_up_len })
    (len : popped.owed_up_len.val + 1 = s3.owed_up_len.val)
    (retry : LinkEffect.retryAfterPop Mem s3 popped = ok s')
    (next : after s3.owed_up_start 32#usize = ok popped.owed_up_start) :
    PullsAlmost s' ∧ s'.now = a.now ∧ noticesLeft s' ≤ 32 ∧
      noticesLeft s' + 1 = noticesLeft s3 := by
  -- The timers' pass.
  obtain ⟨q2, inv2, cap2, now2, almost2⟩ : ∃ q2, StateInv c s2 q2 ∧ ResolutionCapacity s2 ∧
      s2.now = a.now ∧ (s2.now ≥ s2.due → TimersAlmost s2) := by
    by_cases d : a.now ≥ a.due
    · rw [ite_eq_left d] at h2
      obtain ⟨z, es, qz, post⟩ := timers_quiescent_full inv1 d
      have ez : z = s2 := by have := post.run; rw [h2, ok.injEq] at this; exact this.symm
      subst ez
      exact ⟨qz, post.inv, LinkLayerWakeProgress.timers_preserves_resolution_capacity inv1 d h2 cap1,
        post.now_eq, fun _ => ⟨post.quiescent, post.want_none, post.solicit_settled, post.due_set⟩⟩
    · rw [ite_eq_right d, ok.injEq] at h2
      subst h2
      exact ⟨q1, inv1, cap1, rfl, fun d' => absurd d' d⟩
  -- The ARP pass.
  obtain ⟨frame3, cap3, spent3⟩ : s3 = { s2 with
        neighbours := s3.neighbours, owed_up := s3.owed_up, owed_up_len := s3.owed_up_len } ∧
      ResolutionCapacity s3 ∧
      (a.now ≥ s3.arp_due → NoSpent s3 a.now) := by
    by_cases d : a.now ≥ s2.arp_due
    · rw [ite_eq_left d] at h3
      obtain ⟨s3', failed, scanned, trace⟩ :=
        fail_due_arp_read s2 a.now inv2.owed_up_start_lt inv2.owed_up_len_le
      rw [h3, ok.injEq] at scanned
      subst scanned
      have cap3 := trace.preserves_capacity cap2
      exact ⟨trace.frame, cap3, fun _ => no_spent_of_fail inv2.owed_up_start_lt inv2.owed_up_len_le h3 cap3⟩
    · rw [ite_eq_right d, ok.injEq] at h3
      subst h3
      exact ⟨rfl, cap2, fun d' => absurd d' d⟩
  have start : s3.owed_up_start.val < 32 := by rw [frame3]; exact inv2.owed_up_start_lt
  have ringWidth : (32#usize : Usize).val ≤ Usize.max := by
    change 32 ≤ Usize.max
    rw [Usize.max_def]
    rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.numBits, bits]
  obtain ⟨index, run, value⟩ := after_spec s3.owed_up_start 32#usize start ringWidth
  rw [next, ok.injEq] at run
  have head : popped.owed_up_start.val < 32 := by rw [run, value]; exact Nat.mod_lt _ (by decide)
  have limit : s3.upward_notices.val ≤ 32 := by
    rw [frame3]
    exact inv2.upward_notices_le.trans (by decide)
  have routerNext : s3.nd.router_next.val < 2 := by
    rw [frame3]
    exact inv2.router_next.2
  obtain ⟨e, consumed⟩ := retryAfterPop_frame pop len head limit routerNext retry
  have bound : noticesLeft s' ≤ 32 := by
    have le32 : s3.owed_up_len.val ≤ 32 := by unfold ResolutionCapacity at cap3; omega
    have count : noticesLeft s3 ≤ 33 := by unfold noticesLeft; split <;> omega
    omega
  have snow : s'.now = s2.now := by rw [e, pop, frame3]
  have snd : s'.nd = { s2.nd with router_told := s'.nd.router_told } := by rw [e, pop, frame3]
  have sdue : s'.due = s2.due := by rw [e, pop, frame3]
  have sarp : s'.arp_due = s2.arp_due := by rw [e, pop, frame3]
  have sarp3 : s3.arp_due = s2.arp_due := by rw [frame3]
  have sneigh : s'.neighbours = s3.neighbours := by rw [e, pop]
  refine ⟨⟨fun d => ?_, fun d => ?_⟩, snow.trans now2, bound, consumed⟩
  · have d2 : s2.now ≥ s2.due := by rw [← snow, ← sdue]; exact d
    have almost := almost2 d2
    refine almost.frame snow snd sdue inv2.own_len_le ?_
    intro n hn hnz hl hw
    exact liveRowQuiet_of_capacity cap2 hn hnz hl (almost.quiescent.2.1 n hn hnz hl hw) snow
      (by rw [snd]) (by rw [snd])
  · have d3 : a.now ≥ s3.arp_due := by rw [sarp3, ← sarp, ← now2, ← snow]; exact d
    intro row hrow
    rw [sneigh] at hrow
    rw [snow, now2]
    exact spent3 d3 row hrow

/-- **A pull that hands up from level 1 leaves level 2** and pops: its
passes queued nothing. -/
theorem pull_up_calm {c : _root_.Link.Calls.Config} {a s2 s3 s' : ArrayLink}
    {q1 : _root_.Link.Calls.State}
    (inv1 : StateInv c a q1) (cap1 : ResolutionCapacity a) (almost : PullsAlmost a)
    (h2 : (if a.now ≥ a.due then discovery.Link.timers Mem a a.now else ok a) = ok s2)
    (h3 : (if a.now ≥ s2.arp_due then Link.fail_due_arp Mem s2 a.now else ok s2) = ok s3)
    (e : s' = { s3 with
      nd := { s3.nd with router_told := s'.nd.router_told }
      owed_up := s'.owed_up
      owed_up_start := s'.owed_up_start
      owed_up_len := s'.owed_up_len }) : PullsCalm s' := by
  -- The timers' pass is quiet: it empties failed rows whose hold ran out.
  obtain ⟨now2, neigh2, arp2, own2, cap2, calm2⟩ : s2.now = a.now ∧
      s2.neighbours = a.neighbours ∧ s2.arp_due = a.arp_due ∧
      s2.nd.own_len.val ≤ 4 ∧ ResolutionCapacity s2 ∧ (s2.now ≥ s2.due → TimersCalm s2) := by
    by_cases d : a.now ≥ a.due
    · rw [ite_eq_left d] at h2
      obtain ⟨z, es, qz, post⟩ := timers_quiescent_full inv1 d
      have ez : z = s2 := by have := post.run; rw [h2, ok.injEq] at this; exact this.symm
      subst ez
      have al := almost.timers d
      obtain ⟨_, _, _, rows⟩ := post.quiet al.quiescent al.want
      have failed : ∀ nb ∈ z.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true →
          z.now.val < nb.deadline.val := by
        intro nb hnb hnz hf
        obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hnb
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        have get : z.nd.cache.val[j]? = some nb := by rw [List.getElem?_eq_getElem hj, ej]
        rcases rows j hj8 with ⟨same, nondue⟩ | ⟨m, -, -, -, cleared⟩
        · rw [post.now_eq]; exact nondue nb (by rw [← same]; exact get) hnz hf
        · rw [cleared, Option.some.injEq] at get
          subst get
          exact absurd (by simp [LinkEffect.no_neighbour6_eq]) hnz
      exact ⟨post.now_eq, post.neighbours_eq, post.arp_due_eq,
        by rw [post.own_len_eq]; exact inv1.own_len_le,
        LinkLayerWakeProgress.timers_preserves_resolution_capacity inv1 d h2 cap1,
        fun _ => ⟨post.quiescent, failed, post.want_none, post.solicit_settled, post.due_set⟩⟩
    · rw [ite_eq_right d, ok.injEq] at h2
      subst h2
      exact ⟨rfl, rfl, rfl, inv1.own_len_le, cap1, fun d' => absurd d' d⟩
  -- The ARP pass finds nothing spent.
  have e3 : s3 = s2 := by
    by_cases d : a.now ≥ s2.arp_due
    · rw [ite_eq_left d] at h3
      have none : NoSpent s2 a.now := by
        intro row hrow
        rw [neigh2] at hrow
        have da : a.now ≥ a.arp_due := by rw [← arp2]; exact d
        exact almost.arp da row hrow
      rw [fail_rest none, ok.injEq] at h3
      exact h3.symm
    · rw [ite_eq_right d, ok.injEq] at h3
      exact h3.symm
  subst e3
  have snow : s'.now = s3.now := by rw [e]
  have snd : s'.nd = { s3.nd with router_told := s'.nd.router_told } := by rw [e]
  have sdue : s'.due = s3.due := by rw [e]
  have sarp : s'.arp_due = s3.arp_due := by rw [e]
  have sneigh : s'.neighbours = s3.neighbours := by rw [e]
  refine ⟨fun d => ?_, fun d => ?_⟩
  · have d2 : s3.now ≥ s3.due := by rw [← snow, ← sdue]; exact d
    have calm := calm2 d2
    refine calm.frame snow snd sdue own2 ?_
    intro n hn hnz hl hw
    exact liveRowQuiet_of_capacity cap2 hn hnz hl (calm.quiescent.2.1 n hn hnz hl hw) snow
      (by rw [snd]) (by rw [snd])
  · have da : a.now ≥ a.arp_due := by rw [← arp2, ← sarp, ← now2, ← snow]; exact d
    intro row hrow
    rw [sneigh, neigh2] at hrow
    rw [snow, now2]
    exact almost.arp da row hrow

/-- **Every pull that hands a notice up lowers `pullsLeft`**, from a link
with the invariant and room reserved for every live resolution. -/
theorem pullsLeft_lowers {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : linkTakes.pull s now = ok (.Up x, s')) :
    pullsLeft now s' < pullsLeft now s := by
  obtain ⟨s2, s3, popped, q1, inv1, cap1, h2, h3, len, pop, retry, next⟩ := pull_up_read inv cap run
  obtain ⟨almost', now', bound, consumed⟩ := pull_up_almost inv1 cap1 h2 h3 pop len retry next
  have retryFrame := LinkEffect.retryAfterPop_fields Mem (by rw [pop]) retry
  have frame : s' = { s3 with
      nd := { s3.nd with router_told := s'.nd.router_told }
      owed_up := s'.owed_up
      owed_up_start := s'.owed_up_start
      owed_up_len := s'.owed_up_len } := by
    have start : s'.owed_up_start = popped.owed_up_start := by rw [retryFrame]
    conv_lhs => rw [retryFrame, pop]
    rw [start]
  have at' : LinkEffect.advancedLink s' now = s' := by
    apply advancedLink_at
    rw [now']
    unfold LinkEffect.advancedLink
    dsimp only
    rw [LinkEffect.advancedNow_val]
    omega
  unfold pullsLeft
  rw [at']
  have lvl' := pullLevel_almost almost'
  have lvl'2 : pullLevel s' ≤ 2 := by unfold pullLevel; split_ifs <;> omega
  by_cases hc : PullsCalm (LinkEffect.advancedLink s now)
  · have calm' := pull_up_calm inv1 cap1 hc.almost h2 h3 frame
    have timers : s2 = LinkEffect.advancedLink s now := by
      split at h2
      · rw [timers_noop inv1 (hc.timers (by assumption)), ok.injEq] at h2
        exact h2.symm
      · exact (ok.injEq.mp h2).symm
    subst s2
    have arp : s3 = LinkEffect.advancedLink s now := by
      split at h3
      · rw [fail_rest (hc.arp (by assumption)), ok.injEq] at h3
        exact h3.symm
      · exact (ok.injEq.mp h3).symm
    rw [arp] at consumed
    rw [pullLevel_calm hc, pullLevel_calm calm']
    omega
  · by_cases ha : PullsAlmost (LinkEffect.advancedLink s now)
    · have calm' := pull_up_calm inv1 cap1 ha h2 h3 frame
      have l1 : pullLevel (LinkEffect.advancedLink s now) = 1 := by
        unfold pullLevel; rw [ite_eq_right hc, ite_eq_left ha]
      rw [l1, pullLevel_calm calm']
      omega
    · have l0 : pullLevel (LinkEffect.advancedLink s now) = 0 := by
        unfold pullLevel; rw [ite_eq_right hc, ite_eq_right ha]
      rw [l0]
      omega

end LinkDriven

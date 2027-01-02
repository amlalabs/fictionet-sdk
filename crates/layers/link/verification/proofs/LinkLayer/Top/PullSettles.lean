import LinkLayer.Step.Driven.Plan.ArpRest
import LinkLayer.Top.SettledPull

/-! # After a pull that hands nothing up Link is settled

Such a pull ran Link's timers and gave up the lookups over IPv4 that were over. A frame of Link's own may still have to go,
but nothing ends while the clock stands (`LinkSettled.of_pull`), and no wait is over (`LinkSettled.places`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerDisabledV6Eth LinkLayerNdBridge LinkLayerReady LinkLayerState LinkReceiveLimit

set_option autoImplicit false

namespace LinkLayerTop

unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {now : U64}

/-- The clock goes on alike under any receive limit. -/
theorem advanced_limited (limit : Usize) (link : lm.State) (now : U64) :
    advancedLink (limited limit link) now = limited limit (advancedLink link now) := by
  simp only [limited, advancedLink]

/-- A pull does the same at the link whose clock went on to `now` before. -/
theorem pull_advanced {answer} (run : lm.takes.pull a now = ok (answer, b)) :
    lm.takes.pull (advancedLink a now) now = ok (answer, advancedLink b now) := by
  by_cases quiet : Quiet a now
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans run)
    exact pull_quiet lm.mem (s := advancedLink a now) quiet
  · replace run := (pull_busy lm.mem quiet).symm.trans run
    obtain ⟨_, _, passes, clock, -⟩ := pull_owed_swept run
    have reached := (swept_advanced (looks := True) (P := fun _ => True)
        ⟨id, fun _ _ => trivial, fun _ _ _ => trivial⟩ trivial passes).clock
    have same : advancedLink b now = b := advancedLink_at (by rw [clock]; exact reached)
    rw [same]
    refine (pull_busy lm.mem (s := advancedLink a now) quiet).trans (Eq.trans ?_ run)
    unfold Link.pull_owed
    rw [advance_eq, advance_eq, advancedLink_at (advancedLink_reaches a now)]

/-- It ran the timers and ended the lookups over IPv4, each when due. -/
private theorem pulled_nothing (run : lm.takes.pull a a.now = ok (.Nothing, b)) :
    (a.now < a.due ∧ a.now < a.arp_due ∧ b = a) ∨
      ∃ timed, (if a.now ≥ a.due then discovery.Link.timers lm.mem a a.now else ok a) = ok timed ∧
        (if a.now ≥ timed.arp_due then Link.fail_due_arp lm.mem timed a.now else ok timed) = ok b := by
  by_cases quiet : Quiet a a.now
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans run)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at quiet
    exact .inl ⟨quiet.1.2, quiet.2, rfl⟩
  · cases (pull_owed_effect lm.mem _ _ _ _).mp ((pull_busy lm.mem quiet).symm.trans run) with
    | nothing passes =>
      have stays : advancedLink a a.now = a := advancedLink_at (Nat.min_le_left _ _)
      exact .inr ⟨_, by simpa only [stays] using passes.timers, by simpa only [stays] using passes.arp⟩

/-- Its timers have run. -/
private theorem timers_ran {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (inv : StateInv c a q)
    (run : lm.takes.pull a a.now = ok (.Nothing, b)) : Settled b := by
  rcases pulled_nothing run with ⟨early, -, rfl⟩ | ⟨timed, timers, arp⟩
  · exact .of_early inv early
  · have ⟨settled, start, length⟩ : Settled timed ∧ timed.owed_up_start.val < timed.owed_up.val.length ∧
        timed.owed_up_len.val ≤ timed.owed_up.val.length := by
      split at timers
      · obtain ⟨_, _, _, post⟩ := timers_quiescent_full inv
        obtain rfl := Library.ok_inj (post.run.symm.trans timers)
        exact ⟨timers_settled inv timers, post.inv.owed_up_start_lt, post.inv.owed_up_len_le⟩
      · rename_i early
        obtain rfl := Library.ok_inj timers
        exact ⟨.of_early inv (Nat.lt_of_not_le early), inv.owed_up_start_lt, inv.owed_up_len_le⟩
    split at arp
    · obtain ⟨frame, longer, places⟩ := fail_frame start length arp
      exact settled.of_nd (by rw [frame]) (by rw [frame]) longer places
    · exact Library.ok_inj arp ▸ settled

/-- So they have without IPv6, where they have nothing to do. -/
private theorem EthernetAt.timers_ran (eth : EthernetAt a)
    (run : lm.takes.pull a a.now = ok (.Nothing, b)) : Settled b := by
  replace run := (unlimited_pull run).1
  suffices Settled (limited core.num.Usize.MAX b) from this.of_nd rfl rfl le_rfl
  rcases eth with ⟨_, _, inv, -⟩ | ⟨_, _, inv⟩
  · exact LinkLayerTop.timers_ran inv run
  · obtain ⟨-, -, nd, -⟩ := pull_shadow_comm inv _ _ _ run
    have none_ := inv.nd_empty
    refine ⟨⟨fun i inside => ?_, fun n member used => ?_, fun r member used => ?_⟩, fun n member used => ?_⟩
    · rw [nd, none_.own_len_zero] at inside; exact absurd inside (Nat.not_lt_zero i)
    · exact absurd (none_.cache_empty n (nd ▸ member)) used
    · exact absurd (none_.routers_empty r (nd ▸ member)) used
    · exact absurd (none_.cache_empty n (nd ▸ member)) used

/-- It left no lookup over IPv4 that is over. -/
private theorem arp_ran (there : EthernetAt b) (ready : LinkReady a) (after : LinkReady b) (none_ : b.owed_up_len.val = 0)
    (run : lm.takes.pull a a.now = ok (.Nothing, b)) : b.now = a.now ∧ NoneOver b := by
  rcases pulled_nothing run with ⟨-, early, rfl⟩ | ⟨timed, timers, arp⟩
  · exact ⟨rfl, there.none_over early⟩
  · have ⟨clock, ready⟩ : timed.now = a.now ∧ LinkReady timed := by
      split at timers
      · exact ⟨(timers_step_kept timers).clock, (timers_step_kept timers).ready ready⟩
      · exact Library.ok_inj timers ▸ ⟨rfl, ready⟩
    split at arp
    · have now_ : b.now = a.now := (fail_due_arp_keeps_parts lm.mem arp).now.trans clock
      refine ⟨now_, .inl (now_ ▸ no_spent_of_fail ready.owed_up_start ready.owed_up_len arp ?_)⟩
      have room := after.enough_places.lookups
      have rows := pending_arp_count_le b
      have rows6 := pending_nd_count_le b
      unfold ResolutionCapacity
      omega
    · rename_i early
      obtain rfl := Library.ok_inj arp
      exact ⟨clock, there.none_over (clock ▸ Nat.lt_of_not_le early)⟩

private theorem settled_at (eth : EthernetAt a) (there : EthernetAt b) (ready : LinkReady a) (room : 2 < b.upward_notices.val)
    (low : a.now.val + 1 < U64.max) (run : lm.takes.pull a a.now = ok (.Nothing, b)) : LinkSettled a.now b b := by
  have after : LinkReady b := pull_preserves linkReadyKeeper ready run
  have none_ : b.owed_up_len.val = 0 := congrArg (·.val) (pulled_empty run)
  have settled := eth.timers_ran run
  obtain ⟨clock, arp⟩ := arp_ran there ready after none_ run
  exact .of_settled there after room (clock ▸ Nat.min_le_left _ _) settled arp none_ fun row member some_ failed =>
    (settled.neighbors row member some_).failed failed (clock ▸ low)

/-- **After a pull at `now` that hands nothing up** an Ethernet link is settled once its clock is at `now`. -/
theorem LinkSettled.of_pull (eth : EthernetAt (advancedLink a now)) (there : EthernetAt (advancedLink b now)) (ready : LinkReady a)
    (room : 2 < b.upward_notices.val) (behind : a.now.val ≤ now.val) (low : now.val + 1 < U64.max)
    (run : lm.takes.pull a now = ok (.Nothing, b)) : LinkSettled now (advancedLink b now) (advancedLink b now) := by
  have clock : (advancedLink a now).now = now := UScalar.eq_of_val_eq (by
    change (advancedNow a.now now).val = _
    rw [advancedNow_val]
    omega)
  have settled := settled_at eth there ready.unread room (by rwa [clock]) (by rw [clock]; exact pull_advanced run)
  rwa [clock] at settled

/-- At a link that is settled once its clock is at `now`, no wait is over at `now`. -/
theorem LinkSettled.places (settled : LinkSettled now (advancedLink a now) (advancedLink a now)) : PlacesRest now a := by
  have ⟨ready, tested, _⟩ := settled.tests
  have clock : callClock now (advancedLink a now) = callClock now a := by
    unfold callClock advancedLink
    rw [advancedNow_val]
    omega
  exact ⟨⟨ready.unread, clock ▸ tested, fun _ _ => trivial⟩,
    settled.cache.rows.same rfl rfl (fun _ ends => ends.of_same rfl rfl rfl) id⟩

#print axioms LinkSettled.of_pull
#print axioms LinkSettled.places

end LinkLayerTop

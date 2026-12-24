import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Step.DisabledV6Eth.Output
import LinkLayer.Step.Driven.Plan.PullsEnd
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkPacks

/-! # The notices Link hands up at one time come to an end

Each pull that hands one up leaves fewer, on every medium: the timers and the failed ARP lookups of
this time are done by the first, and a notice is popped by each. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open StackDriven.Prepare LinkLayerBareIp

set_option autoImplicit false

namespace StackGlue.Poll

variable {ahead : Prop}

/-- On bare IP no timer runs, so a pull only takes the first notice away. -/
private theorem bare_pull_lowers {c : _root_.Link.Calls.Config} {s s' : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)} (inv : BareIpInv (ahead := ahead) c s q)
    (run : linkTakes.pull s now = ok (.Up x, s')) : s'.owed_up_len.val < s.owed_up_len.val := by
  obtain ⟨s2, s3, popped, timers, arp, less, same, retry, _⟩ :=
    LinkEffect.pull_owed_pops StackEffect.Tx.linkMem s now (LinkEffect.pull_up_owed StackEffect.Tx.linkMem s now run)
  obtain ⟨advanced, _, _, inv1⟩ := bare_log_tick inv now
  rw [LinkEffect.advance_eq] at advanced
  rw [← Library.ok_inj advanced] at inv1
  have two : s2 = LinkEffect.advancedLink s now := by
    split at timers
    · exact Library.ok_inj (timers.symm.trans (bare_timers_noop inv1))
    · exact (Library.ok_inj timers).symm
  subst two
  have three : s3 = LinkEffect.advancedLink s now := by
    split at arp
    · exact Library.ok_inj (arp.symm.trans (fail_due_arp_idle _ _ fun n member => (inv1.nb_idle n member).1))
    · exact (Library.ok_inj arp).symm
  subst three
  rw [LinkEffect.retryAfterPop_bare StackEffect.Tx.linkMem inv1.medium (by rw [same])] at retry
  rw [← Library.ok_inj retry]
  change popped.owed_up_len.val + 1 = s.owed_up_len.val at less
  omega

/-- What Link may still hand up at the time `now`. -/
noncomputable def linkNoticesLeft (mtu : U32) (medium : Medium) (now : U64) (s : StackDriven.LinkState) : Nat :=
  match medium with
  | .Ip => s.owed_up_len.val
  | .Ethernet => if 1280 ≤ mtu.val then LinkDriven.pullsLeft now s
      else LinkDriven.pullsLeft now (LinkLayerDisabledV6Eth.shadowLink s)

theorem configuredLink_pull_lowers {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : Medium}
    {s s' : StackDriven.LinkState} {l h} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (rel : configuredLinkLogRelForMedium cfg mtu medium ahead s l h) (run : linkTakes.pull s now = ok (.Up x, s')) :
    linkNoticesLeft mtu medium now s' < linkNoticesLeft mtu medium now s := by
  unfold configuredLinkLogRelForMedium at rel
  unfold linkNoticesLeft
  cases medium with
  | Ip =>
    obtain ⟨⟨_, body⟩, -⟩ := rel
    exact bare_pull_lowers body.inv run
  | Ethernet =>
    dsimp only at rel ⊢
    split at rel
    · rename_i wide
      obtain ⟨⟨_, body⟩, -⟩ := rel
      simp only [wide, ↓reduceIte]
      exact LinkDriven.pullsLeft_lowers body.inv body.cap_fresh.1 run
    · rename_i narrow
      obtain ⟨⟨_, body⟩, -⟩ := rel
      simp only [narrow, ↓reduceIte]
      exact LinkDriven.pullsLeft_lowers body.inv.shadow body.inv.cap
        (LinkLayerDisabledV6Eth.pull_shadow_comm body.inv now _ _ run).1

#print axioms configuredLink_pull_lowers

end StackGlue.Poll

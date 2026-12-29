import StackProofs.Acceptance.OnMemory
import LinkLayer.Step.DisabledV6Eth.Output
import LinkLayer.Step.Driven.Plan.PullsEnd
import LinkLayer.Top.BarePull
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkPacks

/-! # The notices Link hands up at one time come to an end

Each pull that hands one up leaves fewer, on every medium: the timers and the failed ARP lookups of
this time are done by the first, and a notice is popped by each. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open StackDriven.Prepare LinkLayerBareIp

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {ahead : Prop}

/-- What Link may still hand up at the time `now`. -/
noncomputable def linkNoticesLeft (mtu : U32) (medium : Medium) (now : U64) (s : lm.State) : Nat :=
  match medium with
  | .Ip => s.owed_up_len.val
  | .Ethernet => if 1280 ≤ mtu.val then LinkDriven.pullsLeft now s
      else LinkDriven.pullsLeft now (LinkLayerDisabledV6Eth.shadowLink s)

theorem configuredLink_pull_lowers {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : Medium}
    {s s' : lm.State} {l h} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (rel : configuredLinkLogRelForMedium cfg mtu medium ahead s l h) (run : lm.takes.pull s now = ok (.Up x, s')) :
    linkNoticesLeft mtu medium now s' < linkNoticesLeft mtu medium now s := by
  unfold configuredLinkLogRelForMedium at rel
  unfold linkNoticesLeft
  cases medium with
  | Ip =>
    obtain ⟨⟨_, body⟩, -⟩ := rel
    exact LinkLayerTop.bare_pull_lowers body.inv run
  | Ethernet =>
    dsimp only at rel ⊢
    split at rel
    · rename_i wide
      obtain ⟨⟨_, body⟩, -⟩ := rel
      simp only [wide, ↓reduceIte]
      exact LinkDriven.pullsLeft_lowers body.inv run
    · rename_i narrow
      obtain ⟨⟨_, body⟩, -⟩ := rel
      simp only [narrow, ↓reduceIte]
      exact LinkDriven.pullsLeft_lowers body.inv.shadow
        (LinkLayerDisabledV6Eth.pull_shadow_comm body.inv now _ _ run).1

#print axioms configuredLink_pull_lowers

end StackGlue.Poll

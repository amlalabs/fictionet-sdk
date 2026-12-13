import LinkLayer.Top.Driven.Plan
import LinkLayer.Step.Driven.Plan.PullsEnd
import LinkLayer.Lemmas.BareIp.Inv

/-! # The notices a related link hands up at one time come to an end

For each relation `link_driven_meets_rfc` gives, a measure every `pull` that
hands a notice up lowers: on Ethernet (`TopRel`) `pullsLeft`, from the
invariant and the room reserved for every live resolution; with IPv6
disabled (`DisabledV6EthRel`) `pullsLeft` of the link's shadow, whose pull
is the link's (`pull_shadow_comm`); on the bare IP medium the owed-up
ring's length, since no timer and no ARP failure is ever due there. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerDisabledV6Eth LinkLayerBareIp

set_option autoImplicit false

namespace LinkDriven

variable {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}

/-- **Ethernet (`TopRel`): a pull that hands up lowers `pullsLeft`.** -/
theorem top_pulls_end {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (rel : TopRel c s l h) (run : linkTakes.pull s now = ok (.Up x, s')) :
    pullsLeft now s' < pullsLeft now s := by
  obtain ⟨⟨c', q, inv⟩, cap, -⟩ := top_ground rel
  exact pullsLeft_lowers inv cap run

/-- **Ethernet with IPv6 disabled: a pull that hands up lowers `pullsLeft`
of the shadow.** -/
theorem disabled_pulls_end {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (rel : DisabledV6EthRel c s l h) (run : linkTakes.pull s now = ok (.Up x, s')) :
    pullsLeft now (shadowLink s') < pullsLeft now (shadowLink s) := by
  obtain ⟨⟨c', q', inv'⟩, cap, -⟩ := shadowLinks_ground ⟨c, s, l, h, rel, rfl⟩
  obtain ⟨q, -, -, inv⟩ := id rel
  exact pullsLeft_lowers inv' cap (pull_shadow_comm inv now _ _ run).1

/-- **Bare IP: a pull that hands up pops the owed-up ring**: no timer and no
ARP failure is due on the bare IP medium. -/
theorem bare_pulls_end {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {now : U64} {x : fictionet_interface_packets.ToIp (Slice U8)}
    (rel : BareIpRel c s l h) (run : linkTakes.pull s now = ok (.Up x, s')) :
    s'.owed_up_len.val < s.owed_up_len.val := by
  obtain ⟨q, -, -, inv⟩ := rel
  obtain ⟨s2, s3, popped, h2, h3, len, fields, retry, _⟩ :=
    LinkEffect.pull_owed_pops Mem s now (LinkEffect.pull_up_owed Mem s now run)
  obtain ⟨-, -, -, ticked⟩ := bare_tick inv now
  have timers : (if (LinkEffect.advancedLink s now).now ≥ (LinkEffect.advancedLink s now).due then
      discovery.Link.timers Mem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now
      else ok (LinkEffect.advancedLink s now)) = ok (LinkEffect.advancedLink s now) := by
    split_ifs
    · exact bare_timers_noop ticked
    · rfl
  rw [timers, ok.injEq] at h2
  subst h2
  have scan : (if (LinkEffect.advancedLink s now).now ≥ (LinkEffect.advancedLink s now).arp_due then
      Link.fail_due_arp Mem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now
      else ok (LinkEffect.advancedLink s now)) = ok (LinkEffect.advancedLink s now) := by
    split_ifs
    · exact fail_due_arp_empty _ _ (fun row member => (ticked.nb_empty row member).1)
    · rfl
  rw [scan, ok.injEq] at h3
  subst h3
  have medium : popped.medium = (LinkEffect.advancedLink s now).medium := by rw [fields]
  rw [LinkEffect.retryAfterPop_bare Mem (before := LinkEffect.advancedLink s now) inv.medium medium, ok.injEq] at retry
  subst s'
  have up : (LinkEffect.advancedLink s now).owed_up_len = s.owed_up_len := rfl
  rw [up] at len
  omega

end LinkDriven

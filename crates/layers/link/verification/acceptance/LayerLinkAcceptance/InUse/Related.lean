import LayerLinkAcceptance.InUse.Kept
import LayerLinkAcceptance.InUse.Kind
import LayerLinkAcceptance.InUse.Sends
import LayerLinkAcceptance.InUse.Unwraps
import LinkLayer.Effect.ReceiveLimit.EgressResolving
import LinkLayer.Effect.ReceiveLimit.Seen
import LinkLayer.Top.WantRetry

/-! # The relation of a link with a receive limit, and the calls that keep it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkLayerArp LinkCalls LinkReceiveLimit

set_option autoImplicit false

namespace LinkInUse

open LinkLayerTop (limited)
unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}

/-- With its limit taken away the link is in the relation `Base`. -/
def related (Base : lm.State → List LinkConfigEv → LinkCrossed → Prop) (mtu : U32) (config : memory.Config) : Relation lm :=
  fun limit s l h => (Base (limited core.num.Usize.MAX s) l h ∧ s.receive_limit = limit) ∧ Settled mtu config s

/-- The same for a caller ahead of the link's clock, and before the last number of it. -/
def ahead (Behind : lm.State → U64 → List LinkConfigEv → LinkCrossed → Prop) (mtu : U32) (config : memory.Config) :
    AheadRelation lm :=
  fun limit s t l h =>
    Behind (limited core.num.Usize.MAX s) t l h ∧ s.receive_limit = limit ∧ Settled mtu config s ∧ t.val < U64.max

variable {medium : Medium} {mtu : U32} {config : memory.Config} {c₀ : _root_.Link.Calls.Config}
  {Base : lm.State → List LinkConfigEv → LinkCrossed → Prop}
  {Behind : lm.State → U64 → List LinkConfigEv → LinkCrossed → Prop}

theorem Kind.meets_limited (kind : Kind medium mtu c₀ Base Behind) (limit : Usize) :
    Machines.Calls.MeetsRfc lm.takes noCalls (linkConfigRfc c₀) _root_.Link.Calls.linkReading
      (_root_.Link.Calls.linkMaxFrameFor mtu) (fun _ _ => True) (fun _ _ => True)
      (related Base mtu config limit) _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor mtu)
      (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val) := by
  have met := kind.meets.seen (seen_without_limit limit) (api' := noCalls) fun _ _ no => no
  have free : ∀ s : lm.State, (limited core.num.Usize.MAX s).receive_limit = core.num.Usize.MAX := fun _ => rfl
  simp only [Unlimited, AtLimit, free, and_true] at met
  exact met.restrict (settled_keeps _)

/-- The link told the time, from any clock its caller can be at. -/
theorem Kind.tell (kind : Kind medium mtu c₀ Base Behind) {limit : Usize} {s : lm.State} {t now : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : ahead Behind mtu config limit s t l h)
    (le : t.val ≤ (Machines.callNow now).val) :
    Link.advance lm.mem s now = ok (LinkEffect.told s now) ∧
      ∃ events, JustTime now events ∧ related Base mtu config limit (LinkEffect.told s now) (l ++ events) h := by
  have ran := LinkEffect.advance_told lm.mem (s := s) (now := now) (Nat.le_trans (kind.clock rel.1 :) le)
  obtain ⟨ticks, one_time, after⟩ := kind.advance now rel.1 le
  have early : (Machines.callNow now).val ≤ now.val := by rw [Machines.callNow_val]; omega
  exact ⟨ran, _, justTime_of_only one_time early, ⟨after, rel.2.1⟩,
    rel.2.2.1.after (.advance · ran) fun K old => K.advanced old ran⟩

theorem Kind.at_clock (kind : Kind medium mtu c₀ Base Behind) {limit : Usize} {s : lm.State}
    {l : List LinkConfigEv} {h : LinkCrossed} (rel : related Base mtu config limit s l h) :
    ahead Behind mtu config limit s s.now l h := ⟨kind.here rel.1.1, rel.1.2, rel.2, rel.2.called.ready.2.2.2.1⟩

theorem Kind.limited (kind : Kind medium mtu c₀ Base Behind) : Limited (shipped lm) (related Base mtu config) := by
  intro limit s l h now frame rel over
  have over : s.receive_limit.val < frame.bytes.length := rel.1.2 ▸ over
  have untaken {s' : lm.State} {events} (rel : related Base mtu config limit s' (l ++ events) h) :
      related Base mtu config limit s' (l ++ events) (h ++ [.offered frame]) :=
    ⟨⟨kind.offered frame rel.1.1, rel.1.2⟩, rel.2⟩
  have is : s.medium = medium := (kind.medium_eq rel.1.1 :)
  cases medium with
  | Ip =>
    exact ⟨s, [], arrive_over_bare is over, justTime_nil now, untaken (by simpa using rel)⟩
  | Ethernet =>
    rcases Nat.le_total s.now.val (Machines.callNow now).val with behind | past
    · obtain ⟨ran, events, one_time, after⟩ := kind.tell (kind.at_clock rel) behind
      exact ⟨_, events, arrive_over_ethernet is over ran, one_time, untaken after⟩
    · exact ⟨s, [], arrive_over_ethernet is over (LinkEffect.advance_past lm.mem past), justTime_nil now,
        untaken (by simpa using rel)⟩

theorem Kind.unwraps (kind : Kind medium mtu c₀ Base Behind) :
    Unwraps (shipped lm) medium (related Base mtu config) where
  ethernet := by
    intro limit s l h now frame is rel least most fits own ether
    obtain ⟨_, _, _, address, _⟩ := kind.agrees rel.1.1
    have address : macOf s.address = (linkAddress c₀ l).mac := address is
    exact arrive_ethernet_four ((kind.medium_eq rel.1.1 :).trans is) (rel.1.2 ▸ fits)
      (address ▸ (linkAddress c₀ l).individual) least most own ether
  bare := by
    intro limit s l h now frame is rel fits four
    exact arrive_bare_four ((kind.medium_eq rel.1.1 :).trans is) (rel.1.2 ▸ fits) four

/-- RFC 8200 section 5's least MTU, as the code writes it. -/
private theorem below_least {mtu : U32} : mtu < nd.MIN_LINK_MTU ↔ mtu.val < 1280 := by
  simp [nd.MIN_LINK_MTU, UScalar.lt_equiv]

theorem Kind.reads (kind : Kind medium mtu c₀ Base Behind) :
    Reads (shipped lm) medium mtu c₀ (related Base mtu config) where
  receive_limit rel := congrArg ok rel.1.2
  hardware_addr := by
    intro limit s l h rel
    have is : s.medium = medium := (kind.medium_eq rel.1.1 :)
    obtain ⟨_, _, _, address, _⟩ := kind.agrees rel.1.1
    have read := LinkHardware.hardware_addr_spec lm.mem s
    rw [is] at read
    cases medium with
    | Ip => exact read
    | Ethernet => exact ⟨read, address rfl⟩
  addresses4 := by
    intro limit s l h rel
    obtain ⟨cs, runs, held, _⟩ := kind.agrees rel.1.1
    exact ⟨cs, runs, held.1.map fun _ _ same => bytes4_inj (Prod.mk.inj same).2, fun _ => held.2.mem_iff.symm⟩
  ipv6_disabled := by
    intro limit s l h rel
    refine (LinkEffect.ipv6_disabled_eq lm.mem s).trans (congrArg ok ?_)
    rw [rel.2.device_mtu]
    exact decide_eq_decide.mpr below_least
  supports_family := by
    intro limit s l h address rel
    refine (LinkEffect.supports_family_eq lm.mem s address).trans (congrArg ok ?_)
    rw [rel.2.device_mtu]
    cases address with
    | V4 _ => rfl
    | V6 _ =>
      show (!decide (mtu < nd.MIN_LINK_MTU)) = decide (1280 ≤ mtu.val)
      rw [← decide_not, decide_eq_decide, below_least, Nat.not_lt]

theorem Kind.sends (kind : Kind medium mtu c₀ Base Behind) :
    Sends (shipped lm) medium c₀ (related Base mtu config) where
  send_to := by
    intro limit s l h request rel
    obtain ⟨answer, s', ran, after, _⟩ := (kind.meets_limited limit).header request rel
    refine ⟨answer, s', ran, after, ?_⟩
    have sent := sends_of_header rel.2.called.ready.2.1.1 ran
    have is : s.medium = medium := (kind.medium_eq rel.1.1 :)
    rw [is] at sent
    cases answer <;> exact sent
  want_retry := by
    intro limit s l h now request rel
    obtain ⟨s', _, wants, after, _⟩ := (kind.meets_limited limit).want now request rel
    obtain ⟨wake, wakes, _⟩ := (kind.meets_limited limit).wake after
    exact ⟨s', wake, wants, wakes, LinkLayerTop.want_retry_of_want lm.mem wants wakes⟩
  resolving_v6 := by
    intro limit s l h request rel
    obtain ⟨token, ran, after⟩ := kind.resolving request rel.1.1
    obtain ⟨cs, runs, _, _, names⟩ := kind.agrees rel.1.1
    obtain ⟨s', own, view, keeps⟩ := lift_snd
      (call := (lm.takes.LayerInst.resolving_v6 · request)) (resolving_v6_kept lm.mem request) ran
    obtain rfl : s' = s := (seen_without_limit limit).same (keeps.trans rel.1.2) rel.1.2 view
    exact ⟨token, own, ⟨⟨after, rel.1.2⟩, rel.2⟩, cs, runs, names ran⟩

end LinkInUse

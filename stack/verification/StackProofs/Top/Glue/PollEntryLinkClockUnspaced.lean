import LinkLayer.Top.Form.BroadcastUnspaced
import LinkLayer.Top.Form.DisabledV6.Meets
import LinkLayer.Top.Form.Ethernet.Meets
import StackProofs.Top.Glue.PollEntryDisabledV6LinkClock
import StackProofs.Top.Glue.PollEntryLinkClockSpec
import StackProofs.Top.Glue.PollInitialIfaceReadback
import StackProofs.Top.Glue.PollStackConstructor

/-! # Without `spaced`, five statements about the setter are false

`LinkConfigRel.set_ipv4_broadcasts_step_at`, `LinkClockRel.set_ipv4_broadcasts_step`,
`LinkClockRel.applyLinkRoutesCall_step`, `DisabledV6EthConfigRel.set_ipv4_broadcasts_step_at` and
`DisabledV6EthClockRel.set_ipv4_broadcasts_step`, each by the link of `LinkLayer/Top/Form/BroadcastUnspaced`: its own
clock is at 5500 ms and the relation's at 6000 ms. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth LinkLayerForm LinkLayerForm.Unspaced

set_option autoImplicit false

namespace StackGlue.Poll.Unspaced

/-- The relation holds at 6000 ms, for the RFC state that has only ticked since the link was made. -/
theorem meets {c₀ : _root_.Link.Calls.Config} {s₀ : ArrayLink} (rel : LinkConfigRel c₀ s₀ [] [])
    (early : s₀.now.val ≤ 6000) (unused : s₀.neighbours_used = 0#usize)
    (noHint : s₀.neighbour_hint.«until» = 0#u64) :
    ∃ l, LinkClockRel c₀ (at5500 s₀) 6000#u64 l [] := by
  obtain ⟨es, -, cs, body⟩ := rel.tick_to (targetClock := 6000#u64) early
  exact ⟨_, cs, (by decide : (5500 : Nat) ≤ 6000),
    { runs := body.runs, kept := body.kept, typed := body.typed, inv := meets_inv body.inv unused noHint, solicit_at := body.solicit_at
      cap_fresh := ⟨meets_room body.cap_fresh.1, body.cap_fresh.2⟩, quiet := body.quiet, ns_late := body.ns_late
      quiet_next := body.quiet_next }⟩

/-- The same without IPv6. -/
theorem meets_noV6 {c₀ : _root_.Link.Calls.Config} {s₀ : ArrayLink} (rel : DisabledV6EthConfigRel c₀ s₀ [] [])
    (early : s₀.now.val ≤ 6000) (unused : s₀.neighbours_used = 0#usize)
    (noHint : s₀.neighbour_hint.«until» = 0#u64) :
    ∃ l, DisabledV6EthClockRel c₀ (at5500 s₀) 6000#u64 l [] := by
  obtain ⟨es, -, cs, body⟩ := rel.tick_to (later := 6000#u64) early (by scalar_tac)
  refine ⟨_, (by decide : (5500 : Nat) ≤ 6000), cs, { runs := body.runs, kept := body.kept, typed := body.typed, inv := ?_ }⟩
  exact disabledV6EthInv_frame body.inv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (meets_inv (s₀ := shadowLink s₀) body.inv.shadow unused noHint) (meets_room (s₀ := shadowLink s₀) body.inv.cap)

/-- After the setter no relation without IPv6 holds. -/
theorem breaks_noV6 {s s' : ArrayLink} {list : Slice U32} (named : list.val = [x]) (held : s.neighbours = rows)
    (two : s.neighbours_used = 2#usize) (at_ : s.now = 5500#u64) (room : s.broadcasts_capacity = 4#usize)
    (ran : Link.set_ipv4_broadcasts Mem s list = ok s') {c₀ : _root_.Link.Calls.Config} {clock : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} : ¬ DisabledV6EthConfigRel c₀ { s' with now := clock } l h := by
  rintro ⟨_, body⟩
  exact breaks (s := shadowLink s) named held two at_ room (set_ipv4_broadcasts_withMtu 1500#u32 ran) _ _ _
    body.inv.shadow

/-- There is such a link: one `Link.new` makes, at 1500 octets on Ethernet. -/
theorem made : ∃ (c₀ : _root_.Link.Calls.Config) (s₀ : ArrayLink), LinkConfigRel c₀ s₀ [] [] ∧ Fresh s₀ ∧
    s₀.nd.own_len = 0#usize := by
  let sources : Sources := { nd := { seed := Array.repeat 32#usize 0#u8 }, dad := { seed := Array.repeat 32#usize 0#u8 } }
  obtain ⟨stack, start⟩ := standard_stack_constructor .Ethernet (Array.repeat 6#usize 2#u8) (mtu := 1500#usize)
    (by decide) (by decide) sources { seed := Array.repeat 32#usize 0#u8 } 0#u64 (by decide)
  obtain ⟨⟨_, s₀, _, new, _⟩, _⟩ := stack_new_initial_parts _ _ _ _ _ _ _ start
  exact ⟨_, s₀, (linkConfigRel_start_of_new _ _ _ _ _ _ s₀ rfl (by scalar_tac) new).2.1.1, fresh_of_new new,
    (link_new_initial_fields _ _ _ _ _ _ new).2.2.2.2.2.2.2.1⟩

/-- One made at 576 octets, so without IPv6. -/
theorem made_noV6 : ∃ (c₀ : _root_.Link.Calls.Config) (s₀ : ArrayLink), DisabledV6EthConfigRel c₀ s₀ [] [] ∧ Fresh s₀ ∧
    s₀.nd.own_len = 0#usize := by
  let sources : Sources := { nd := { seed := Array.repeat 32#usize 0#u8 }, dad := { seed := Array.repeat 32#usize 0#u8 } }
  obtain ⟨stack, start⟩ := standard_stack_constructor .Ethernet (Array.repeat 6#usize 2#u8) (mtu := 576#usize)
    (by decide) (by decide) sources { seed := Array.repeat 32#usize 0#u8 } 0#u64 (by decide)
  obtain ⟨⟨_, s₀, _, new, _⟩, _⟩ := stack_new_initial_parts _ _ _ _ _ _ _ start
  exact ⟨_, s₀, (disabledV6EthConfigRel_start_of_new _ _ _ _ _ _ s₀ rfl (by scalar_tac) new).2.1.1, fresh_of_new new,
    (link_new_initial_fields _ _ _ _ _ _ new).2.2.2.2.2.2.2.1⟩

theorem Fresh.early {s₀ : ArrayLink} (fresh : Fresh s₀) : s₀.now.val ≤ 6000 := by rw [fresh.now]; decide

/-- **`LinkConfigRel.set_ipv4_broadcasts_step_at` without `spaced` is false.** -/
theorem set_ipv4_broadcasts_step_at_false : ¬ ∀ {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed} {clock : U64}
    (_ : LinkConfigRel c₀ s l h) (_ : clock.val ≤ s.now.val) (bs : Slice U32),
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem { s with now := clock } bs = ok s' ∧
      LinkConfigRel c₀ { s' with now := s.now }
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  intro old
  obtain ⟨c₀, s₀, rel, fresh, _⟩ := made
  obtain ⟨l, cs, holds⟩ := meets rel (Fresh.early fresh) fresh.used fresh.hint
  obtain ⟨s', ran, _, after⟩ := old (clock := 5500#u64) ⟨cs, holds.at_target⟩ holds.clock_le list
  exact breaks (s := at5500 s₀) list_val rfl rfl rfl fresh.room ran _ _ _ after.inv

/-- **`LinkClockRel.set_ipv4_broadcasts_step` without `spaced` is false.** -/
theorem set_ipv4_broadcasts_step_false : ¬ ∀ {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (_ : LinkClockRel c₀ s targetClock l h) (bs : Slice U32),
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' targetClock
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  intro old
  obtain ⟨c₀, s₀, rel, fresh, _⟩ := made
  obtain ⟨l, holds⟩ := meets rel (Fresh.early fresh) fresh.used fresh.hint
  obtain ⟨s', ran, _, cs, after⟩ := old holds list
  exact breaks (s := at5500 s₀) list_val rfl rfl rfl fresh.room ran _ _ _ after.at_target.inv

/-- **`LinkClockRel.applyLinkRoutesCall_step` without `spaced` is false.** -/
theorem applyLinkRoutesCall_step_false : ¬ ∀ {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {targetClock : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (_ : LinkClockRel c₀ s targetClock l h) (lc : LinkRoutesCall)
    (_ : match lc with
      | .request6 reqNow (.Install _ _ _ _) => targetClock.val ≤ reqNow.val
      | _ => True),
    let nextTarget : U64 := match lc with
      | .request6 reqNow (.Install _ _ _ _) => reqNow
      | _ => targetClock
    ∃ s' es, applyLinkRoutesCall s lc = ok s' ∧ s'.now = s.now ∧
      LinkClockRel c₀ s' nextTarget (l ++ es) h := by
  intro old
  obtain ⟨c₀, s₀, rel, fresh, _⟩ := made
  obtain ⟨l, holds⟩ := meets rel (Fresh.early fresh) fresh.used fresh.hint
  obtain ⟨s', _, ran, _, cs, after⟩ := old holds (.setIpv4Broadcasts list) trivial
  exact breaks (s := at5500 s₀) list_val rfl rfl rfl fresh.room ran _ _ _ after.at_target.inv

/-- **`DisabledV6EthConfigRel.set_ipv4_broadcasts_step_at` without `spaced` is false.** -/
theorem set_ipv4_broadcasts_step_at_noV6_false : ¬ ∀ {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed} {clock : U64}
    (_ : DisabledV6EthConfigRel c₀ s l h) (_ : clock.val ≤ s.now.val) (bs : Slice U32),
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem { s with now := clock } bs = ok s' ∧
      DisabledV6EthConfigRel c₀ { s' with now := s.now }
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  intro old
  obtain ⟨c₀, s₀, rel, fresh, _⟩ := made_noV6
  obtain ⟨l, holds⟩ := meets_noV6 rel (Fresh.early fresh) fresh.used fresh.hint
  obtain ⟨s', ran, after⟩ := old (clock := 5500#u64) holds.at_target holds.clock_le list
  exact breaks_noV6 (s := at5500 s₀) list_val rfl rfl rfl fresh.room ran after

/-- **`DisabledV6EthClockRel.set_ipv4_broadcasts_step` without `spaced` is false.** -/
theorem set_ipv4_broadcasts_step_noV6_false : ¬ ∀ {c₀ : _root_.Link.Calls.Config} {s : StackDriven.LinkState} {t : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} (_ : DisabledV6EthClockRel c₀ s t l h) (addresses : Slice U32),
    ∃ next, Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s addresses = ok next ∧
      DisabledV6EthClockRel c₀ next t (l ++ [.directSetIpv4Broadcasts
        ((addresses.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h ∧ next.now = s.now := by
  intro old
  obtain ⟨c₀, s₀, rel, fresh, _⟩ := made_noV6
  obtain ⟨l, holds⟩ := meets_noV6 rel (Fresh.early fresh) fresh.used fresh.hint
  obtain ⟨s', ran, after, _⟩ := old holds list
  exact breaks_noV6 (s := at5500 s₀) list_val rfl rfl rfl fresh.room ran after.at_target

#print axioms set_ipv4_broadcasts_step_at_false
#print axioms set_ipv4_broadcasts_step_at_noV6_false
#print axioms set_ipv4_broadcasts_step_false
#print axioms applyLinkRoutesCall_step_false
#print axioms set_ipv4_broadcasts_step_noV6_false

end StackGlue.Poll.Unspaced

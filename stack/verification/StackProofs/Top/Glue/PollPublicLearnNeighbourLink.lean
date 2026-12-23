import StackProofs.Effect.Stack.LearnNeighbour4
import LinkLayer.Top.Form.Taught
import StackProofs.Top.Glue.PollEntryLinkClockSpec
import FictionetStack

/-! # The Link relation's facts after the public neighbour call

The call works at the stack's clock, which can be later than the Link's. It does not move the
Link's clock and does not read it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop LinkLayerArp
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {U : Type} {above : Upper U} {u u' : U}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

variable {R MB : Usize}

/-- `LinkConfigRelBody` without its log: what it says of the Link and the rule's state. -/
structure LinkConfigFacts (c₀ : _root_.Link.Calls.Config) (s : StackDriven.LinkState) (cs : LinkConfigState) :
    Prop where
  inv : StateInv (effectiveConfig c₀ cs) s cs.state
  solicit_at : SolicitAtInv s
  cap_fresh : ResolutionCapacity s ∧
    ∀ ea ∈ cs.state.arp.table, cs.state.arp.clock < ea.2 + (effectiveConfig c₀ cs).station.timeout
  quiet : Quiet (effectiveConfig c₀ cs) s cs.state
  ns_late : NsLate s cs.state
  quiet_next : QuietNext (effectiveConfig c₀ cs) s cs.state

private theorem remember_at_clock {link out : ArrayLink} {i : Usize} (clock : U64)
    (ran : Link.remember_neighbour Mem link i = ok out) :
    Link.remember_neighbour Mem { link with now := clock } i = ok { out with now := clock } := by
  unfold Link.remember_neighbour at ran ⊢
  obtain ⟨_, read, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, row, ran⟩ := Library.bind_ok_inv ran
  rw [show ({ link with now := clock } : ArrayLink).neighbours = link.neighbours from rfl, read, Std.bind_ok,
    row, Std.bind_ok]
  cases Library.ok_inj ran
  rfl

/-! The place a new row takes. Follows `LinkLayer/Step/DisabledV6Eth/Mtu.lean`. -/

private theorem first_free_loop_at_clock (clock : U64) (s : ArrayLink) (now : U64) (count : Usize) :
    ∀ (m : Nat) (k : Usize), k.val ≤ count.val → count.val - k.val = m →
      Link.first_free_loop Mem ({ s with now := clock } : ArrayLink) now count k = Link.first_free_loop Mem s now count k := by
  intro m; induction m with
  | zero =>
    intro k hk hm
    have hge : ¬ (k < count) := fun h => by have : k.val < count.val := h; omega
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_right hge, ite_eq_right hge]
  | succ m ih =>
    intro k hk hm
    have hklt : k.val < count.val := by omega
    have hlt : k < count := hklt
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_left hlt, ite_eq_left hlt]
    have hfree : Link.free Mem ({ s with now := clock } : ArrayLink) k now = Link.free Mem s k now := rfl
    rw [hfree]
    congr 1; funext b
    cases b with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by have := count.hBounds; scalar_tac))
      simp only [hk1, Std.bind_ok]
      exact ih k1 (by scalar_tac) (by scalar_tac)

private theorem free_place_at_clock (clock : U64) (s : ArrayLink) (now : U64) :
    Link.free_place Mem ({ s with now := clock } : ArrayLink) now = Link.free_place Mem s now := by
  unfold Link.free_place Link.first_empty Link.first_free Link.neighbours_len
  congr 1; funext empty; congr 1; funext i
  split_ifs
  · rfl
  · congr 1; funext count
    exact first_free_loop_at_clock clock s now count count.val 0#usize (Nat.zero_le _) (by simp)

private theorem place_for_at_clock (clock : U64) (s : ArrayLink) (now : U64) (orig : Origin) :
    Link.place_for Mem ({ s with now := clock } : ArrayLink) now orig = Link.place_for Mem s now orig := by
  unfold Link.place_for Link.oldest_of
  rw [free_place_at_clock]
  rfl

/-- `learn` does not read the Link's clock, and keeps it. -/
theorem learn_at_clock {link out : ArrayLink} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (clock : U64)
    (ran : Link.learn Mem link address mac now insert announced = ok (merged, out)) :
    Link.learn Mem { link with now := clock } address mac now insert announced =
      ok (merged, { out with now := clock }) := by
  refine (learn_effect Mem _ address mac now insert announced merged _).mpr ?_
  cases (learn_effect Mem link address mac now insert announced merged out).mp ran with
  | group a => exact .group a
  | merged a b c d e f g h => exact .merged a b c d e f g (remember_at_clock clock h)
  | locked a b c d e f g => exact .locked a b c d e f g
  | refused a b c d e => exact .refused a b c d e
  | @full _ _ before a b c d e kept none_ =>
    refine .full (before := before) a b c d e ?_ ?_
    · cases kept with
      | none past => exact .none past
      | own low asRef read => exact .own low asRef read
    · cases none_ with
      | own has => exact .own has
      | other lacks place => exact .other lacks ((place_for_at_clock clock link now .Peer).trans place)
  | @added _ _ _ _ before _ _ _ _ a b c d e kept taken f g h i j =>
    refine .added (before := before) a b c d e ?_ ?_ f g h i (remember_at_clock clock j)
    · cases kept with
      | none past => exact .none past
      | own low asRef read => exact .own low asRef read
    · cases taken with
      | own has => exact .own has
      | other lacks place => exact .other lacks ((place_for_at_clock clock link now .Peer).trans place)

/-- A taught row is no open lookup, so there is room for every failure notice as before. -/
theorem capacity_learned {link out : ArrayLink} {now : U64} {address : U32} {mac : Std.Array U8 6#usize}
    (learned : LinkLearn.Learned link now address mac out) (room : ResolutionCapacity link) :
    ResolutionCapacity out := by
  have fewer : pendingArpCount out ≤ pendingArpCount link := by
    have table := learned.table
    change (LinkLearn.rows out).countP isPendingArp ≤ (LinkLearn.rows link).countP isPendingArp
    generalize LinkLearn.rows out = found at table
    have one : ∀ {i : Nat} {old row : Neighbour}, (LinkLearn.rows link)[i]? = some old → row.kept = .Resolved →
        ((LinkLearn.rows link).set i row).countP isPendingArp ≤ (LinkLearn.rows link).countP isPendingArp := by
      intro i old row at_ resolved
      rw [List.countP_set (List.getElem?_eq_some_iff.mp at_).1]
      have no : isPendingArp row = false := by unfold isPendingArp; simp [resolved]
      simp [no]
    cases table with
    | group | locked | full => exact Nat.le_refl _
    | merged _ at_ _ live => exact one at_ live.1
    | renewed _ at_ | added _ _ at_ => exact one at_ rfl
  have same := learned.rest
  unfold ResolutionCapacity at room ⊢
  have up : out.owed_up_len = link.owed_up_len := by rw [same]
  have nd : pendingNdCount out = pendingNdCount link := by unfold pendingNdCount; rw [same]
  rw [up, nd]
  omega

/-- The call is `Link::learn` at the stack's clock, for a pair the program gives. -/
theorem stack_learn_neighbour4_call {before after : Stack R MB} {address : U32} {mac : Std.Array U8 6#usize}
    (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    ∃ merged, Link.learn Mem before.link address mac before.last_now .Yes .No = ok (merged, after.link) := by
  obtain ⟨merged, _, _, learned, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  exact ⟨merged, learned⟩

/-- On Ethernet with IPv6, at the stack's clock: the call changes nothing, or the rule's table has
the pair taught. Any link address, also one no ARP packet may teach. -/
theorem stack_learn_neighbour4_link {c₀ : _root_.Link.Calls.Config} {before after : Stack R MB}
    {address : U32} {mac : Std.Array U8 6#usize} {l : List LinkConfigEv} {h : LinkCrossed}
    {cs : LinkConfigState} (body : LinkClockRelBody c₀ before.link before.last_now l h cs)
    (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    after.link = before.link ∨
      (after.link.now = before.link.now ∧
        LinkConfigFacts c₀ { after.link with now := before.last_now }
          { cs with state := taughtState cs.state address mac before.last_now }) := by
  obtain ⟨merged, link, ip, learned, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  have facts := body.at_target
  have same := ((learn_effect Mem _ _ _ _ _ _ _ _).mp learned).frame
  obtain ⟨outcome, after_⟩ :=
    stateInv_learn_neighbour4 facts.inv facts.cap_fresh.2 (learn_at_clock before.last_now learned)
  rcases after_ with unchanged | inv
  · left
    have rows := congrArg (fun l : ArrayLink => (l.neighbours, l.neighbours_used, l.neighbour_hint)) unchanged
    simp only [Prod.mk.injEq] at rows
    exact show link = before.link by rw [same, rows.1, rows.2.1, rows.2.2]
  · right
    have nd : link.nd = before.link.nd := by rw [same]
    refine ⟨by rw [same], inv, ?_, ⟨?_, ?_⟩, facts.quiet, facts.ns_late, facts.quiet_next⟩
    · exact solicitAtInv_of_rsFields (congrArg rsFields nd) facts.solicit_at
    · exact capacity_learned outcome facts.cap_fresh.1
    · intro entry found
      rcases List.mem_append.mp found with old | new
      · exact facts.cap_fresh.2 entry (List.mem_filter.mp old).1
      · cases List.mem_singleton.mp new
        have clock : cs.state.arp.clock = before.last_now.val := facts.inv.clock_eq
        have keep : 0 < before.link.keep_ms.val := by
          rw [show before.link.keep_ms = KEEP_MS from facts.inv.keep_ms_eq, KEEP_MS]; decide
        have timeout : (effectiveConfig c₀ cs).station.timeout = before.link.keep_ms.val :=
          facts.inv.station_timeout
        show cs.state.arp.clock < before.last_now.val + (effectiveConfig c₀ cs).station.timeout
        omega

#print axioms stack_learn_neighbour4_link

end StackGlue.Poll

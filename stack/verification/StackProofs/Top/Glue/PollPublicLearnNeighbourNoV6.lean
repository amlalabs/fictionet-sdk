import StackProofs.Effect.Stack.LearnNeighbour4
import StackProofs.Top.Glue.PollPublicLearnNeighbourLink
import LinkLayer.Step.DisabledV6Eth.Mtu

/-! # The public neighbour call on Ethernet without IPv6

The invariant of such a Link is the IPv6 one of a Link with a larger MTU, and `learn` reads no MTU. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {U : Type} {above : Upper U} {u u' : U}

variable {R MB : Usize}

/-- On Ethernet without IPv6, at the stack's clock: the call changes nothing, or the rule's table
has the pair taught and the invariant holds. -/
theorem stack_learn_neighbour4_disabledV6 {c : _root_.Link.Calls.Config} {before after : Stack R MB}
    {address : U32} {mac : Std.Array U8 6#usize} {q : _root_.Link.Calls.State}
    (inv : DisabledV6EthInv c { before.link with now := before.last_now } q)
    (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    after.link = before.link ∨
      (after.link.now = before.link.now ∧
        DisabledV6EthInv c { after.link with now := before.last_now } (taughtState q address mac before.last_now)) := by
  obtain ⟨merged, link, ip, learned, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  have coherent := LinkCoherent.of_stateInv inv.shadow
  have ready : NeighbourTableReady before.link :=
    ⟨⟨coherent.used_le, coherent.tail_empty, coherent.hint_valid⟩, inv.shadow.nb_nodup⟩
  have outcome := neighbourLearned_of_run ready learned
  have same := outcome.frame
  have shadowed := (learn_withMtu 1500#u32 _ _ _ _ _ _ _ _ (learn_at_clock before.last_now learned)).1
  rcases stateInv_learn_neighbour4 inv.shadow inv.fresh shadowed with unchanged | shadow
  · left
    have rows := congrArg (fun l : ArrayLink => (l.neighbours, l.neighbours_used, l.neighbour_hint)) unchanged
    simp only [withMtu, Prod.mk.injEq] at rows
    exact show link = before.link by rw [same, rows.1, rows.2.1, rows.2.2]
  · right
    refine ⟨by rw [same], ?_⟩
    have room : ResolutionCapacity link :=
      capacity_learned outcome (show ResolutionCapacity before.link from inv.cap)
    have fresh : ∀ entry ∈ (taughtState q address mac before.last_now).arp.table,
        q.arp.clock < entry.2 + c.station.timeout := by
      intro entry found
      rcases List.mem_append.mp found with old | new
      · exact inv.fresh entry (List.mem_filter.mp old).1
      · cases List.mem_singleton.mp new
        have clock : q.arp.clock = before.last_now.val := inv.shadow.clock_eq
        have keep : 0 < before.link.keep_ms.val := by
          rw [show before.link.keep_ms = KEEP_MS from inv.shadow.keep_ms_eq, KEEP_MS]; decide
        have timeout : c.station.timeout = before.link.keep_ms.val := inv.shadow.station_timeout
        show q.arp.clock < before.last_now.val + c.station.timeout
        omega
    have capacity : ResolutionCapacity (shadowLink { link with now := before.last_now }) := room
    dsimp only
    generalize link = out at same shadow capacity
    rw [same] at shadow capacity ⊢
    exact { inv with
      nd_empty := { inv.nd_empty with }
      shadow := shadow
      cap := capacity
      fresh := fresh }

#print axioms stack_learn_neighbour4_disabledV6

end StackGlue.Poll

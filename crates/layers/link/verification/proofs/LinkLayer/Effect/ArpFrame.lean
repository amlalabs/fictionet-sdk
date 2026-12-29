import LinkLayer.Inv.State.Memory
import Library

/-! # ARP frame admission

When the owed queue is full, due timers and pruning get a chance to make room
first. While it stays full the link leaves a request for its own address unread,
since it has no room for the reply. It reads every other packet. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The link once a full owed queue has had its due timers and pruning. -/
def arpSettle (s : lm.State) : Result lm.State :=
  if s.owed_len = 8#usize then do
    let timed ← if s.now ≥ s.due then discovery.Link.timers lm.mem s s.now else ok s
    discovery.Link.prune_owed lm.mem timed s.now
  else ok s

/-- The link leaves `p` unread: `p` asks for a reply and the queue has no room. -/
def ArpUnread (s : lm.State) (p : Slice U8) : Prop :=
  s.owed_len = 8#usize ∧ Link.asked_by lm.mem s p = ok true

theorem arp_frame_eq (s : lm.State) (p : Slice U8) :
    Link.arp_frame lm.mem s p = (do
      let settled ← arpSettle s
      if settled.owed_len = 8#usize then do
        let asked ← Link.asked_by lm.mem settled p
        if asked then ok settled else Link.arp lm.mem settled s.now p
      else Link.arp lm.mem settled s.now p) := by
  have capacity (state : lm.State) : state.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice]
  simp only [Link.arp_frame, arpSettle, link_places, Std.bind_ok, capacity]

variable {s settled : lm.State} {p : Slice U8}

theorem arp_frame_unread (settle : arpSettle s = ok settled) (unread : ArpUnread settled p) :
    Link.arp_frame lm.mem s p = ok settled := by
  rw [arp_frame_eq, settle, Std.bind_ok, ite_eq_left unread.1, unread.2, Std.bind_ok]
  exact ite_eq_left rfl

theorem arp_frame_read (settle : arpSettle s = ok settled)
    (returns : ∃ asked, Link.asked_by lm.mem settled p = ok asked) (read : ¬ ArpUnread settled p) :
    Link.arp_frame lm.mem s p = Link.arp lm.mem settled s.now p := by
  obtain ⟨asked, returns⟩ := returns
  rw [arp_frame_eq, settle, Std.bind_ok]
  split
  · cases asked with
    | true => exact absurd ⟨‹_›, returns⟩ read
    | false => rw [returns, Std.bind_ok]; exact ite_eq_right Bool.false_ne_true
  · rfl

/-- A run settles the queue, then leaves the packet unread or reads it. -/
theorem arp_frame_run {s' : lm.State} (run : Link.arp_frame lm.mem s p = ok s') :
    ∃ settled, arpSettle s = ok settled ∧
      (s' = settled ∧ ArpUnread settled p ∨ Link.arp lm.mem settled s.now p = ok s') := by
  rw [arp_frame_eq] at run
  obtain ⟨settled, settle, finish⟩ := Library.bind_ok_inv run
  refine ⟨settled, settle, ?_⟩
  split at finish
  · obtain ⟨asked, asks, finish⟩ := Library.bind_ok_inv finish
    cases asked with
    | true => exact .inl ⟨(Library.ok_inj finish).symm, ‹_›, asks⟩
    | false => exact .inr finish
  · exact .inr finish

/-- A frame preserves any property preserved by its timer, prune and receive steps. -/
theorem arp_frame_preserves {P : lm.State → Prop} {s s' : lm.State} {p : Slice U8}
    (initial : P s)
    (timers : ∀ {before after now}, P before →
      discovery.Link.timers lm.mem before now = ok after → P after)
    (prune : ∀ {before after now}, P before →
      discovery.Link.prune_owed lm.mem before now = ok after → P after)
    (receive : ∀ {before after now}, P before →
      Link.arp lm.mem before now p = ok after → P after)
    (run : Link.arp_frame lm.mem s p = ok s') : P s' := by
  obtain ⟨settled, settle, finish⟩ := arp_frame_run run
  have ready : P settled := by
    unfold arpSettle at settle
    split at settle
    · obtain ⟨timed, tick, cleanup⟩ := Library.bind_ok_inv settle
      apply prune _ cleanup
      split at tick
      · exact timers initial tick
      · exact (Result.ok_injective tick) ▸ initial
    · exact (Result.ok_injective settle) ▸ initial
  rcases finish with ⟨rfl, -⟩ | read
  · exact ready
  · exact receive ready read

end LinkEffect

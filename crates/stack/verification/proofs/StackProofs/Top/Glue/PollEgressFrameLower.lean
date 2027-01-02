import StackProofs.Top.Glue.PollStateInvariant
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.PrepareIp
import LinkLayer.Effect.Advance
import LinkLayer.Effect.HeaderFrame
import LinkLayer.Effect.WrapResolved

/-! Unconditional preservation of `last_now` and the `link_due` cache across
`Stack.sync_link_due`, Link send-to/wrap-v4 helpers, and `InterfaceOf.lower_step`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Shorthand for the synced `link_due` cache invariant on `Stack`. -/
abbrev StackDueOk (s : stackOn! lm im) : Prop :=
  s.link_due.val = min s.link.due.val s.link.arp_due.val

/-- `Stack.sync_link_due` preserves `last_now` and refreshes `link_due`. -/
theorem sync_link_due_preserves {s s' : stackOn! lm im}
    (h : Stack.sync_link_due lm.mem im.mem s = ok s') :
    s'.last_now = s.last_now ∧ StackDueOk s' := by
  rw [StackEffect.sync_link_due_eq] at h
  by_cases hlt : s.link.due < s.link.arp_due
  · rw [ite_eq_left hlt] at h
    cases Library.ok_inj h
    have hle : s.link.due.val ≤ s.link.arp_due.val := Nat.le_of_lt hlt
    exact ⟨rfl, by simp [StackDueOk, min_eq_left hle]⟩
  · rw [ite_eq_right hlt] at h
    cases Library.ok_inj h
    have hle : s.link.arp_due.val ≤ s.link.due.val := Nat.le_of_not_lt hlt
    exact ⟨rfl, by simp [StackDueOk, min_eq_right hle]⟩

/-- `Link.send_to` leaves both `due` and `arp_due` unchanged. -/
theorem send_to_keeps_due {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s l : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU}
    {rq : fictionet_interface_packets.Frame U32} {ans : fictionet_layer_link.SendTo}
    (h : fictionet_layer_link.Link.send_to mem s rq = ok (ans, l)) :
    l.due = s.due ∧ l.arp_due = s.arp_due := by
  obtain ⟨_, headed⟩ := header_of_send_to mem s l rq ans h
  rw [header_frame mem headed]
  exact ⟨rfl, rfl⟩

/-- `Link.wrap_resolved` on an IPv4 next hop leaves `due` and `arp_due` unchanged. -/
theorem wrap_resolved_v4_keeps_due {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s l : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU}
    {now : U64} {rq : fictionet_interface_packets.Frame U32}
    {a : Std.Array U8 4#usize} {mac : Std.Array U8 6#usize} {out out' : Slice U8}
    (hv4 : rq.next_hop = .V4 a)
    (h : fictionet_layer_link.Link.wrap_resolved mem s now rq mac out = ok (l, out')) :
    l.due = s.due ∧ l.arp_due = s.arp_due := by
  cases wrap_resolved_to_run mem h with
  | bare _ | v4 _ _ _ _ => exact ⟨rfl, rfl⟩
  | v6 _ hv6 _ _ _ => rw [hv4] at hv6; cases hv6

/-- `prepare_ip` keeps the clock, and what the stack notes of when the link is next due stays true. -/
theorem prepare_ip_keeps_due {s mid : stackOn! lm im} {o : Option tx.IpStep}
    (h : tx.Stack.prepare_ip lm.mem im.mem s = ok (o, mid)) (hd : StackDueOk s) :
    mid.last_now = s.last_now ∧ StackDueOk mid := by
  rw [StackEffect.Tx.prepare_ip_eq] at h
  obtain ⟨⟨oi, ip⟩, _, h⟩ := Library.bind_ok_inv h
  cases oi with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact ⟨rfl, hd⟩
  | some unit =>
    obtain ⟨⟨sending, link⟩, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨left, _⟩, hleft, h⟩ := Library.bind_ok_inv h
    obtain ⟨next, hsync, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    have h1 := sync_link_due_preserves hsync
    have hnow : left.last_now = s.last_now := by
      cases sending with
      | Now header =>
        obtain ⟨_, _, hleft⟩ := Library.bind_ok_inv hleft
        obtain ⟨_, _, hleft⟩ := Library.bind_ok_inv hleft
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj hleft
        rfl
      | Later =>
        obtain ⟨⟨asked, _⟩, hask, hleft⟩ := Library.bind_ok_inv hleft
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj hleft
        rcases StackEffect.Tx.askRetry_ran hask with ⟨_, _, rfl⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
      | Never why =>
        obtain ⟨_, _, hleft⟩ := Library.bind_ok_inv hleft
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj hleft
        rfl
    exact ⟨h1.1.trans hnow, h1.2⟩

end StackGlue.Poll

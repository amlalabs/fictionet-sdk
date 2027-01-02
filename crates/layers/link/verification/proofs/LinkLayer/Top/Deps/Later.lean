import LinkLayer.Effect.Entry.Sending
import LinkLayer.Top.Deps.Calls
import LinkLayer.Top.Deps.Nothing
import LinkLayer.Top.Deps.Now

/-! # After the answer `Later` the link wakes in time

`header` answers `Later` for a next hop whose address is not known. `want` then has the link ask for it, and the link has a
wake, also after a `prepare` that offers nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s s' : lm.State}
  {q : _root_.Link.Calls.State} {now : U64} {rq : fictionet_interface_packets.Frame U32}

/-- ARP has a deadline, or the host has a notice to take. -/
def ArpWakes (s : lm.State) : Prop := s.arp_due.val < U64.max ∨ 0 < s.owed_up_len.val

theorem ArpWakes.wake (wakes : ArpWakes s) : ∃ w, lm.layer.wake s = ok w ∧ w.val ≠ U64.max := by
  apply wake_ne_max_of_plain lm.mem s
  have := u64_max_nat
  unfold plainWake
  split
  · change (0 : Nat) ≠ _
    omega
  · next none_ =>
    have set : s.arp_due.val < U64.max := wakes.resolve_right fun some_ => none_ (by
      rw [decide_eq_true (show s.owed_up_len > 0#usize from some_), Bool.or_true])
    split
    · omega
    · next first =>
      have : ¬ s.arp_due.val < s.due.val := first
      omega

/-- **After the answer `Later` for an IPv4 next hop** ARP wakes the link. -/
theorem later4_wakes (inv : StateInv c s q) {hop : Std.Array U8 4#usize} (to_ : rq.next_hop = .V4 hop)
    (later : headerAnswer lm.mem s rq = ok .Later) (want : lm.layer.want s now rq = ok s') :
    ArpWakes s' ∧ ∀ {t}, lm.layer.prepare s' now = ok (none, t) → ArpWakes t := by
  let target := core.num.U32.from_be_bytes hop
  obtain ⟨_, answer⟩ := header_v4_spec inv rq hop to_
  obtain rfl := Library.ok_inj (answer.run.symm.trans later)
  obtain ⟨addressed, -, -, missing⟩ := answer.later_case rfl
  obtain ⟨ordinary, unfailed⟩ := later_v4_guards inv rq hop to_ later
  have moves := le_advancedNow s.now now
  have start : StateInv c (advancedLink s now) _ := inv.tick _ moves
  have ordinary : Link.arp_group4 lm.mem (advancedLink s now) target = ok false :=
    (arp_group4_matches_station _ _ start.station_broadcasts target).trans
      ((arp_group4_matches_station _ _ inv.station_broadcasts target).symm.trans ordinary)
  have unfailed : Link.failed4 lm.mem (advancedLink s now) (advancedLink s now).now target = ok false := by
    obtain ⟨_, read, held⟩ := failed4_read_at s s.now target
    obtain rfl := Library.ok_inj (read.symm.trans unfailed)
    obtain ⟨_ | _, read, held'⟩ := failed4_read_at (advancedLink s now) (advancedLink s now).now target
    · exact read
    · obtain ⟨row, member, address, live⟩ := held'.mp rfl
      cases held.mpr ⟨row, member, address, moves.trans_lt live⟩
  obtain ⟨s', _, _, asked⟩ := resolve4_spec start target
  obtain rfl := Library.ok_inj (asked.run.symm.trans ((want_v4_eq inv.medium to_).symm.trans want))
  have wakes := asked.scheduled addressed ordinary unfailed fun row member address ⟨kept, live⟩ =>
    missing row member address ⟨kept, moves.trans_lt live⟩
  refine ⟨wakes.elim .inr fun set => .inl set.1, fun {t} run => ?_⟩
  obtain ⟨_, p, u, _, -, post, inv', stored, tail⟩ := prepare_nothing asked.inv run
  rw [advancedLink_at (by rw [asked.frame]; exact advancedLink_reaches s now)] at post
  obtain ⟨clock, addresses, rows, due, up⟩ : u.now = s'.now ∧ u.addresses_len = s'.addresses_len ∧
      u.neighbours = s'.neighbours ∧ u.arp_due = s'.arp_due ∧ s'.owed_up_len.val ≤ u.owed_up_len.val := by
    obtain rfl | ⟨_, -, rfl⟩ := stored <;> exact ⟨post.now_eq, post.arp_kept⟩
  obtain rfl | ⟨late, request⟩ := tail
  · exact wakes.elim (fun some_ => .inr (some_.trans_le up)) fun set => .inl (due ▸ set.1)
  obtain some_ | ⟨set, addressed, asks⟩ := wakes
  · exact .inr (some_.trans_le (up.trans (request_header_upward_length_le inv' request)))
  refine request_header_busy_of_resolve4 inv' (due ▸ set) request ⟨by rw [addresses]; exact addressed, ?_⟩
  obtain waiting | ⟨-, full, ahead⟩ := asks
  · exact .inl (by rw [rows]; exact waiting)
  · refine .inr ⟨?_, by rw [clock, free_place_same lm.mem rows, rows]; exact full⟩
    by_contra early
    rw [clock] at early
    exact late (by rw [post.now_eq, due]; exact ahead (Nat.lt_of_not_le early))

/-- **After the answer `Later` for an IPv6 next hop** the link is busy, and wakes also after a `prepare` that offers
nothing. -/
theorem later6_wakes (deps : TopDeps (lm := lm) c) (inv : StateInv c s q) {hop : Std.Array U8 16#usize}
    (to_ : rq.next_hop = .V6 hop)
    (askable : Link.destination lm.mem s (.V6 hop) = ok none ∧
      let addr := core.num.U128.from_be_bytes hop
      addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
      (∃ src, nd.Nd.assigned_source lm.mem s.nd = ok src ∧
        (src ≠ 0#u128 ∨ nd.Nd.has_tentative lm.mem s.nd = ok true)))
    (want : lm.layer.want s now rq = ok s') :
    Machines.Calls.Busy lm.takes s' now ∧
      ∀ t, lm.layer.prepare s' now = ok (none, t) → ∃ w, lm.layer.wake t = ok w ∧ w.val ≠ U64.max := by
  obtain ⟨s', _, _, asked⟩ := deps.resolve6_spec (inv.tick _ (le_advancedNow s.now now)) (core.num.U128.from_be_bytes hop)
  obtain rfl := Library.ok_inj (asked.run.symm.trans ((want_v6_eq inv.medium to_).symm.trans want))
  obtain ⟨busy, rests⟩ := asked.waiting hop rfl askable
  have same := prepare_eq_at_now s' now (by rw [asked.now_eq]; exact advancedLink_reaches s now)
  exact ⟨busy.imp_right fun ⟨header, t, run⟩ => ⟨header, t, same.trans run⟩, fun t run => rests t (same.symm.trans run)⟩

end LinkLayerTop

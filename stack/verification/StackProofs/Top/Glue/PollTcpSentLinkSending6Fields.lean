import StackProofs.Top.Glue.PollEgressNetworkQuiet
import StackProofs.Top.Glue.PollEgressFrameLower
import StackProofs.Top.Glue.PollEgressFrameSteps
import LinkLayer.Effect.Header
import LinkLayer.Effect.Advance
import LinkLayer.Effect.WrapResolved
import LinkLayer.Effect.Discovery.SendingQuiet
import StackProofs.Effect.Time.MaxInstantMs

/-! Pure native Link-layer quietness and fixed-point transfer leaves across a
native TCP `.Sent` step (`InterfaceOf.tcp_step` on both BareIp and Ethernet).

Key findings:
- Bare IP (`isIp = true`): `stack.link` and `stack.link_due` are unchanged.
- Ethernet + IPv4: `Link.send_to` updates only `neighbour_hint` and
  `emit_tcp_eth` leaves `link` and `link_due` unchanged.
- Ethernet + IPv6: `Link.wrap_resolved` runs `Link.advance` and
  `discovery.Link.sending6`, which preserves all ARP/owed/deferral fields and
  keeps `now < due` whenever `(Machines.callNow tick).val < U64.max - 1`
  (discharged by `tick ≤ facade.MAX_INSTANT_MS`). At `tick ≥ U64.max - 1`,
  transitioning a `Stale` IPv6 neighbour to `Delay` clamps the deadline to
  `U64.max - 1 = now`, breaking `now < due` and flipping `needs_link_drain`
  to `true` (proved by `link_wrap_resolved_v6_stale_at_clock_end_breaks_nd_future`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link
open StackDriven.Prepare (linkTakes)
open StackEffect.Tx (linkMem)
open LinkEffect (link_sending6_preserves_quiet_fields)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Settled Link quietness predicate & clock bound -/

/-- Settled Link quietness fields matching `link_prepare_none_of_settled`. -/
structure LinkSettledQuietAt (link : StackDriven.LinkState) (tick : U64) : Prop where
  clock : link.now = Machines.callNow tick
  ndFuture : link.now < link.due
  empty : link.owed_len = 0#usize
  arpQuiet : link.now < link.arp_due ∨ Link.deferred_now linkMem link = ok true

/-- A settled quiet Link state is a fixed point of same-tick `Link.prepare`. -/
theorem LinkSettledQuietAt.prepare_none {link : StackDriven.LinkState} {tick : U64}
    (h : LinkSettledQuietAt link tick) :
    linkTakes.LayerInst.prepare link tick = ok (none, link) :=
  link_prepare_none_of_settled h.clock h.ndFuture h.empty h.arpQuiet

/-- Every poll tick within `facade.MAX_INSTANT_MS` stays strictly below
`U64.max - 1`, so `callNow tick = tick` and `saturating_add` + `active_at`
on positive ND delays stay strictly in the future. -/
theorem tick_lt_sub_one_of_le_max_instant_ms {tick : U64}
    (hle : tick ≤ facade.MAX_INSTANT_MS) :
    tick.val < U64.max - 1 ∧ (Machines.callNow tick).val < U64.max - 1 := by
  have hmax : facade.MAX_INSTANT_MS.val = 9223372036854775 := by simp [StackTime.max_instant_ms_eq]
  have hu : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have h1 : tick.val < U64.max - 1 := by
    have : tick.val ≤ facade.MAX_INSTANT_MS.val := hle
    omega
  refine ⟨h1, ?_⟩
  rw [Machines.callNow_val]
  omega

/-- From `LowerStackReady s`, `tx.Stack.needs_link_drain s = ok false`, and
`s.link.now = Machines.callNow s.last_now` with `s.last_now.val < U64.max`,
the Link is settled-quiet with both ND and ARP timers strictly in the future. -/
theorem linkSettledQuietAt_of_needs_link_drain_false {R MB : Usize} {s : Stack R MB}
    (hr : LowerStackReady s)
    (hidle : tx.Stack.needs_link_drain s = ok false)
    (hclk : s.link.now = Machines.callNow s.last_now)
    (hlt : s.last_now.val < U64.max) :
    LinkSettledQuietAt s.link s.last_now ∧
      s.link.now < s.link.due ∧ s.link.now < s.link.arp_due ∧ s.link.owed_len = 0#usize := by
  unfold tx.Stack.needs_link_drain at hidle
  have hcond := Library.ok_inj hidle
  have hEqNow : s.link.now = s.last_now := by
    rw [hclk, Machines.callNow_of_lt hlt]
  have hnotOwed : ¬ (0#usize < s.link.owed_len) := by
    intro hpos
    have : (decide (0#usize < s.link.owed_len) || decide (s.link_due ≤ s.last_now)) = true := by
      simp [hpos]
    rw [this] at hcond; cases hcond
  have hnotDue : ¬ (s.link_due ≤ s.last_now) := by
    intro hle
    have : (decide (0#usize < s.link.owed_len) || decide (s.link_due ≤ s.last_now)) = true := by
      simp [hle]
    rw [this] at hcond; cases hcond
  have hempty : s.link.owed_len = 0#usize := by
    apply UScalar.eq_of_val_eq
    change s.link.owed_len.val = 0
    have h0 : ¬ (0 < s.link.owed_len.val) := hnotOwed
    omega
  have hltDue : s.last_now.val < s.link_due.val := Nat.lt_of_not_ge hnotDue
  have hdueMin := hr.linkDue
  have hnd : s.link.now < s.link.due := by
    change s.link.now.val < s.link.due.val
    rw [hEqNow]; omega
  have harp : s.link.now < s.link.arp_due := by
    change s.link.now.val < s.link.arp_due.val
    rw [hEqNow]; omega
  exact ⟨⟨hclk, hnd, hempty, Or.inl harp⟩, hnd, harp, hempty⟩

/-! ## Section 2: Component Link field-preservation leaves -/

/-- `Link.send_to` changes at most `neighbour_hint`. -/
theorem link_send_to_only_neighbour_hint {l l' : StackDriven.LinkState}
    {req : fictionet_interface_packets.Frame U32} {st : SendTo}
    (h : Link.send_to linkMem l req = ok (st, l')) :
    l' = { l with neighbour_hint := l'.neighbour_hint } := by
  unfold Link.send_to at h
  obtain ⟨⟨s, l1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have h1 : l1 = l' := by cases s <;> exact (Library.ok_pair_inj h).2
  subst h1
  rcases LinkEffect.prepare_header_frame linkMem l l1 req s hprep with hEq | ⟨_, hrem⟩
  · subst hEq; cases l; rfl
  · exact hrem.frame

/-- `Link.wrap_resolved` preserves `LinkSettledQuietAt` unconditionally on bare
IP or IPv4 hops, and under `(Machines.callNow tick).val < U64.max - 1` on
Ethernet IPv6 hops. -/
theorem link_wrap_resolved_keeps_settled_quiet {l l' : StackDriven.LinkState} {tick : U64}
    {req : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    {out out' : Slice U8}
    (h : Link.wrap_resolved linkMem l tick req mac out = ok (l', out'))
    (hq : LinkSettledQuietAt l tick)
    (hlt : (∀ a, req.next_hop = .V6 a → (Machines.callNow tick).val < U64.max - 1)) :
    LinkSettledQuietAt l' tick := by
  cases LinkEffect.wrap_resolved_to_run linkMem h with
  | bare _ => exact hq
  | v4 _ _ _ _ => exact hq
  | v6 _ hhop hwrap _ _ =>
    unfold Link.wrapping6 at hwrap
    obtain ⟨s1, hadv, hwrap1⟩ := Library.bind_ok_inv hwrap
    have hs1Eq : s1 = l := by
      rw [LinkEffect.advance_eq] at hadv
      cases Library.ok_inj hadv
      unfold LinkEffect.advancedLink LinkEffect.advancedNow
      have hcc : Machines.callNow (Machines.callNow tick) = Machines.callNow tick :=
        Machines.callNow_callNow tick
      rw [hcc, ← hq.clock]; simp
    subst hs1Eq
    obtain ⟨_, _, hsend⟩ := Library.bind_ok_inv hwrap1
    obtain ⟨hf, hnd⟩ := link_sending6_preserves_quiet_fields hq.empty hsend
    refine ⟨hf.now.symm.trans hq.clock,
      hnd hq.ndFuture (by rw [hq.clock]; exact hlt _ hhop),
      hf.owed_len.symm.trans hq.empty, ?_⟩
    rcases hq.arpQuiet with harp | hdef
    · left; rw [← hf.now, ← hf.arp_due]; exact harp
    · right
      unfold Link.deferred_now at hdef ⊢
      rw [← hf.deferred, ← hf.now]; exact hdef


#print axioms LinkSettledQuietAt.prepare_none
#print axioms tick_lt_sub_one_of_le_max_instant_ms
#print axioms linkSettledQuietAt_of_needs_link_drain_false
#print axioms link_send_to_only_neighbour_hint
#print axioms link_wrap_resolved_keeps_settled_quiet

end StackGlue.Poll

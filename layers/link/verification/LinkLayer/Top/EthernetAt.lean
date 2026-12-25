import LinkLayer.Effect.ReceiveLimit.EgressPrepare
import LinkLayer.Effect.ReceiveLimit.EgressWant
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Lemmas.NoHangs.SettleWake
import LinkLayer.Step.Arp.Resolve4
import LinkLayer.Step.DisabledV6Eth.Output
import LinkLayer.Top.LookupOwed

/-! # A link on Ethernet in order, whatever its MTU and its receive limit

`EthernetAt`: the invariant of an Ethernet link, with IPv6 or without. From it come the facts a lookup needs:
Link's ARP timer is set to every open row (`RowsDue`), after a lookup and after a `prepare` too, and after a
`prepare` that offers no frame Link has nothing to do (`Idle`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp LinkLayerDisabledV6Eth LinkLayerWakeProgress LinkNoHangs LinkReceiveLimit

set_option autoImplicit false

namespace LinkLayerTop

variable {a b : ArrayLink} {now : U64} {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}

/-- The invariant of an Ethernet link, with IPv6 or without. -/
def EthernetAt (link : ArrayLink) : Prop :=
  (∃ c q, StateInv c (unboundedReceive link) q ∧ SolicitAtInv (unboundedReceive link)) ∨ ∃ c q, DisabledV6EthInv c (unboundedReceive link) q

/-- The link with another receive limit and other MTUs is in order. -/
theorem EthernetAt.compared (eth : EthernetAt a) : ∃ c q device link, StateInv c
    { a with receive_limit := core.num.Usize.MAX, device_mtu := device, nd := { a.nd with link_mtu := link } } q := by
  rcases eth with ⟨_, _, inv, -⟩ | ⟨_, _, inv⟩
  · exact ⟨_, _, _, _, inv⟩
  · exact ⟨_, _, _, _, inv.shadow⟩

private theorem rowsDue (inv : StateInv c a q) : RowsDue a := fun able n row open_ =>
  inv.arp_due_bound able n row open_ (inv.nb_arp_unresolved_wanted n row open_)

theorem EthernetAt.rows_due (eth : EthernetAt a) : RowsDue a := by
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  have due := rowsDue inv
  exact due

/-- What a lookup leaves. -/
structure LookedUp (a b : ArrayLink) : Prop where
  rows_due : RowsDue b
  addresses : b.addresses_len = a.addresses_len
  now : b.now = a.now
  owed : b.owed_len = a.owed_len
  due : b.due = a.due

private theorem lookedUp (inv : StateInv c a q) {address : U32} (ran : Link.resolve4 Mem a a.now address = ok b) :
    LookedUp a b := by
  obtain ⟨_, post⟩ := resolve4_spec inv address
  obtain rfl := Library.ok_inj (ran.symm.trans post.run)
  exact ⟨rowsDue post.inv, congrArg (·.addresses_len) post.frame, congrArg (·.now) post.frame,
    congrArg (·.owed_len) post.frame, congrArg (·.due) post.frame⟩

theorem EthernetAt.want (eth : EthernetAt a) (same : now.val ≤ a.now.val)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop)
    (ran : linkLayer.want a now request = ok b) : LookedUp a b := by
  have clock : advancedNow (unboundedReceive a).now now = a.now :=
    UScalar.eq_of_val_eq (by rw [advancedNow_val]; change max _ a.now.val = _; omega)
  have ran : linkLayer.want _ now request = _ := (unboundedReceive_want ran).1
  rcases eth with ⟨_, _, inv, -⟩ | ⟨_, _, inv⟩
  · rw [want_v4_eq (s := unboundedReceive a) inv.medium to_, clock] at ran
    obtain ⟨due, addresses, now, owed, next⟩ := lookedUp inv ran
    exact ⟨due, addresses, now, owed, next⟩
  · rw [want_v4_eq (s := unboundedReceive a) inv.shadow.medium to_, clock] at ran
    obtain ⟨due, addresses, now, owed, next⟩ := lookedUp inv.shadow (resolve4_withMtu 1500#u32 _ _ _ _ ran).1
    exact ⟨due, addresses, now, owed, next⟩

/-- `prepare` adds and drops no IPv4 address. -/
private theorem prepare_addresses {o} (inv : StateInv c a q) (ran : linkLayer.prepare a now = ok (o, b)) :
    b.addresses_len = a.addresses_len := by
  have arp : ∀ {at_ s next answer q}, StateInv c s q → PrepareArp Mem at_ s answer next →
      next.addresses_len = s.addresses_len := by
    intro at_ s next answer q inv tail
    cases tail with
    | quiet _ => rfl
    | request _ request =>
      obtain ⟨_, _, _, _, post⟩ := request_header_spec inv
      cases Library.ok_inj (request.symm.trans post.run)
      rw [post.frame]
  cases (prepare_effect Mem a now o b).mp ran with
  | owed settle | nd settle => exact (settle_wake inv settle).addresses
  | due settle _ _ _ _ _ due tail =>
    have kept := settle_wake inv settle
    exact (arp (with_next_due_rank kept.inv.choose_spec due).2.1 tail).trans kept.addresses
  | idle settle _ _ _ tail =>
    have kept := settle_wake inv settle
    exact (arp kept.inv.choose_spec tail).trans kept.addresses
  | held settle _ tail =>
    have kept := (settle_wake inv settle).addresses
    cases tail <;> exact kept

private theorem prepared {o} (inv : StateInv c a q) (ran : linkLayer.prepare a now = ok (o, b)) :
    RowsDue b ∧ b.addresses_len = a.addresses_len :=
  ⟨rowsDue (prepare_rank inv ran).2.1.choose_spec, prepare_addresses inv ran⟩

theorem EthernetAt.prepare {o} (eth : EthernetAt a) (ran : linkLayer.prepare a now = ok (o, b)) :
    RowsDue b ∧ b.addresses_len = a.addresses_len := by
  have ran := (unboundedReceive_prepare ran).1
  rcases eth with ⟨_, _, inv, -⟩ | ⟨_, _, inv⟩
  · obtain ⟨due, addresses⟩ := prepared inv ran
    exact ⟨due, addresses⟩
  · obtain ⟨due, addresses⟩ := prepared inv.shadow (prepare_shadow_comm inv now _ _ ran).1
    exact ⟨due, addresses⟩

/-- Link has nothing to do at its clock. -/
structure Idle (link : ArrayLink) : Prop where
  frames : link.owed_len = 0#usize
  timers : link.owed_up_len.val = 0 → link.now.val < link.arp_due.val ∧ link.now.val < link.due.val

private theorem idle (inv : StateInv c a q) (solicit : SolicitAtInv a) (ran : linkLayer.prepare a now = ok (none, b))
    (free : b.deferred ≠ .At b.now) (low : b.now.val < U64.max / 2) : Idle b := by
  obtain ⟨-, -, held | ⟨frames, timers⟩⟩ := prepare_none_read inv solicit ran
  · exact absurd (deferredAt_true.mp held) free
  · exact ⟨frames, fun none_ => (timers none_).2.2 low⟩

/-- After a `prepare` that offers no frame. -/
theorem EthernetAt.idle (eth : EthernetAt a) (ran : linkLayer.prepare a now = ok (none, b))
    (free : b.deferred ≠ .At b.now) (low : b.now.val < U64.max / 2) : Idle b := by
  have ran := (unboundedReceive_prepare ran).1
  rcases eth with ⟨_, _, inv, solicit⟩ | ⟨_, _, inv⟩
  · obtain ⟨frames, timers⟩ := LinkLayerTop.idle inv solicit ran free low
    exact ⟨frames, timers⟩
  · obtain ⟨frames, timers⟩ := LinkLayerTop.idle inv.shadow inv.solicit_inv (prepare_shadow_comm inv now _ _ ran).1 free low
    exact ⟨frames, timers⟩

end LinkLayerTop

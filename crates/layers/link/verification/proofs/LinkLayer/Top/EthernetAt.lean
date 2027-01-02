import LinkLayer.Effect.ReceiveLimit.EgressPrepare
import LinkLayer.Effect.ReceiveLimit.EgressWant
import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Lemmas.NoHangs.SettleWake
import LinkLayer.Step.Arp.Resolve4
import LinkLayer.Step.DisabledV6Eth.Output
import LinkLayer.Top.LookupOwed
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.RestsUntilReady

/-! # A link on Ethernet in order, whatever its MTU and its receive limit

`EthernetAt`: the invariant of an Ethernet link, with IPv6 or without. From it come the facts a lookup needs:
Link's ARP timer is set to every open row (`RowsDue`), after a lookup and after a `prepare` too, and after a
`prepare` that offers no frame Link has nothing to do (`Idle`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp LinkLayerDisabledV6Eth LinkLayerWakeProgress LinkNoHangs LinkReceiveLimit

set_option autoImplicit false

namespace LinkLayerTop

unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {now : U64} {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}

/-- The invariant of an Ethernet link, with IPv6 or without. -/
def EthernetAt (link : lm.State) : Prop :=
  (∃ c q, StateInv c (limited core.num.Usize.MAX link) q ∧ SolicitAtInv (limited core.num.Usize.MAX link)) ∨
    ∃ c q, DisabledV6EthInv c (limited core.num.Usize.MAX link) q

theorem EthernetAt.of_limited {limit : Usize} (eth : EthernetAt (limited limit a)) : EthernetAt a := by
  rwa [EthernetAt, limited_limited] at eth

/-- The link with another receive limit and other MTUs is in order. -/
theorem EthernetAt.compared (eth : EthernetAt a) : ∃ c q device link, StateInv c
    { a with receive_limit := core.num.Usize.MAX, device_mtu := device, nd := { a.nd with link_mtu := link } } q := by
  rw [EthernetAt, limited] at eth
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
structure LookedUp (a b : lm.State) : Prop where
  rows_due : RowsDue b
  addresses : b.addresses_len = a.addresses_len
  now : b.now = a.now
  owed : b.owed_len = a.owed_len
  due : b.due = a.due
  wanted : ∀ n ∈ b.neighbours.val, isPending n.kept → n.want = .Yes
  holds : a.unreachable_ms.val ≤ 3000 → ∀ n ∈ b.neighbours.val,
    HoldEnds b.now.val 3000 n ∧ (isPending n.kept → n.sent.val ≤ 3 ∧ (0 < n.sent.val → n.asked ≠ .Never))

private theorem lookedUp (inv : StateInv c a q) {address : U32} (ran : Link.resolve4 lm.mem a a.now address = ok b) :
    LookedUp a b := by
  obtain ⟨_, _, _, post⟩ := resolve4_spec inv address
  obtain rfl := Library.ok_inj (ran.symm.trans post.run)
  exact ⟨rowsDue post.inv, congrArg (·.addresses_len) post.frame, congrArg (·.now) post.frame,
    congrArg (·.owed_len) post.frame, congrArg (·.due) post.frame, post.inv.nb_arp_unresolved_wanted,
    fun hold n member =>
      have hold := (congrArg (·.unreachable_ms.val) post.frame).trans_le hold
      ⟨(post.inv.nb_hold_ends n member).imp (·.trans (Nat.add_le_add_left hold _)) fun ends open_ some_ last asked =>
        (ends open_ some_ last asked).trans (Nat.add_le_add_left hold _), fun open_ =>
        (post.inv.nb_arp_attempts n member open_).imp_right fun history some_ never => by
          obtain ⟨_, asked⟩ := (history some_).2
          exact nomatch never.symm.trans asked.asked⟩⟩

theorem EthernetAt.want (eth : EthernetAt a) (same : now.val ≤ a.now.val)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop)
    (ran : lm.layer.want a now request = ok b) : LookedUp a b := by
  have clock : advancedNow (limited core.num.Usize.MAX a).now now = a.now :=
    UScalar.eq_of_val_eq (by rw [advancedNow_val]; change max _ a.now.val = _; omega)
  have ran : lm.layer.want _ now request = _ := (unlimited_want ran).1
  rw [EthernetAt, limited] at eth
  rcases eth with ⟨_, _, inv, -⟩ | ⟨_, _, inv⟩
  · rw [want_v4_eq (s := limited core.num.Usize.MAX a) inv.medium to_, clock] at ran
    obtain ⟨due, addresses, now, owed, next, wanted, ready⟩ := lookedUp inv ran
    exact ⟨due, addresses, now, owed, next, wanted, ready⟩
  · rw [want_v4_eq (s := limited core.num.Usize.MAX a) inv.shadow.medium to_, clock] at ran
    obtain ⟨due, addresses, now, owed, next, wanted, ready⟩ := lookedUp inv.shadow (resolve4_withMtu 1500#u32 _ _ _ _ ran).1
    exact ⟨due, addresses, now, owed, next, wanted, ready⟩

private theorem prepared {o} (inv : StateInv c a q) (ran : lm.layer.prepare a now = ok (o, b)) : RowsDue b :=
  rowsDue (prepare_rank inv ran).2.1.choose_spec

theorem EthernetAt.prepare {o} (eth : EthernetAt a) (ran : lm.layer.prepare a now = ok (o, b)) : RowsDue b := by
  have ran := (unlimited_prepare ran).1
  rw [EthernetAt, limited] at eth
  rcases eth with ⟨_, _, inv, -⟩ | ⟨_, _, inv⟩
  · have due := prepared inv ran
    exact due
  · have due := prepared inv.shadow (prepare_shadow_comm inv now _ _ ran).1
    exact due

/-- Link has nothing to do at its clock. -/
structure Idle (link : lm.State) : Prop where
  frames : link.owed_len = 0#usize
  timers : link.owed_up_len.val = 0 → link.now.val < link.arp_due.val ∧ link.now.val < link.due.val

private theorem idle (inv : StateInv c a q) (solicit : SolicitAtInv a) (ran : lm.layer.prepare a now = ok (none, b))
    (free : b.deferred ≠ .At b.now) (low : b.now.val < U64.max / 2) : Idle b := by
  obtain ⟨-, -, held | ⟨frames, timers⟩⟩ := prepare_none_read inv solicit ran
  · exact absurd (deferredAt_true.mp held) free
  · exact ⟨frames, fun none_ => (timers none_).2.2 low⟩

/-- After a `prepare` that offers no frame. -/
theorem EthernetAt.idle (eth : EthernetAt a) (ran : lm.layer.prepare a now = ok (none, b))
    (free : b.deferred ≠ .At b.now) (low : b.now.val < U64.max / 2) : Idle b := by
  have ran := (unlimited_prepare ran).1
  rw [EthernetAt, limited] at eth
  rcases eth with ⟨_, _, inv, solicit⟩ | ⟨_, _, inv⟩
  · obtain ⟨frames, timers⟩ := LinkLayerTop.idle inv solicit ran free low
    exact ⟨frames, timers⟩
  · obtain ⟨frames, timers⟩ := LinkLayerTop.idle inv.shadow inv.solicit_inv (prepare_shadow_comm inv now _ _ ran).1 free low
    exact ⟨frames, timers⟩

end LinkLayerTop

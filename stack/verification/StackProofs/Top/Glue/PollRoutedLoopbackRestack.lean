import StackProofs.Top.Glue.PollPublicRoutedNonemptyExampleSetup

/-! # Routed bare-IP loopback: configure again on the configured stack

`Stack.configure` on the configured routed loopback stack: `configure_loop0`
withdraws the one link address `192.0.2.1` (`Link.withdraw4`: the address
slot is zeroed, the count drops to zero and the ARP deadline goes back to
`u64::MAX`), and the rest of the configure runs as on the fresh stack, with the
new routes. The returned stack keeps the link apart from its address array,
the clock, the reassembly state and the IP clock, and advances the IPv6 change
count by one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- Withdrawing the only link IPv4 address empties the address list and
leaves the ARP deadline at `u64::MAX`. -/
theorem routed_withdraw_only (L : LinkLayerState.ArrayLink) (held : U32)
    (one : L.addresses_len = 1#usize) (head : L.addresses.val[0]? = some held) :
    ∃ places, fictionet_layer_link.Link.address4 linkMem L (.Withdraw held) =
      ok { L with addresses := places, addresses_len := 0#usize, arp_due := core.num.U64.MAX } := by
  obtain ⟨idx, place⟩ := LinkLayerArp.place4_spec L held (by rw [one]; decide)
  have idxZero : idx = 0#usize := by
    apply UScalar.eq_of_val_eq
    have le := place.le
    rw [one] at le
    change idx.val ≤ 1 at le
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · change idx.val = 0; omega
    · exact absurd head (place.before 0 (by rw [eq]; decide))
  subst idxZero
  have notLast : ¬ ((0#usize : Usize) = L.addresses_len) := by rw [one]; decide
  have writable : linkMem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut L.addresses =
      ok (L.addresses.to_slice, LinkLayerState.arrayMutBack L.addresses) := rfl
  have loop : fictionet_layer_link.Link.withdraw4_loop L.addresses_len 0#usize L.addresses.to_slice =
      ok L.addresses.to_slice := by
    rw [fictionet_layer_link.Link.withdraw4_loop.eq_1, one]
    rw [StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok]
    simp
  have less : L.addresses_len - 1#usize = ok 0#usize := by
    rw [one]
    obtain ⟨d, run, val⟩ := Library.ok_of_spec (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by decide))
    rw [run]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [val.1]; rfl)
  have inside : (0#usize : Usize).val < L.addresses.to_slice.length := by
    rw [Slice.length, Array.val_to_slice, L.addresses.property]
    decide
  obtain ⟨next, write, _⟩ := Library.ok_of_spec (Slice.update_spec L.addresses.to_slice 0#usize 0#u32 inside)
  let places := LinkLayerState.arrayMutBack L.addresses next
  obtain ⟨due, dueCall, dueMax, _⟩ := LinkLayerArp.next_arp_spec
    { L with addresses := places, addresses_len := 0#usize }
  have exactDue : due = core.num.U64.MAX := by
    apply UScalar.eq_of_val_eq
    rw [LinkLayerState.u64_max_val]
    exact dueMax rfl
  refine ⟨places, ?_⟩
  unfold fictionet_layer_link.Link.address4 fictionet_layer_link.Link.withdraw4
  apply thenOk place.run
  simp only [notLast, ↓reduceIte]
  apply thenOk writable
  apply thenOk loop
  apply thenOk less
  apply thenOk write
  apply thenOk dueCall
  rw [exactDue]

/-- `configure_loop0` on a link holding one IPv4 address withdraws it. -/
theorem routed_configure_loop0_one (L : LinkLayerState.ArrayLink) (held : U32)
    (one : L.addresses_len = 1#usize) (head : L.addresses.val[0]? = some held) :
    ∃ places, Stack.configure_loop0 L = ok
      (L.medium, L.receive_limit, L.device_mtu, L.address, places,
       0#usize, L.ipv4_broadcasts, L.broadcasts_capacity, L.broadcasts_len,
       L.neighbours, L.neighbours_used, L.neighbour_hint, L.keep_ms,
       L.unreachable_ms, L.resolution_serial, L.nd, L.owed, L.owed_start,
       L.owed_len, L.owed_up, L.owed_up_start, L.owed_up_len,
       L.upward_notices, L.now, L.due, core.num.U64.MAX, L.deferred,
       L.last_deferral, L.prior_deferral) := by
  obtain ⟨places, withdraw⟩ := routed_withdraw_only L held one head
  refine ⟨places, ?_⟩
  have get : Array.index_usize L.addresses 0#usize = ok held := by
    have size : 0 < L.addresses.val.length := by rw [L.addresses.property]; decide
    obtain ⟨v, run, read⟩ := Library.ok_of_spec
      (Array.index_usize_spec L.addresses 0#usize (by rw [Std.Array.length, L.addresses.property]; decide))
    have same : v = held := by
      have at0 : L.addresses.val[0]? = some v := by
        rw [List.getElem?_eq_getElem size]; exact congrArg some read.symm
      rw [head] at at0
      exact (Option.some_injective _ at0).symm
    rw [run, same]
  rw [StackEffect.configure_loop0_eq]
  simp only [one, show (1#usize : Usize) > 0#usize by decide, ↓reduceIte]
  apply thenOk get
  apply thenOk withdraw
  rw [StackEffect.configure_loop0_eq]
  simp

private theorem link_frame (L : LinkLayerState.ArrayLink) (places linkPlaces : Array U32 4#usize)
    (one : L.addresses_len = 1#usize) (arp : L.arp_due = core.num.U64.MAX) :
    ({ ({ L with addresses := places, addresses_len := 0#usize, arp_due := core.num.U64.MAX } :
        LinkLayerState.ArrayLink) with
      addresses := linkPlaces, addresses_len := 1#usize, arp_due := core.num.U64.MAX } :
        LinkLayerState.ArrayLink) = { L with addresses := linkPlaces } := by
  obtain ⟨⟩ := L
  simp only at one arp
  subst one arp
  rfl

/-- The routed configure run again on a configured routed loopback stack, with
two new rows: the configured readbacks for the new rows, the readbacks a
further configure reads, and the parts it keeps. -/
theorem routed_loopback_restack (r0 r1 r0' r1' : routes.Route4) (s : Stack R0 MB0)
    (ready : RoutedLoopbackReady r0 r1 s) (restack : RoutedRestackReady s) :
    ∃ next linkPlaces, Stack.configure s (routedLoopbackAddressing r0' r1').v4
      (routedLoopbackAddressing r0' r1').n4 (routedLoopbackAddressing r0' r1').v6
      (routedLoopbackAddressing r0' r1').n6 (routedLoopbackAddressing r0' r1').routing = ok (true, next) ∧
      RoutedLoopbackReady r0' r1' next ∧ RoutedRestackReady next ∧
      next.link = { s.link with addresses := linkPlaces } ∧
      next.last_now = s.last_now ∧ next.ip.reasm = s.ip.reasm ∧ next.ip.host.now = s.ip.host.now ∧
      next.ip.host.payload_max = (1480#u32, 1460#u32) ∧
      next.ip.host.six.changes = core.num.U64.wrapping_add s.ip.host.six.changes 1#u64 := by
  obtain ⟨places, loop0⟩ := routed_configure_loop0_one s.link _ restack.linkCount restack.linkHead
  let link0 : LinkLayerState.ArrayLink :=
    { s.link with addresses := places, addresses_len := 0#usize, arp_due := core.num.U64.MAX }
  have input : RoutedConfigureInput s link0 := {
    loop0 := loop0
    medium := ready.medium
    deviceMtu := restack.deviceMtu
    noNotices := ready.noNotices
    linkOwed := ready.linkOwed
    receiveLimit := ready.receiveLimit
    linkClock := ready.linkClock
    ipClock := ready.ipClock
    idleLink := restack.linkIdle
    linkEmpty := rfl
    noBroadcasts := restack.noBroadcasts
    neighbours := restack.neighbours
    neighboursUsed := restack.neighboursUsed
    ndEmpty := restack.ndEmpty
    turn := ready.turn
    identRetry := ready.identRetry
    reassembly := ready.reassembly
    resolution := ready.resolution
    noPmtu4 := ready.noPmtu4
    noRedirect := ready.noRedirect
    noPmtu6 := ready.noPmtu6
    clockBound := ready.clockBound
    host6Empty := ready.v6Len
    addressLimit := restack.addressLimit
    routeLimit := restack.routeLimit
    config := by rw [ready.config]
    linkMtu6 := restack.linkMtu6
    icmpEmpty := ready.icmpEmpty
    sixEmpty := restack.sixEmpty
    sixGateway := restack.sixGateway
    sixRouter := restack.sixRouter }
  obtain ⟨next, linkPlaces, run, ready', restack', frameLink, frameNow, frameReasm, frameIpNow, framePayload,
    frameChanges⟩ := routed_loopback_stack_configure_from r0' r1' s link0 input
  refine ⟨next, linkPlaces, run, ready', restack', ?_, frameNow, frameReasm, frameIpNow, framePayload,
    frameChanges⟩
  rw [frameLink]
  exact link_frame s.link places linkPlaces restack.linkCount restack.arpDue

#print axioms routed_loopback_restack

end StackGlue.Poll

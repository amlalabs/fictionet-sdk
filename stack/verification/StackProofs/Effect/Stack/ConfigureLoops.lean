import FictionetStack.Groups.Stack_configure_loop0
import FictionetStack.Groups.link_layer
import StackProofs.Effect.Tx.Memory
import Library

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack fictionet_layer_ip fictionet_layer_link
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- The link as the stack holds it. -/
private abbrev StackLink :=
  Link memory.Arrays (Array U32 4#usize) (Array Neighbour 8#usize) (Array nd.Own 4#usize) (Array nd.Neighbour6 8#usize)
    (Array nd.Router6 2#usize) (Array nd.Dest6 8#usize) (Array Owed 8#usize) (Array OwedUp 32#usize)

/-- IP's host as the stack holds it. -/
private abbrev StackHost (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
    (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize)
    (Array U8 MB) (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

theorem configure_loop0_eq
  (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize) (len4 : Std.Usize)
  (link : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
  Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
  fictionet_layer_link.nd.Own 4#usize) (Array
  fictionet_layer_link.nd.Neighbour6 8#usize) (Array
  fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6
  8#usize) (Array fictionet_layer_link.Owed 8#usize) (Array
  fictionet_layer_link.OwedUp 32#usize)) («at» : Std.Usize) :
    Stack.configure_loop0 addrs4 len4 link «at» = (do
  if «at» < link.addresses_len
  then
    let held ← Array.index_usize link.addresses «at»
    let b ← contains_addr4 addrs4 len4 held
    if b
    then
      let at1 ← «at» + 1#usize
      Stack.configure_loop0 addrs4 len4 link at1
    else
    let link1 ←
      fictionet_layer_link.Link.address4
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        link (fictionet_interface_packets.Address4Request.Withdraw held)
    Stack.configure_loop0 addrs4 len4 link1 «at»
  else
    ok (link.medium, link.receive_limit, link.device_mtu, link.address,
      link.addresses, link.addresses_len, link.ipv4_broadcasts,
      link.broadcasts_capacity, link.broadcasts_len, link.neighbours,
      link.neighbours_used, link.neighbour_hint, link.keep_ms,
      link.unreachable_ms, link.resolution_serial, link.nd, link.owed, link.owed_start, link.owed_len,
      link.owed_up, link.owed_up_start, link.owed_up_len, link.upward_notices,
      link.now, link.due, link.arp_due, link.deferred, link.last_deferral,
      link.prior_deferral)
  ) := by
  exact Stack.configure_loop0.eq_def addrs4 len4 link «at»

/-- The broadcast of a network IP took an address of is noted after the `count` noted before. A network of one or
two addresses has none, and there is room for four. -/
def noteBroadcast (cidr : Cidr4) (added : Bool) (rows : Array U32 4#usize) (count : Usize) :
    Result (Array U32 4#usize × Usize) :=
  if added = true ∧ cidr.prefix < 31#u8 ∧ count < 4#usize then do
    let mask ← mask4 cidr.prefix
    let rows1 ← Array.update rows count (cidr.address ||| ~~~mask)
    let count1 ← count + 1#usize
    ok (rows1, count1)
  else ok (rows, count)

/-- One round of the loop over the IPv4 addresses: IP is given the address at `i`, its broadcast is noted, and Link
is asked for it, unless the list names it before or it is one of the first `kept` Link holds. -/
theorem configure_loop1_eq (addrs4 : Array Cidr4 8#usize) (len4 : Usize) (host : StackHost R MB) (link : StackLink)
    (kept : Usize) (rows : Array U32 4#usize) (count i : Usize) :
    Stack.configure_loop1 addrs4 len4 host link kept rows count i =
      if i < len4 then do
        let cidr ← Array.index_usize addrs4 i
        let (added, host1) ← Host.add4 (ipMem R MB) host cidr
        let (rows1, count1) ← noteBroadcast cidr added rows count
        let named ← contains_addr4 addrs4 i cidr.address
        let place ← Link.place4 linkMem link cidr.address
        let link1 ← if named = false ∧ kept ≤ place then Link.address4 linkMem link (.Install cidr.address) else ok link
        let next ← i + 1#usize
        Stack.configure_loop1 addrs4 len4 host1 link1 kept rows1 count1 next
      else ok (host, link, rows, count) := by
  rw [Stack.configure_loop1.eq_def]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  refine congrArg _ (funext fun cidr => congrArg _ (funext fun ⟨added, host1⟩ => ?_))
  have room : Slice.len rows.to_slice = 4#usize := UScalar.eq_of_val_eq (by simp)
  simp only [noteBroadcast, room, lift, Std.bind_ok, uncurry_apply_pair, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true, ge_iff_le]
  cases added <;> by_cases wide : cidr.prefix < 31#u8 <;> by_cases less : count < 4#usize <;>
    simp [wide, less, Std.bind_assoc]

/-- The run of the loop over the IPv4 addresses from place `i`: what it starts from, then what it leaves. -/
inductive ConfigureAdds4 (addrs4 : Array Cidr4 8#usize) (len4 kept : Usize) :
    StackHost R MB → StackLink → Array U32 4#usize → Usize → Usize →
      StackHost R MB → StackLink → Array U32 4#usize → Usize → Prop
  | done {host : StackHost R MB} {link : StackLink} {rows : Array U32 4#usize} {count i : Usize} (last : ¬ i < len4) :
      ConfigureAdds4 addrs4 len4 kept host link rows count i host link rows count
  | round {host host' : StackHost R MB} {link link1 link' : StackLink} {rows rows1 rows' : Array U32 4#usize}
      {count count1 count' place : Usize} {added named : Bool} {i next : Usize} (cidr : Cidr4) (host1 : StackHost R MB)
      (more : i < len4) (read : Array.index_usize addrs4 i = ok cidr)
      (add : Host.add4 (ipMem R MB) host cidr = ok (added, host1))
      (note : noteBroadcast cidr added rows count = ok (rows1, count1))
      (scan : contains_addr4 addrs4 i cidr.address = ok named)
      (found : Link.place4 linkMem link cidr.address = ok place)
      (call : (if named = false ∧ kept ≤ place then Link.address4 linkMem link (.Install cidr.address) else ok link) =
        ok link1)
      (step : i + 1#usize = ok next)
      (rest : ConfigureAdds4 addrs4 len4 kept host1 link1 rows1 count1 next host' link' rows' count') :
      ConfigureAdds4 addrs4 len4 kept host link rows count i host' link' rows' count'

/-- The loop over the IPv4 addresses returns exactly what its rounds leave. -/
theorem configure_loop1_rounds {addrs4 : Array Cidr4 8#usize} {len4 kept : Usize} {host host' : StackHost R MB}
    {link link' : StackLink} {rows rows' : Array U32 4#usize} {count count' i : Usize} :
    Stack.configure_loop1 addrs4 len4 host link kept rows count i = ok (host', link', rows', count') ↔
      ConfigureAdds4 addrs4 len4 kept host link rows count i host' link' rows' count' := by
  constructor
  · intro run
    generalize left : len4.val - i.val = n
    induction n using Nat.strong_induction_on generalizing host link rows count i with
    | _ n ih =>
    rw [configure_loop1_eq] at run
    by_cases more : i < len4
    · rw [ite_eq_left more] at run
      obtain ⟨cidr, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨added, host1⟩, add, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨rows1, count1⟩, note, run⟩ := Library.bind_ok_inv run
      obtain ⟨named, scan, run⟩ := Library.bind_ok_inv run
      obtain ⟨place, found, run⟩ := Library.bind_ok_inv run
      obtain ⟨link1, call, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, step, run⟩ := Library.bind_ok_inv run
      have closer : len4.val - next.val < n := by
        have : i.val < len4.val := more
        rw [Library.add_val step]
        change len4.val - (i.val + 1) < n
        omega
      exact .round cidr host1 more read add note scan found call step (ih _ closer run rfl)
    · rw [ite_eq_right more] at run
      cases Library.ok_inj run
      exact .done more
  · intro rounds
    induction rounds with
    | done last => rw [configure_loop1_eq, ite_eq_right last]
    | round _ _ more read add note scan found call step _ ih =>
      rw [configure_loop1_eq, ite_eq_left more, read, Std.bind_ok, add, Std.bind_ok]
      simp only [note, scan, found, call, step, ih, Std.bind_ok, uncurry_apply_pair]

theorem configure_loop2_eq
  (addrs6 : Array fictionet_layer_ip.Cidr6 8#usize) (now : Std.U64)
  (len6 : Std.Usize)
  (link : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
  Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
  fictionet_layer_link.nd.Own 4#usize) (Array
  fictionet_layer_link.nd.Neighbour6 8#usize) (Array
  fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6
  8#usize) (Array fictionet_layer_link.Owed 8#usize) (Array
  fictionet_layer_link.OwedUp 32#usize)) («at» : Std.Usize) :
    Stack.configure_loop2 addrs6 now len6 link «at» = (do
  if «at» < link.nd.own_len
  then
    let o ← Array.index_usize link.nd.own «at»
    let b ← contains_addr6 addrs6 len6 o.address
    if b
    then
      let at1 ← «at» + 1#usize
      Stack.configure_loop2 addrs6 now len6 link at1
    else
      let link1 ←
        fictionet_layer_link.discovery.Link.request
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          link now (fictionet_interface_packets.AddressRequest.Withdraw
          o.address)
      Stack.configure_loop2 addrs6 now len6 link1 «at»
  else
    ok (link.medium, link.receive_limit, link.device_mtu, link.address,
      link.addresses, link.addresses_len, link.ipv4_broadcasts,
      link.broadcasts_capacity, link.broadcasts_len, link.neighbours,
      link.neighbours_used, link.neighbour_hint, link.keep_ms,
      link.unreachable_ms, link.resolution_serial, link.nd.own,
      link.nd.own_len, link.nd.cache, link.nd.routers,
      link.nd.base_reachable_ms, link.nd.reachable_ms, link.nd.retrans_ms,
      link.nd.cur_hop_limit, link.nd.link_mtu, link.nd.dad_transmits,
      link.nd.solicitations, link.nd.solicit_at, link.nd.random,
      link.nd.nonces, link.nd.generation, link.nd.router_told,
      link.nd.router_next, link.nd.dests, link.nd.enabled, link.nd.enabled_at,
      link.nd.rs_delay, link.nd.last_rs, link.nd.ns_unheld, link.nd.dest_next,
      link.owed, link.owed_start, link.owed_len, link.owed_up,
      link.owed_up_start, link.owed_up_len, link.upward_notices, link.now,
      link.due, link.arp_due, link.deferred, link.last_deferral,
      link.prior_deferral)
  ) := by
  exact Stack.configure_loop2.eq_def addrs6 now len6 link «at»

theorem configure_loop3_eq
  (addrs6 : Array fictionet_layer_ip.Cidr6 8#usize) (now : Std.U64)
  (len6 : Std.Usize)
  (link : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
  Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
  fictionet_layer_link.nd.Own 4#usize) (Array
  fictionet_layer_link.nd.Neighbour6 8#usize) (Array
  fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6
  8#usize) (Array fictionet_layer_link.Owed 8#usize) (Array
  fictionet_layer_link.OwedUp 32#usize)) (j : Std.Usize) :
    Stack.configure_loop3 addrs6 now len6 link j = (do
  if j < len6
  then
    let c ← Array.index_usize addrs6 j
    let i ←
      fictionet_layer_link.nd.Nd.own_place
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        link.nd c.address
    let link1 ←
      if i = link.nd.own_len
      then
        fictionet_layer_link.discovery.Link.request
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          link now (fictionet_interface_packets.AddressRequest.Install
          c.address false none none)
      else ok link
    let j1 ← j + 1#usize
    Stack.configure_loop3 addrs6 now len6 link1 j1
  else ok link
  ) := by
  exact Stack.configure_loop3.eq_def addrs6 now len6 link j

end StackEffect

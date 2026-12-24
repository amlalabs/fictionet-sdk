import FictionetStack.Groups.Stack_configure_loop0
import FictionetStack.Groups.link_layer

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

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

theorem configure_loop1_eq
  (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize) (len4 : Std.Usize)
  (host : fictionet_layer_ip.Host (IpArena R MB) (Array fictionet_layer_ip.Cidr4
  4#usize) (Array fictionet_layer_ip.Cidr6 4#usize) (Array
  fictionet_layer_ip.routes.Route4 8#usize) (Array
  fictionet_layer_ip.routes.Route6 8#usize) (Array
  fictionet_layer_ip.reasm.Slot 4#usize) (Array Std.U8 R) (Array
  fictionet_layer_ip.icmp.Message 4#usize) (Array Std.U8 MB) (Array
  fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6
  61#usize))
  (link : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array
  Std.U32 4#usize) (Array fictionet_layer_link.Neighbour 8#usize) (Array
  fictionet_layer_link.nd.Own 4#usize) (Array
  fictionet_layer_link.nd.Neighbour6 8#usize) (Array
  fictionet_layer_link.nd.Router6 2#usize) (Array fictionet_layer_link.nd.Dest6
  8#usize) (Array fictionet_layer_link.Owed 8#usize) (Array
  fictionet_layer_link.OwedUp 32#usize)) (broadcasts : Array Std.U32 4#usize)
  (broadcast_count : Std.Usize) (i : Std.Usize) :
    Stack.configure_loop1 addrs4 len4 host link broadcasts broadcast_count i = (do
  if i < len4
  then
    let cidr ← Array.index_usize addrs4 i
    let (added, host1) ←
      fictionet_layer_ip.Host.add4
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
        R MB) host cidr
    let (host2, broadcasts1, broadcast_count1, cidr1) ←
      if added
      then
        do
        let (h, a, i1) ←
          if cidr.prefix < 31#u8
          then
            do
            let s ← lift (Array.to_slice broadcasts)
            let i2 := Slice.len s
            let (a1, i3) ←
              if broadcast_count < i2
              then
                do
                let i4 ← fictionet_layer_ip.mask4 cidr.prefix
                let i5 ← lift (~~~ i4)
                let i6 ← lift (cidr.address ||| i5)
                let a2 ← Array.update broadcasts broadcast_count i6
                let broadcast_count2 ← broadcast_count + 1#usize
                ok (a2, broadcast_count2)
              else ok (broadcasts, broadcast_count)
            ok (host1, a1, i3)
          else ok (host1, broadcasts, broadcast_count)
        ok (h, a, i1, cidr)
      else ok (host1, broadcasts, broadcast_count, cidr)
    let b ← contains_addr4 addrs4 i cidr1.address
    let link1 ←
      if b
      then ok link
      else
        fictionet_layer_link.Link.address4
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          link (fictionet_interface_packets.Address4Request.Install
          cidr1.address)
    let i1 ← i + 1#usize
    Stack.configure_loop1 addrs4 len4 host2 link1 broadcasts1 broadcast_count1
      i1
  else ok (host, link, broadcasts, broadcast_count)
  ) := by
  exact Stack.configure_loop1.eq_def addrs4 len4 host link broadcasts broadcast_count i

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

import FictionetStack.Groups.Stack_configure_loop0
import FictionetStack.Groups.link_layer

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem configure_eq
  (self : Stack R MB) (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize)
  (addrs4_len : Std.Usize) (addrs6 : Array fictionet_layer_ip.Cidr6 8#usize)
  (addrs6_len : Std.Usize) (routing : fictionet_layer_ip.given.Routing) :
    Stack.configure self addrs4 addrs4_len addrs6 addrs6_len routing = (do
  let len4 ← address_count addrs4_len
  let len6 ← address_count addrs6_len
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice fictionet_layer_ip.Cidr4))
      addrs4 { «end» := len4 }
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice fictionet_layer_ip.Cidr6))
      addrs6 { «end» := len6 }
  let b ←
    fictionet_layer_ip.Ip.addrs_valid
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
      R MB) s s1
  if b
  then
    let (redirect, host) ←
      fictionet_layer_ip.Host.take_redirect4
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
        R MB) self.ip.host self.last_now
    let (m, i, i1, a, a1, i2, a2, i3, i4, a3, i5, nh, i6, i7, i8, n, a4, i9,
      i10, a5, i11, i12, i13, i14, i15, i16, w, w1, w2) ←
      Stack.configure_loop0 self.link
    let broadcasts := Array.repeat 4#usize 0#u32
    let (host1, link, broadcasts1, broadcast_count) ←
      Stack.configure_loop1 addrs4 len4 { host with v4_len := 0#usize }
        {
          medium := m,
          receive_limit := i,
          device_mtu := i1,
          address := a,
          addresses := a1,
          addresses_len := i2,
          ipv4_broadcasts := a2,
          broadcasts_capacity := i3,
          broadcasts_len := i4,
          neighbours := a3,
          neighbours_used := i5,
          neighbour_hint := nh,
          keep_ms := i6,
          unreachable_ms := i7,
          resolution_serial := i8,
          nd := n,
          owed := a4,
          owed_start := i9,
          owed_len := i10,
          owed_up := a5,
          owed_up_start := i11,
          owed_up_len := i12,
          upward_notices := i13,
          now := i14,
          due := i15,
          arp_due := i16,
          deferred := w,
          last_deferral := w1,
          prior_deferral := w2
        } broadcasts 0#usize 0#usize
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) broadcasts1
        { «end» := broadcast_count }
    let link1 ←
      fictionet_layer_link.Link.set_ipv4_broadcasts
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        link s2
    let (m1, i17, i18, a6, a7, i19, a8, i20, i21, a9, i22, nh1, i23, i24, i25,
      a10, i26, a11, a12, i27, i28, i29, i30, i31, i32, i33, i34, s3, s4, i35,
      i36, i37, a13, e, i38, i39, w3, w4, i40, a14, i41, i42, a15, i43, i44,
      i45, i46, i47, i48, w5, w6, w7) ←
      Stack.configure_loop2 addrs6 self.last_now len6 link1 0#usize
    let link2 ←
      Stack.configure_loop3 addrs6 self.last_now len6
        {
          medium := m1,
          receive_limit := i17,
          device_mtu := i18,
          address := a6,
          addresses := a7,
          addresses_len := i19,
          ipv4_broadcasts := a8,
          broadcasts_capacity := i20,
          broadcasts_len := i21,
          neighbours := a9,
          neighbours_used := i22,
          neighbour_hint := nh1,
          keep_ms := i23,
          unreachable_ms := i24,
          resolution_serial := i25,
          nd :=
            {
              own := a10,
              own_len := i26,
              cache := a11,
              routers := a12,
              base_reachable_ms := i27,
              reachable_ms := i28,
              retrans_ms := i29,
              cur_hop_limit := i30,
              link_mtu := i31,
              dad_transmits := i32,
              solicitations := i33,
              solicit_at := i34,
              random := s3,
              nonces := s4,
              generation := i35,
              router_told := i36,
              router_next := i37,
              dests := a13,
              enabled := e,
              enabled_at := i38,
              rs_delay := i39,
              last_rs := w3,
              ns_unheld := w4,
              dest_next := i40
            },
          owed := a14,
          owed_start := i41,
          owed_len := i42,
          owed_up := a15,
          owed_up_start := i43,
          owed_up_len := i44,
          upward_notices := i45,
          now := i46,
          due := i47,
          arp_due := i48,
          deferred := w5,
          last_deferral := w6,
          prior_deferral := w7
        } 0#usize
    let host2 ←
      install_routes
        {
          host1
            with
            config := { host1.config with gateway4 := routing.gateway4 }
        } routing
    let i49 ←
      fictionet_layer_ip.Ip.configured
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
        R MB) { self.ip with host := host2 }
    let h ←
      fictionet_layer_ip.Host.keep_redirect4
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
        R MB) i49.host self.last_now redirect
    let h1 ←
      fictionet_layer_ip.Host.revalidate_owed
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
        R MB) h self.last_now fictionet_layer_ip.reasm.Version.V4
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice
        fictionet_layer_ip.Cidr6)) addrs6 { «end» := len6 }
    let i50 ←
      fictionet_layer_ip.Ip.configure6
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
        R MB) { i49 with host := h1 } self.last_now s5 routing.gateway6
    let self1 ← Stack.copied { self with link := link2, ip := i50 }
    let self2 ← Stack.sync_link_due self1
    ok (true, self2)
  else ok (false, self)
  ) := by
  rfl

end StackEffect

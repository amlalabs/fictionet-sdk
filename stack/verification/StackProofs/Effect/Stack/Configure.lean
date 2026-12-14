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
  (addrs6_len : Std.Usize) (routing : Routing) :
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
    let (m, i, i1, a, a1, i2, a2, i3, i4, a3, i5, nh, i6, i7, serial, n, a4, i8, i9,
      a5, i10, i11, i12, i13, i14, i15, w, w1, w2) ←
      Stack.configure_loop0 self.link
    let broadcasts := Array.repeat 4#usize 0#u32
    let (host, link, broadcasts1, broadcast_count) ←
      Stack.configure_loop1 addrs4 len4 { self.ip.host with v4_len := 0#usize }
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
          resolution_serial := serial,
          nd := n,
          owed := a4,
          owed_start := i8,
          owed_len := i9,
          owed_up := a5,
          owed_up_start := i10,
          owed_up_len := i11,
          upward_notices := i12,
          now := i13,
          due := i14,
          arp_due := i15,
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
    let link2 ← Stack.configure_loop2 addrs6 self.last_now len6 link1 0#usize
    let (m1, i16, i17, a6, a7, i18, a8, i19, i20, a9, i21, nh1, i22, i23, serial1, a10,
      i24, a11, a12, i25, i26, i27, i28, i29, i30, i31, i32, s3, s4, i33, i34,
      i35, a13, e, i36, i37, w3, w4, i38, a14, i39, i40, a15, i41, i42, i43,
      i44, i45, i46, w5, w6, w7) ←
      Stack.configure_loop3 addrs6 self.last_now len6 link2 0#usize
    let host1 ←
      install_routes
        { host with config := { host.config with gateway4 := routing.gateway4 }
        } routing
    let i47 ←
      fictionet_layer_ip.Ip.configured
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
        R MB) { self.ip with host := host1 }
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice
        fictionet_layer_ip.Cidr6)) addrs6 { «end» := len6 }
    let i48 ←
      fictionet_layer_ip.Ip.configure6
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661
        R MB) i47 self.last_now s5 routing.gateway6
    let self1 ←
      Stack.copied
        {
          self
            with
            link :=
              {
                medium := m1,
                receive_limit := i16,
                device_mtu := i17,
                address := a6,
                addresses := a7,
                addresses_len := i18,
                ipv4_broadcasts := a8,
                broadcasts_capacity := i19,
                broadcasts_len := i20,
                neighbours := a9,
                neighbours_used := i21,
                neighbour_hint := nh1,
                keep_ms := i22,
                unreachable_ms := i23,
                resolution_serial := serial1,
                nd :=
                  {
                    own := a10,
                    own_len := i24,
                    cache := a11,
                    routers := a12,
                    base_reachable_ms := i25,
                    reachable_ms := i26,
                    retrans_ms := i27,
                    cur_hop_limit := i28,
                    link_mtu := i29,
                    dad_transmits := i30,
                    solicitations := i31,
                    solicit_at := i32,
                    random := s3,
                    nonces := s4,
                    generation := i33,
                    router_told := i34,
                    router_next := i35,
                    dests := a13,
                    enabled := e,
                    enabled_at := i36,
                    rs_delay := i37,
                    last_rs := w3,
                    ns_unheld := w4,
                    dest_next := i38
                  },
                owed := a14,
                owed_start := i39,
                owed_len := i40,
                owed_up := a15,
                owed_up_start := i41,
                owed_up_len := i42,
                upward_notices := i43,
                now := i44,
                due := i45,
                arp_due := i46,
                deferred := w5,
                last_deferral := w6,
                prior_deferral := w7
              },
            ip := i48
        }
    let self2 ← Stack.sync_link_due self1
    ok (true, self2)
  else ok (false, self)
  ) := by
  rfl

end StackEffect

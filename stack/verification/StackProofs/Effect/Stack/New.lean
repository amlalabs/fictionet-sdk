import FictionetStack.Groups.Stack_configure_loop0

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem new_eq
  (R MB : Usize)
  (medium : fictionet_layer_link.Medium) (address : Array Std.U8 6#usize)
  (mtu : Std.Usize) (sources : fictionet_layer_link.Sources)
  (initial_now_ms : Std.U64) :
    Stack.new R MB medium address mtu sources initial_now_ms = (
  do
    let i ← fictionet_layer_link.MAX_DEVICE_MTU
    let i1 ← lift (UScalar.cast .Usize i)
    if mtu > i1
    then ok none
    else
      let i2 ← lift (UScalar.cast .U32 mtu)
      let o ← link_layer medium address i2 sources
      match o with
      | none => ok none
      | some link =>
        let o1 ← ip_layer R MB mtu
        match o1 with
        | none => ok none
        | some ip =>
          let a := Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6
          let link1 ←
            fictionet_layer_link.Link.advance
              fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
              link initial_now_ms
          let a1 := Array.repeat 8#usize fictionet_layer_ip.NO_CIDR4
          let a2 := Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6
          let (_, stack) ←
            Stack.configure
              {
                last_now := initial_now_ms,
                link_due := core.num.U64.MAX,
                config_gen := 1#u64,
                generation := 0#u64,
                sources := (0#u32, 0#u128),
                addresses :=
                  fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE,
                sizes := (0#usize, 0#usize),
                addrs6 := a,
                addrs6_len := 0#usize,
                gateway6 := 0#u128,
                link := link1,
                ip,
                link_failed := false
              } a1 0#usize a2 0#usize Routing.NONE
          ok (some stack)) := by
  rfl

end StackEffect

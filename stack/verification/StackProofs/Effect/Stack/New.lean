import FictionetStack.Groups.Stack_configure_loop0
import StackProofs.Lemmas.EffectSupport

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- A successful IP constructor uses the limits computed from its configured arenas. -/
theorem ip_layer_some_limits {R MB mtu : Usize} {ip : StackIp R MB}
    (run : ip_layer R MB mtu = ok (some ip)) :
    ∃ message data limits,
      MB / fictionet_layer_ip.icmp.QUEUE = ok message ∧
      fictionet_layer_ip.memory.data_in R fictionet_layer_ip.reasm.SLOTS = ok data ∧
      fictionet_layer_ip.memory.Limits.new message data = ok limits ∧
      fictionet_layer_ip.memory.reassembles limits mtu = ok true ∧
      ¬ limits.message_bytes < mtu := by
  unfold ip_layer at run
  rw [StackDifftest.do_eq_ok_iff] at run
  obtain ⟨message, hmessage, run⟩ := run
  rw [StackDifftest.do_eq_ok_iff] at run
  obtain ⟨data, hdata, run⟩ := run
  rw [StackDifftest.do_eq_ok_iff] at run
  obtain ⟨limits, hlimits, run⟩ := run
  rw [StackDifftest.do_eq_ok_iff] at run
  obtain ⟨fits, hfits, run⟩ := run
  cases fits with
  | false => simp at run
  | true =>
    by_cases h : limits.message_bytes < mtu
    · simp [h] at run
    · exact ⟨message, data, limits, hmessage, hdata, hlimits, hfits, h⟩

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

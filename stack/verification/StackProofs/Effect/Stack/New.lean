import FictionetStack.Groups.IpArena
import FictionetLayerIp.Groups.routes_ROUTES
import CoreProofs.Effect.Entropy.Ipv4IdKeyIntoKey
import StackProofs.Lemmas.EffectSupport
import IpLayer.Effect.New
import IpLayer.Lemmas.LimitsValid

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

abbrev StackIpArenas (R MB : Usize) :=
  fictionet_layer_ip.memory.Arenas (IpArena R MB)
    (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 R)
    (Std.Array fictionet_layer_ip.icmp.Message 4#usize)
    (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- Configured zeroed `IpArenas` constructed inside `fictionet_stack.ip_layer`. -/
def stackIpArenas (R MB : Usize) : StackIpArenas R MB :=
  { addresses4 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR4
    addresses6 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR6
    routes4 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE4
    routes6 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE6
    slots := Std.Array.repeat 4#usize fictionet_layer_ip.reasm.FREE
    reassembly := Std.Array.repeat R 0#u8
    messages := Std.Array.repeat 4#usize fictionet_layer_ip.icmp.NO_MESSAGE
    message_bytes := Std.Array.repeat MB 0#u8
    path_mtu4 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU4
    path_mtu6 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU6 }

/-- The settings `ip_layer` gives IP: `Config::new`, with the key of the IPv4 Identifications. -/
def keyedIpConfig (mtu : Usize) (ipv4Key : Std.Array U8 32#usize) : Result fictionet_layer_ip.Config := do
  let config ← fictionet_layer_ip.Config.new mtu
  ok { config with ipv4_id_key := ipv4Key }

/-- A successful IP constructor uses the limits computed from its configured arenas. -/
theorem ip_layer_some_limits {R MB mtu : Usize} {ipv4Key : Std.Array U8 32#usize} {ip : StackIp R MB}
    (run : ip_layer R MB mtu ipv4Key = ok (some ip)) :
    ∃ message data limits config,
      MB / fictionet_layer_ip.icmp.QUEUE = ok message ∧
      fictionet_layer_ip.memory.data_in R fictionet_layer_ip.reasm.SLOTS = ok data ∧
      fictionet_layer_ip.memory.Limits.new message data = ok limits ∧
      fictionet_layer_ip.memory.reassembles limits mtu = ok true ∧
      ¬ limits.message_bytes < mtu ∧
      keyedIpConfig mtu ipv4Key = ok config ∧
      fictionet_layer_ip.Ip.new (stackMem R MB) config limits (stackIpArenas R MB) = ok (some ip) := by
  unfold ip_layer at run
  rw [StackDifftest.do_eq_ok_iff] at run
  obtain ⟨message, hmessage, run⟩ := run
  rw [StackDifftest.do_eq_ok_iff] at run
  obtain ⟨data, hdata, run⟩ := run
  rw [StackDifftest.do_eq_ok_iff] at run
  obtain ⟨limits, hlimits, run⟩ := run
  simp only at run
  rw [StackDifftest.do_eq_ok_iff] at run
  obtain ⟨plain, hplain, run⟩ := run
  let config : fictionet_layer_ip.Config := { plain with ipv4_id_key := ipv4Key }
  have hconfig : keyedIpConfig mtu ipv4Key = ok config := by
    unfold keyedIpConfig
    rw [hplain, Std.bind_ok]
  have hnew : fictionet_layer_ip.Ip.new (stackMem R MB) config limits (stackIpArenas R MB) =
      ok (some ip) := by simpa [stackIpArenas, stackMem, config] using run
  have hmtu : config.mtu = mtu := by
    unfold fictionet_layer_ip.Config.new at hplain
    obtain rfl := Result.ok_injective hplain
    rfl
  cases IpEffect.ip_new_to_run _ _ _ _ _ hnew with
  | created valid =>
    rw [hmtu] at valid
    obtain ⟨_, _, _, lok⟩ := IpLayerLimitsValid.limits_valid_true.mp valid
    have hlo := lok.msgBytesLo
    exact ⟨message, data, limits, config, hmessage, hdata, hlimits, lok.reassemblesCall,
      by scalar_tac, hconfig, hnew⟩

theorem new_eq
  (R MB : Usize)
  (medium : fictionet_layer_link.Medium) (address : Array Std.U8 6#usize)
  (mtu : Std.Usize) (sources : fictionet_layer_link.Sources) (ipv4_ids : fictionet_core.entropy.Ipv4IdKey)
  (initial_now_ms : Std.U64) :
    Stack.new R MB medium address mtu sources ipv4_ids initial_now_ms = (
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
        let o1 ← ip_layer R MB mtu ipv4_ids.seed
        match o1 with
        | none => ok none
        | some ip =>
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
                link := link1,
                ip,
                turn := fictionet_core.layer.Turn.First,
                lookups := Lookups.Last
              } a1 0#usize a2 0#usize fictionet_layer_ip.given.Routing.NONE
          ok (some stack)) := by
  unfold Stack.new
  simp only [CoreEffect.Entropy.ipv4_id_key_into_key_eq, Std.bind_ok]
  rfl

end StackEffect

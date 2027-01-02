import StackProofs.Acceptance.OnMemory
import StackProofs.Lemmas.ArenaData
import StackProofs.Lemmas.StackMemory
import FictionetLayerIp.Groups.routes_ROUTES
import CoreProofs.Effect.Entropy.Ipv4IdKeyIntoKey
import StackProofs.Lemmas.EffectSupport
import IpLayer.Effect.New

open Aeneas Aeneas.Std Result ControlFlow Error
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackEffect

/-- The settings `ip_layer` gives IP: `Config::new`, with the key of the IPv4 Identifications. -/
def keyedIpConfig (mtu : Usize) (ipv4Key : Std.Array U8 32#usize) : Result fictionet_layer_ip.Config := do
  let config ← fictionet_layer_ip.Config.new mtu
  ok { config with ipv4_id_key := ipv4Key }

/-- A layer that `ip_layer` made is `Ip::new`'s, on the arenas given and with what the stack asks for on them. -/
theorem ip_layer_some_limits {im : IpMemory} {ipArenas : im.Arenas} {mtu : Usize} {ipv4Key : Std.Array U8 32#usize}
    {ip : StackIp im} (run : ip_layer im.mem ipArenas mtu ipv4Key = ok (some ip)) :
    ∃ limits config, StackDifftest.ArenaLimits ipArenas limits ∧ keyedIpConfig mtu ipv4Key = ok config ∧
      fictionet_layer_ip.Ip.new im.mem config limits ipArenas = ok (some ip) := by
  obtain ⟨octets, _, reassembly, _⟩ := im.reassemblyLaw ipArenas.reassembly
  obtain ⟨places, _, messages, _⟩ := im.messagesLaw ipArenas.messages
  obtain ⟨limits, limitsRun, asked⟩ := StackDifftest.ip_limits_val ipArenas reassembly messages
  unfold ip_layer at run
  simp only [reassembly, messages, limitsRun, Std.bind_ok] at run
  obtain ⟨config, configRun, run⟩ := Library.bind_ok_inv run
  exact ⟨limits, _, asked, by rw [keyedIpConfig, configRun, Std.bind_ok], run⟩

theorem new_eq
  (im : IpMemory) (arenas : lm.Arenas) (ipArenas : im.Arenas)
  (medium : fictionet_layer_link.Medium) (address : Array Std.U8 6#usize)
  (mtu : Std.Usize) (sources : fictionet_layer_link.Sources) (ipv4_ids : fictionet_core.entropy.Ipv4IdKey)
  (initial_now_ms : Std.U64) :
    Stack.new lm.mem im.mem arenas ipArenas medium address mtu sources ipv4_ids initial_now_ms = (
  do
    let i ← fictionet_layer_link.MAX_DEVICE_MTU
    let i1 ← lift (UScalar.cast .Usize i)
    if mtu > i1
    then ok none
    else
      let i2 ← lift (UScalar.cast .U32 mtu)
      let o ← link_layer lm.mem arenas medium address i2 sources
      match o with
      | none => ok none
      | some link =>
        let o1 ← ip_layer im.mem ipArenas mtu ipv4_ids.seed
        match o1 with
        | none => ok none
        | some ip =>
          let a1 := Array.repeat 8#usize fictionet_layer_ip.NO_CIDR4
          let a2 := Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6
          let (_, stack) ←
            Stack.configure
              lm.mem im.mem {
                last_now := 0#u64,
                link_due := core.num.U64.MAX,
                config_gen := 1#u64,
                generation := 0#u64,
                sources := (0#u32, 0#u128),
                addresses :=
                  fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE,
                sizes := (0#usize, 0#usize),
                link,
                ip,
                turn := fictionet_core.layer.Turn.First,
                own_last := false,
                lookups := Lookups.Last,
                lookup_at := 0#u64,
                sent := false
              } a1 0#usize a2 0#usize fictionet_layer_ip.given.Routing.NONE
          let link1 ←
            fictionet_layer_link.Link.advance
              lm.mem
              stack.link initial_now_ms
          ok (some { stack with last_now := initial_now_ms, link := link1 })) := by
  unfold Stack.new
  simp only [CoreEffect.Entropy.ipv4_id_key_into_key_eq, Std.bind_ok]
  congr! 8
  funext link
  cases link
  · rfl
  · exact congrArg (Std.bind _) (funext fun | none | some _ => rfl)

end StackEffect

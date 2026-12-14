import LinkLayer.Top.Mtu.DeviceMtu
import LinkLayer.Top.Mtu.Ipv6Up

/-! # The link from `Link::new`: its RFC, its fixed device MTU, and IPv6 only at 1280

`link_meets_rfc_device_mtu` and `link_hands_ipv6_device_mtu` for the one
relation: every state it relates has the device MTU `Link.new` was given,
and every IPv6 packet it has handed IP was handed up on that device MTU, of
1280 or more (RFC 8200 section 5). -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace LinkMtu

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize))

local macro "linkTakes!" : term =>
  `(fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple memInst!)

local macro "linkApi!" : term =>
  `(Machines.Calls.Api.mk
      (S := arrayLink!)
      (Q := fictionet_interface_packets.LinkCall)
      (A := fictionet_interface_packets.LinkAnswer)
      (fun s now q => fictionet_layer_link.Link.call memInst! s now q)
      (fun _ _ => True))

/-- **The link meets `rfc/link`, keeps its device MTU, and hands IPv6 up
only on a device MTU of 1280 or more.** From `Link.new` with device MTU
`deviceMtu`: one relation relates its state to the empty logs; the link
meets `rfc/link` with it; every related state has `device_mtu = deviceMtu`;
and every IPv6 packet the link has handed IP, in every related state, was
handed up with `1280 ≤ deviceMtu` (RFC 8200 section 5). -/
theorem link_meets_rfc_mtu
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (s₀ : arrayLink!)
    (start : fictionet_layer_link.Link.new memInst! config arenas medium address sources deviceMtu = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc linkTakes! linkApi!
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address sources.nd
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            config.unreachable_ms
            config.upward_notices
            fictionet_layer_link.nd.REACHABLE_TIME_MS
            (_root_.Link.Calls.linkRouterPlaces
              (memInst!).coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) ∧
      (∀ s l h, Rel s l h → s.device_mtu = deviceMtu) ∧
      Machines.Calls.HandsOff (fun s h => ∃ l, Rel s l h)
        (fun x => ∀ b m, x = .Packet (.Ipv6 b m) → 1280 ≤ deviceMtu.val) := by
  obtain ⟨Rel, h₀, hm, hd⟩ :=
    link_meets_rfc_device_mtu config arenas medium address sources deviceMtu s₀ start
  exact ⟨Rel, h₀, hm, hd, link_hands_ipv6_device_mtu _ _ _ _ _ _ _ _ _ deviceMtu
    (fun _ _ _ r => hm.kept r)⟩

end LinkMtu

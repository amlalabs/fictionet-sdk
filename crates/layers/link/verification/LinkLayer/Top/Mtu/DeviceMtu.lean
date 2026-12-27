import LinkLayer.Top.Nd.Bridge

/-! # The device MTU never changes after `Link::new`

`Link::new` stores `device_mtu` and no other function writes it (the
field is private; `crates/layers/link/src`). In Lean it is a frame fact of the
invariant `link_meets_rfc`'s relation keeps: each of its three forms
(`TopRel`, `DisabledV6EthRel`, `BareIpRel`) states the spec configuration's
device MTU equal to the link's `device_mtu` (`device_mtu_eq`), and the
configuration is fixed. So every state the relation relates, after any
sequence of the link's operations that `MeetsRfc` covers (arrivals, pulls,
headers, wants, prepares, emits, deferrals, unblocks, wraps, wakes, calls),
has the `device_mtu` `Link::new` was given. -/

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

/-- **`link_meets_rfc` with the device MTU fixed.** The relation of
`LinkLayerNdBridge.link_meets_rfc` (the same relation, built the same way
from `Link.new`): it relates `Link.new`'s state to the empty logs, the link
meets `rfc/link` with it, and every state it relates has `device_mtu` equal
to the `deviceMtu` `Link.new` was given. Since `MeetsRfc` takes every related
state by every link operation to a related state, no operation changes
`device_mtu`. -/
theorem link_meets_rfc_device_mtu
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
      ∀ s l h, Rel s l h → s.device_mtu = deviceMtu := by
  obtain ⟨Rel, h₀, hm, hform⟩ := LinkLayerTop.link_rel_of_deps config arenas medium address
    sources deviceMtu s₀ start (fun _ => LinkLayerNdBridge.topDeps _)
  have hs₀ := (LinkEffect.link_new_device_mtu memInst! config arenas medium address sources
    deviceMtu s₀ start).1
  refine ⟨Rel, h₀, hm, ?_⟩
  have key : ∃ k : Nat, ∀ s l h, Rel s l h → s.device_mtu.val = k := by
    rcases hform with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨c.deviceMtu, fun _ _ _ ⟨⟨_, body⟩, _⟩ => body.inv.device_mtu_eq.symm⟩
    · exact ⟨c.deviceMtu, fun _ _ _ ⟨⟨_, _, _, inv⟩, _⟩ => inv.device_mtu_eq.symm⟩
    · exact ⟨c.deviceMtu, fun _ _ _ ⟨⟨_, _, _, inv⟩, _⟩ => inv.device_mtu_eq.1.symm⟩
  obtain ⟨k, hk⟩ := key
  intro s l h rel
  apply UScalar.eq_of_val_eq
  rw [hk s l h rel, ← hk s₀ [] [] h₀, hs₀]

end LinkMtu

import LinkLayer.Top.Nd.Bridge

/-! # The link of a host meets the RFCs

`owned_link_meets_rfc` is about `memory::OwnedLink`, whose places for neighbours and notices are blocks from any allocator,
or cut from octets the program lends (`Borrowed` in place of an allocator). It is the memory of every `Net`, and no other
crate can add one (`memory::closed`). The statement holds for every number of places with which `Link::new` builds a link:
it takes no other premise. It names the translated code and the rules alone, as `#rfc_acceptance` asks.

It does not cover the link of a router's port, which is on `memory::RouterLink`: no statement says yet that that one
meets the RFCs.

It is `LinkLayerNdBridge.link_meets_rfc_on`, which holds for every memory with the laws of
`RfcFormLinkCalls/Memory.lean`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open fictionet_block.block (Block)

set_option autoImplicit false

namespace LinkLayerTop

/-- **A link that owns its memory meets the RFCs**, from `Link::new`, for every allocator `A`, every medium and every
configuration it takes. -/
theorem owned_link_meets_rfc
    (A : Type)
    (config : memory.Config)
    (arenas : memory.Arenas (memory.OwnedLink A)
      (Std.Array Std.U32 4#usize) (Block Neighbour A) (Std.Array nd.Own 4#usize) (Block nd.Neighbour6 A)
      (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Block OwedUp A))
    (medium : Medium)
    (address : Std.Array Std.U8 6#usize)
    (sources : Sources)
    (deviceMtu : Std.U32)
    (s₀ : fictionet_layer_link.Link (memory.OwnedLink A)
      (Std.Array Std.U32 4#usize) (Block Neighbour A) (Std.Array nd.Own 4#usize) (Block nd.Neighbour6 A)
      (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Block OwedUp A))
    (start : fictionet_layer_link.Link.new
      (memory.OwnedLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324BlockNeighbourABoxedArrayOwn4ABlockNeighbour6AArrayRouter62BoxedArrayDest68ABoxedArrayOwed8ABlockOwedUpA A)
      config arenas medium address sources deviceMtu = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc
        (Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple (memory.OwnedLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324BlockNeighbourABoxedArrayOwn4ABlockNeighbour6AArrayRouter62BoxedArrayDest68ABoxedArrayOwed8ABlockOwedUpA A))
        (Machines.Calls.Api.mk (fun s now q => fictionet_layer_link.Link.call (memory.OwnedLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324BlockNeighbourABoxedArrayOwn4ABlockNeighbour6AArrayRouter62BoxedArrayDest68ABoxedArrayOwed8ABlockOwedUpA A) s now q) (fun _ _ => True))
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address sources.nd
            (Medium.casesOn (motive := fun _ => Bool) medium false true)
            nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS
            (_root_.Link.Calls.linkRouterPlaces (memory.OwnedLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324BlockNeighbourABoxedArrayOwn4ABlockNeighbour6AArrayRouter62BoxedArrayDest68ABoxedArrayOwed8ABlockOwedUpA A).coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
            (_root_.Link.Calls.placesOf (memory.OwnedLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324BlockNeighbourABoxedArrayOwn4ABlockNeighbour6AArrayRouter62BoxedArrayDest68ABoxedArrayOwed8ABlockOwedUpA A).coreconvertAsRefSelf_OwedUpSliceOwedUpInst arenas.owed_up).length
            deviceMtu))
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  rw [← _root_.Link.Calls.LinkMemory.owned_is_translated A] at start ⊢
  exact LinkLayerNdBridge.link_meets_rfc_on .owned config arenas medium address sources deviceMtu s₀ start

end LinkLayerTop

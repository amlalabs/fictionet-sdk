import LinkLayerTop
import LinkLayerWakeProgress
import LinkLayerNdBridgeOps
import LinkLayerNdBridgeArrive
import RfcFormLinkReading

/-! # The link layer's top theorem, unconditional

`LinkLayerTop` proves `MeetsRfc` for `Link<Arrays>` from a `TopDeps` bundle.
This module builds that bundle for every configuration from the proved
modules (`LinkLayerWakeProgress` for the wake rank and progress,
`LinkLayerNdBridgeOps` for request, confirm6, timers, prune_owed and
resolve6, `LinkLayerNdBridgeArrive` for `arrive`), and states the top theorem
with no `TopDeps` hypothesis: `link_meets_rfc`.

`LinkLayerNdBridge.CleanAt` (in `LinkLayerNdBridgeBase`) has the same body as
`LinkLayerTop.CleanAt`; the two unfold to the same term. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerNdBridge

/-! The `#rfc_acceptance`-clean macros of `LinkLayerTop` (local there), so the
statements below name only translation and spec constants. -/

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))

local macro "linkTakes!" : term =>
  `(fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple memInst!)

local macro "linkApi!" : term =>
  `(Machines.Calls.Api.mk
      (S := arrayLink!)
      (Q := fictionet_interface_packets.LinkCall)
      (A := fictionet_interface_packets.LinkAnswer)
      (fun s now q => fictionet_layer_link.Link.call memInst! s now q)
      (fun _ _ => True))

/-- Every `TopDeps` field, from the proved modules. -/
def topDeps (c : _root_.Link.Calls.Config) : LinkLayerTop.TopDeps c where
  rank := LinkLayerWakeProgress.wakeRank
  rank_advance_le := LinkLayerWakeProgress.wakeRank_advance_le
  rank_next_due_le := fun hown hd => LinkLayerWakeProgress.wakeRank_next_due_le hown hd
  rank_request_header_none_le := fun inv hreq =>
    LinkLayerWakeProgress.wakeRank_request_header_none_le inv hreq
  prepare_none_not_overdue := fun now inv inv' hprep hclean =>
    ⟨hclean.1,
      LinkLayerWakeProgress.prepare_none_not_overdue inv inv' hprep hclean.1 hclean.2.1,
      hclean.2.2⟩
  wake_step_progress := fun now s' s'' w inv hsol hprep hpull hwake hw_ne hhalf =>
    LinkLayerWakeProgress.wake_step_progress now s' s'' w inv hsol hprep hpull hwake hw_ne hhalf
  request_spec := fun inv rq => request_top_spec inv rq
  confirm6_spec := fun inv cf => confirm6_top_spec inv cf
  timers_spec := fun {s q} inv hdue => by
    obtain ⟨s', es, q', htm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
      timers_top_spec inv hdue
    exact ⟨s', es, q', htm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      LinkLayerWakeProgress.timers_rank_le inv hdue htm⟩
  prune_owed_spec := fun {s q} inv => by
    obtain ⟨s', es, q', hpr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      hpost⟩ := prune_owed_top_spec inv
    exact ⟨s', es, q', hpr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      fun _ => LinkLayerWakeProgress.prune_owed_rank_le inv hpr, hpost⟩
  resolve6_spec := fun inv addr => resolve6_top_spec inv addr
  arrive_dispatch_spec := fun inv now below => arrive_dispatch_top_spec inv now below

/-- The link layer meets its RFC specification (`Link.Calls.rfc`) from
`Link.new`, for every medium (`Medium.Ethernet` and `Medium.Ip`) and every
configuration that `Link.new` constructs. -/
theorem link_meets_rfc
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array Std.U8 6#usize)
    (seed : Std.U64)
    (s₀ : arrayLink!)
    (start : fictionet_layer_link.Link.new memInst! config arenas medium address seed = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc linkTakes! linkApi!
        (_root_.Link.Calls.rfc
          (_root_.Link.Calls.linkLayerConfig address seed
            (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
            fictionet_layer_link.nd.sample_from
            fictionet_layer_link.KEEP_MS
            fictionet_layer_link.nd.REACHABLE_TIME_MS))
        _root_.Link.Calls.linkReading
        _root_.Link.Calls.linkMaxFrame
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized _root_.Link.Calls.linkSizedDown :=
  LinkLayerTop.link_meets_rfc_of_deps config arenas medium address seed s₀ start (fun _ => topDeps _)

end LinkLayerNdBridge

import LinkLayer.Lemmas.Arp.Hint.Nd
import LinkLayer.Lemmas.Arp.Hint.Learn
import LinkLayer.Lemmas.Arp.Hint.Request
import LinkLayer.Effect.Entry

/-! # IPv4 neighbour-hint coherence across the composite entry points

`LinkCoherent` is kept by every step the composite entry points take
(`coherentKeeper`), so `wrap_resolved`, `wrap`, `call`, `want`, `prepare`,
`emit`, `unsent`, `pull` and `arrive` keep it (`Effect/Entry.lean`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `LinkCoherent` is kept by every step of the composite entry points. -/
theorem coherentKeeper : Keeper (lm := lm) LinkCoherent where
  advance _ coh := coh.of_unchanged (.refl _)
  unch coh h _ := coh.of_unchanged h
  dfs coh h := destination_for_send_preserves_coherent coh h
  resolve4 coh _ h := resolve4_preserves_coherent coh h
  requestHeader coh h := request_header_preserves_coherent coh h
  writeRequest coh h := write_request_preserves_coherent coh h
  failDueArp coh _ h := fail_due_arp_preserves_coherent coh h
  arp _ coh h := arp_preserves_coherent coh h
  notice _ _ coh := coh.of_unchanged (.refl _)

theorem wrap_resolved_preserves_coherent {s s' : lm.State} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {to_ : Std.Array U8 6#usize}
    {out out' : Slice U8} (coh : LinkCoherent s)
    (h : Link.wrap_resolved lm.mem s now req to_ out = ok (s', out')) : LinkCoherent s' :=
  wrap_resolved_preserves coherentKeeper.sending coh h

theorem wrap_preserves_coherent {s s' : lm.State} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8} (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap lm.mem s now req out =
      ok (s', out')) : LinkCoherent s' :=
  wrap_preserves coherentKeeper.sending coh h

theorem call_preserves_coherent {s s' : lm.State} {now : U64}
    {c : fictionet_interface_packets.LinkCall} {ans : fictionet_interface_packets.LinkAnswer}
    (coh : LinkCoherent s) (h : Link.call lm.mem s now c = ok (ans, s')) : LinkCoherent s' :=
  call_preserves coherentKeeper coh h

theorem want_preserves_coherent {s s' : lm.State} {now : U64}
    {req : fictionet_interface_packets.Frame U32} (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem s now req = ok s') :
    LinkCoherent s' :=
  want_preserves coherentKeeper.sending coh h

theorem prepare_preserves_coherent {s s' : lm.State} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare lm.mem s now =
      ok (o, s')) : LinkCoherent s' :=
  prepare_preserves coherentKeeper.sending coh h

theorem emit_preserves_coherent {s s' : lm.State} {now : U64} {out out' : Slice U8}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s now out =
      ok (s', out')) : LinkCoherent s' :=
  emit_preserves coherentKeeper.sending coh h

theorem unsent_preserves_coherent {s s' : lm.State} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s now why =
      ok s') : LinkCoherent s' :=
  unsent_preserves coherentKeeper.sending coh h

theorem pull_preserves_coherent {s s' : lm.State} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      lm.mem s now = ok (p, s')) : LinkCoherent s' :=
  pull_preserves coherentKeeper coh h

theorem arrive_preserves_coherent {s s' : lm.State} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)}
    {a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      lm.mem s now below = ok (a, s')) : LinkCoherent s' :=
  arrive_preserves coherentKeeper coh h

end LinkLayerArp

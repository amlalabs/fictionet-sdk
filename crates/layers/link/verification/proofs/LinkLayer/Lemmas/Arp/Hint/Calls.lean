import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Effect.SetReceiveLimit
import LinkLayer.Effect.SetAddresses
import LinkLayer.Effect.Address4
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.Advance
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Refused
import LinkLayer.Effect.Owe

/-! # IPv4 neighbour-hint coherence across the calls that keep the ARP table

The receive limit, the IPv4 addresses, the owed rings, the clock, the
timer, `refused`, `release` and `owe_nd` leave the ARP table, its used
prefix and its hint as they were. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

/-! ## Part 6: Preservation across non-neighbour-mutating public entry points -/

theorem set_receive_limit_preserves_coherent {s s' : lm.State} {limit : Usize}
    (coh : LinkCoherent s) (h : Link.set_receive_limit lm.mem s limit = ok s') :
    LinkCoherent s' := by
  exact coh.of_keeps (set_receive_limit_keeps_parts lm.mem h)

theorem set_addresses_preserves_coherent {s s' : lm.State} {addresses : Slice U32} {n : Usize}
    (coh : LinkCoherent s) (h : Link.set_addresses lm.mem s addresses = ok (n, s')) :
    LinkCoherent s' := by
  exact coh.of_keeps (set_addresses_keeps_parts lm.mem h)

theorem address4_preserves_coherent {s s' : lm.State}
    {req : fictionet_interface_packets.Address4Request}
    (coh : LinkCoherent s) (h : Link.address4 lm.mem s req = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (address4_arp_unchanged h)

theorem pop_owed_preserves_coherent {s s' : lm.State} {offset : Usize} {item : Owed}
    (coh : LinkCoherent s) (h : Link.pop_owed lm.mem s offset = ok (item, s')) :
    LinkCoherent s' :=
  coh.of_unchanged (pop_owed_step_kept h).unchanged

theorem advance_preserves_coherent {s s' : lm.State} {now : U64}
    (coh : LinkCoherent s) (h : Link.advance lm.mem s now = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (advance_arp_unchanged h)

theorem schedule_preserves_coherent {s s' : lm.State} {at_ : U64}
    (coh : LinkCoherent s) (h : Link.schedule lm.mem s at_ = ok s') :
    LinkCoherent s' := by
  exact coh.of_keeps (schedule_keeps_parts lm.mem h)

theorem refused_preserves_coherent {s s' : lm.State} {now : U64}
    {why : fictionet_interface_packets.Taken}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused
      lm.mem s now why = ok s') :
    LinkCoherent s' := by
  rw [refused_eq, ok.injEq] at h
  rw [← h]; exact coh

theorem release_preserves_coherent {s s' : lm.State} {now : U64} {refused : Option Unit}
    (coh : LinkCoherent s)
    (h : Link.Insts.Fictionet_coreLayerHoldsTuple.release lm.mem s now refused = ok s') :
    LinkCoherent s' := by
  rw [release_eq, ok.injEq] at h
  rw [← h]; exact coh

theorem owe_nd_preserves_coherent {s s' : lm.State} {out : ndwire.NdOut} {b : Bool}
    (coh : LinkCoherent s) (h : discovery.Link.owe_nd lm.mem s out = ok (b, s')) :
    LinkCoherent s' :=
  coh.of_unchanged (owe_nd_step_kept h).unchanged

end LinkLayerArp

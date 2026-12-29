import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Effect.Discovery.ArpKeptRx

/-! # IPv4 neighbour-hint coherence across Neighbor Discovery

Every ND mutator keeps the ARP table (`Effect/Discovery/ArpKept*.lean`), so
it keeps `LinkCoherent`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

theorem coh_of_upd {s1 s2 s3 : lm.State}
    (coh : LinkCoherent s1) (step : LinkCoherent s2 → LinkCoherent s3)
    (heq : ArpCacheUnchanged s1 s2 := by exact ⟨rfl, rfl, rfl⟩) : LinkCoherent s3 :=
  step (coh.of_unchanged heq)

theorem apply6_preserves_coherent {s s' : lm.State} {now : U64} {address : U128}
    {after1 : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (coh : LinkCoherent s)
    (h : discovery.Link.apply6 lm.mem s now address after1 actions confirmed = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (apply6_step_kept h).unchanged

theorem confirm6_preserves_coherent {s s' : lm.State} {now : U64}
    {confirm : fictionet_interface_packets.Confirm}
    (coh : LinkCoherent s) (h : discovery.Link.confirm6 lm.mem s now confirm = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (confirm6_step_kept h).unchanged

theorem sending6_preserves_coherent {s s' : lm.State} {now : U64} {address destination : U128}
    (coh : LinkCoherent s) (h : discovery.Link.sending6 lm.mem s now address destination = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (sending6_step_kept h).unchanged

theorem timers_preserves_coherent {s s' : lm.State} {now : U64}
    (coh : LinkCoherent s) (h : discovery.Link.timers lm.mem s now = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (timers_step_kept h).unchanged

theorem resolve6_preserves_coherent {s s' : lm.State} {now : U64} {address : U128}
    (coh : LinkCoherent s) (h : discovery.Link.resolve6 lm.mem s now address = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (resolve6_step_kept h).unchanged

theorem prune_owed_preserves_coherent {s s' : lm.State} {now : U64}
    (coh : LinkCoherent s) (h : discovery.Link.prune_owed lm.mem s now = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (prune_owed_step_kept h).unchanged

theorem request_preserves_coherent {s s' : lm.State} {now : U64}
    {req : fictionet_interface_packets.AddressRequest}
    (coh : LinkCoherent s) (h : discovery.Link.request lm.mem s now req = ok s') :
    LinkCoherent s' :=
  coh.of_unchanged (request_arp_unchanged h)

theorem write_nd_ready_preserves_coherent {s s' : lm.State} {now : U64} {out out' : Slice U8}
    {b : Bool} (coh : LinkCoherent s)
    (h : discovery.Link.write_nd_ready lm.mem s now out = ok (b, s', out')) :
    LinkCoherent s' :=
  coh.of_unchanged (write_nd_ready_step_kept h).unchanged

theorem discovery_preserves_coherent {s s' : lm.State} {now : U64} {from_ : Std.Array U8 6#usize}
    {p : Slice U8} {b : Bool} (coh : LinkCoherent s)
    (h : discovery.Link.discovery lm.mem s now from_ p = ok (b, s')) : LinkCoherent s' :=
  coh.of_unchanged (discovery_step_kept h).unchanged

end LinkLayerArp

module

import Millis
public import WireProofs.Lemmas.Model
import all FictionetWire.Groups.Network_impl_links
import all FictionetWire.Groups.Network_step

@[expose] public section

/-! # Effect lemma for `Network::step`

`step_eq` rewrites `Network::step` as the clock's advance, `Network::take` at a
port with a link, and `Network::wake`, so `WireProofs.Top.Refines` never unfolds
`Network::step`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetSetup NetModel

namespace WireEffectNetwork

theorem step_eq (m : Net) (now : Time) (inputs : List Packet)
    (notes : List (fictionet_wire.Dropped Packet)) :
    fictionet_wire.Network.step mem listSource collect m now inputs notes =
      (do
        let t ← if m.now.micros < now.micros then ok now else ok m.now
        let (m2, rest, notes2) ←
          if m.«at» < Slice.len m.links then
            fictionet_wire.Network.take mem listSource collect { m with now := t } inputs notes
          else
            ok ({ m with now := t }, inputs, notes)
        let w ← fictionet_wire.Network.wake mem m2
        ok ((decide (m.«at» < Slice.len m.links), w), m2, rest, notes2)) := by
  unfold fictionet_wire.Network.step fictionet_wire.Network.impl.links
  simp only [mem_links_ref, NetBasic.asRef_ok, Machines.as_micros_eq, bind_ok]

end WireEffectNetwork

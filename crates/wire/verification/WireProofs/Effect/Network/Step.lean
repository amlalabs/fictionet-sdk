module

public import WireProofs.Lemmas.Model
import all FictionetWire.Groups.Network_step

@[expose] public section

/-! # Effect lemma for `Network::step`

`step_eq` rewrites `Network::step` in terms of clock advance, `Config::attached`,
`Network::take`, and `Network::wake` so `WireProofs.Top.Refines` never unfolds
`Network::step`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetSetup NetModel

namespace WireEffectNetwork

theorem step_eq (m : Net) (now : Time) (inputs : List Packet)
    (notes : List (fictionet_wire.Dropped Packet)) :
    fictionet_wire.Network.step mem listSource collect m now inputs notes =
      (do
        let t ← if m.now < now then ok now else ok m.now
        let attached ← fictionet_wire.setup.Config.attached mem m.config m.«at»
        let (m2, rest, notes2) ←
          if attached = true then
            fictionet_wire.Network.take mem listSource collect { m with now := t } inputs notes
          else
            ok ({ m with now := t }, inputs, notes)
        let w ← fictionet_wire.Network.wake mem m2
        ok ((attached, w), m2, rest, notes2)) := by
  unfold fictionet_wire.Network.step
  rfl

end WireEffectNetwork

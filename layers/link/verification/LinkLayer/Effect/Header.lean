import Library
import FictionetLayerLink
import LinkLayer.Effect.Decide

/-! # `Link::header` (the `Layer` impl), the one place proofs read it

`header` answers the Ethernet header for IP's datagram to its next hop: the
first part of the link's one decision, `Link::decide`
(`LinkLayer/Effect/Decide.lean`, where `HeaderRun` states the answer).

`header_effect` states a run as `HeaderRun`. It is the only proof that
unfolds `Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

theorem header_effect (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (o : Sending) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok o ↔
      HeaderRun mem s rq o := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  constructor
  · intro h
    obtain ⟨⟨o', mac, slot⟩, decided, h⟩ := Library.bind_ok_inv h
    cases Result.ok_injective h
    cases decide_to_run mem decided with
    | answer run _ => exact run
    | now run _ _ => exact run
  · intro run
    obtain ⟨mac, slot, decided⟩ := decide_of_header mem run
    rw [decide_of_run mem decided, Std.bind_ok]
    rfl

end LinkEffect

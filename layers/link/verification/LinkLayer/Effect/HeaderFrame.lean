import LinkLayer.Effect.Header

/-! # `header` writes only the hint of the table -/

open Aeneas Aeneas.Std Result fictionet_layer_link fictionet_core

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

theorem header_frame {s next : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32} {answer}
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok (answer, next)) :
    next = { s with neighbour_hint := next.neighbour_hint } := by
  have opened := ran
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at opened
  obtain ⟨⟨ready, after⟩, prepared, _⟩ := Library.bind_ok_inv opened
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((send_to_header mem s rq ready after prepared).2.symm.trans ran)
  rcases prepare_header_frame mem s _ rq ready prepared with rfl | ⟨_, remember⟩
  · rfl
  · cases remember; rfl

end LinkEffect

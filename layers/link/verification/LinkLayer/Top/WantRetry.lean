import Library
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_want_retry

/-! # The layer's `want_retry` leaves what `want` leaves -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- A run of `want_retry` leaves what `want` leaves. -/
theorem want_of_want_retry {s next : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {answer : Option layer.Retry}
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry mem s now request =
      ok (answer, next)) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want mem s now request = ok next := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at ran
  obtain ⟨_, wants, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  split_ifs at ran <;> (cases (Library.ok_pair_inj ran).2; exact wants)

end LinkLayerTop

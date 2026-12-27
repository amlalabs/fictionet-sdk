import FictionetInterfaceDatagrams.Groups.Up_Insts_Fictionet_coreLayerRouted_protocol

/-! # The protocol of what IP hands up, the one place proofs read it

`up_protocol_total` is the only proof that unfolds `Up`'s
`Routed.protocol` and `upward_protocol`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- Everything IP hands up has a protocol number: the call never fails. -/
theorem up_protocol_total {D E : Type} (x : Up D E) :
    ∃ number, (Up.Insts.Fictionet_coreLayerRouted D E).protocol x = ok number := by
  rcases x with ⟨_ | _⟩ | ⟨_, _⟩ <;> exact ⟨_, rfl⟩

end DatagramsEffect

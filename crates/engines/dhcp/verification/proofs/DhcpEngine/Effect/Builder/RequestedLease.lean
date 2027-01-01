import FictionetEngineDhcp.Groups.builder_Builder_requested_lease
import DhcpEngine.Effect.Builder.BuildIn

/-! # The lease a client asks for is the one of `Builder::requested_lease` -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {A B M O Q V W S : Type}

/-- A client from a builder with `Builder::requested_lease(lease)` as its last setting asks for
`lease` as a message says it (`Says`): never for less, and for no end only when `lease` has none. -/
theorem requested_lease_ok {opened : fictionet_core.Time} {inst : Memory M B O Q V W S}
    (outputs : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
      inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst)
    (values : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
      inst.coreconvertAsMutSelf_ValuesSliceU8Inst)
    {b b' : builder.Builder A} {lease : LeaseTime} (set : b.requested_lease lease = ok b')
    {arenas : Arenas B M O Q V W S} {c : Client B M O Q V W S}
    (run : builder.Builder.build_in inst b' opened arenas = ok (.Ok c)) :
    ∃ asked, c.config.requested_lease = some asked ∧ Says lease asked := by
  obtain ⟨_, _, made, -⟩ := build_in_ok outputs values run
  obtain ⟨waits, copied, checked⟩ := made.settings
  obtain rfl := ok_inj set
  have told := checked.requested_lease
  rw [copied.requested_lease]
  generalize waits.requested_lease = asked at told ⊢
  cases told with
  | some told => exact ⟨_, rfl, told⟩

end DhcpEffect

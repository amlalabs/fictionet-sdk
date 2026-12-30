import DhcpEngine.Effect.Builder.Build
import BlockProofs.Storage
import StorageLaws

/-! # A client that `Builder::build` makes starts a run of the top theorem

`client_meets_rfc_rfc` speaks of every client `Builder::build_in` makes on
lawful memory. `build_starts` says that `build` makes no other, and
`allocated_lawful` that each part of its memory is lawful. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineRfc

/-- Each part of allocated memory is lawful. -/
theorem allocated_lawful (T A : Type) :
    Machines.Storage.SliceLawful (fictionet_block.block.Block.Insts.CoreConvertAsRefSlice T A)
      (fictionet_block.block.Block.Insts.CoreConvertAsMutSlice T A) := by
  rw [BlockProofs.block_as_mut]
  exact fun x => ⟨x.slice, alloc.vec.Vec.mk, rfl, ⟨rfl, fun _ _ => rfl⟩⟩

/-- `Builder::build_in` makes the client that `Builder::build` made. -/
theorem build_starts {A B : Type} {clB : core.clone.Clone B} {clA : core.clone.Clone A}
    {b : builder.Builder A} {now : fictionet_core.Time} {c}
    (run : builder.Builder.build clB clA b now = ok (.Ok c)) :
    ∃ arenas, builder.Builder.build_in
      (owned.Owned.Insts.Fictionet_engine_dhcpMemoryBBlockOptionOfferABlockOptionOutputABlockU8ABlockSpanABlockU8A
        B A) b now arenas = ok (.Ok c) := by
  obtain refused | ⟨_, arenas, -, -, made⟩ := DhcpEffect.build_cases run
  · cases refused
  · exact ⟨arenas, made⟩

end DhcpEngineRfc

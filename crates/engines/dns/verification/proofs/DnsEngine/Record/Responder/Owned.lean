import DnsEngine.Record.Responder.Arena
import BlockProofs.Storage

/-! # The tables of `Builder::build` are lawful arenas -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderArena

theorem block_lawful (T A : Type) :
    Lawful (fictionet_block.block.Block.Insts.CoreConvertAsRefSlice T A)
      (fictionet_block.block.Block.Insts.CoreConvertAsMutSlice T A) := by
  rw [BlockProofs.block_as_mut]
  intro x
  exact ⟨x.slice, alloc.vec.Vec.mk, { as_mut := rfl, as_ref := rfl, write_back := fun _ _ => rfl }⟩

theorem owned_lawful (A : Type) : MemoryLawful
    (responder.owned.Owned.Insts.Fictionet_engine_dnsResponderMemoryBlockZoneRowABlockRecordRowABlockBlockedRowABlockU8ABlockU8ABlockRecordA A) :=
  { zones := block_lawful _ A
    records := block_lawful _ A
    blocked := block_lawful _ A
    octets := block_lawful _ A
    stage := block_lawful _ A
    sections := block_lawful _ A }

end DnsResponderArena

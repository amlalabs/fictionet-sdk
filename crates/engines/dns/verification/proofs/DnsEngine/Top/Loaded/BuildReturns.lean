import DnsEngine.Effect.DnsMessage.ScratchNew
import DnsEngine.Effect.Responder.Layout
import DnsEngine.Lemmas.Responder.Store.Returns.Kept
import Library

/-! # `Builder::build_in` returns

It compares the lengths of six tables, one after another, and a table can be read whatever the program gave as one. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsStoreReturns (holds)

set_option autoImplicit false

namespace DnsLoaded

variable {A M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

@[step]
private theorem scratch_returns : fictionet_proto_dns.dns_message.Scratch.new ⦃ fun _ => True ⦄ := by
  simp [DnsEffect.DnsMessage.scratch_new_eq]

@[step]
private theorem build_in_loop_returns (builder : responder.builder.Builder A) (zones : Z) (records : R) (blocked : B) (octets : O) (stage : S)
    (sections : X) (tables : Array (responder.builder.Table × Usize × Usize) 6#usize) (i : Usize) :
    responder.builder.Builder.build_in_loop M builder zones records blocked octets stage sections tables i ⦃ fun _ => True ⦄ := by
  rw [responder.builder.Builder.build_in_loop]
  step*
  obtain ⟨table, length, needed⟩ := t6
  step*
termination_by 6 - i.val
decreasing_by all_goals scalar_decr_tac

/-- `build_in` returns, whatever limits the program chose and whatever lengths its tables have. -/
theorem build_in_returns (lawful : DnsResponderArena.MemoryLawful MI) (builder : responder.builder.Builder A)
    (arenas : responder.Arenas M Z R B O S X) : ∃ returned, responder.builder.Builder.build_in MI builder arenas = ok returned := by
  obtain ⟨_, _, zones, -⟩ := holds lawful.zones arenas.zones
  obtain ⟨_, _, records, -⟩ := holds lawful.records arenas.records
  obtain ⟨_, _, blocked, -⟩ := holds lawful.blocked arenas.blocked
  obtain ⟨_, _, octets, -⟩ := holds lawful.octets arenas.octets
  obtain ⟨_, _, stage, -⟩ := holds lawful.stage arenas.stage
  obtain ⟨_, _, sections, -⟩ := holds lawful.sections arenas.sections
  refine (Library.ok_of_spec (P := fun _ => True) ?_).imp fun _ => And.left
  unfold responder.builder.Builder.build_in
  simp only [zones, records, blocked, octets, stage, sections, bind_ok]
  step*

end DnsLoaded

import LinkLayer.Effect.Discovery.ResolveOwedNa
import LinkLayer.Effect.Schedule

/-! # The parts changed when a neighbour entry is committed -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- Committing a neighbour entry may change the cache, the discovery timer, and the frames owed. -/
theorem finish_apply6_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {at_ : Usize} {place : nd.Neighbour6}
    (run : discovery.Link.finish_apply6 mem s now at_ place = ok s') :
    LinkRecord.Keeps [.ndCache, .due, .owed, .owedStart, .owedLen] s s' := by
  unfold discovery.Link.finish_apply6 at run
  obtain ⟨⟨_, back⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨cache, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨timed, first, run⟩ := Library.bind_ok_inv run
  have written : LinkRecord.Keeps [.ndCache] s { s with nd := { s.nd with cache := back cache } } := by
    frame_same
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨planned, second, resolved⟩ := Library.bind_ok_inv run
  have kept : LinkRecord.Keeps [.due] timed planned := by
    split at second
    · exact .of_eq (Library.ok_inj second).symm
    · obtain ⟨_, -, scheduled⟩ := Library.bind_ok_inv second
      exact schedule_keeps_parts mem scheduled
  exact (((written.trans (schedule_keeps_parts mem first)).trans kept).trans
    (resolve_owed_na_keeps_parts mem resolved)).mono

end LinkEffect

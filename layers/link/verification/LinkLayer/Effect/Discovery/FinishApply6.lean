import LinkLayer.Effect.Discovery.ResolveOwedNa
import LinkLayer.Effect.Schedule

/-! # `discovery.Link.finish_apply6`: one row of the neighbour cache, the timer and the frames owed

It writes the row, schedules its timers and settles the frames that waited for its link address. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The row is written, and after that only the timer and the frames owed change. -/
theorem finish_apply6_writes {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {at_ : Usize} {place : nd.Neighbour6}
    (run : discovery.Link.finish_apply6 mem s now at_ place = ok s') :
    ∃ rows back written, mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache = ok (rows, back) ∧
      Slice.update rows at_ place = ok written ∧
      LinkRecord.Keeps [.due, .owed, .owedStart, .owedLen]
        { s with nd := { s.nd with cache := back written } } s' ∧
      s'.owed_len.val ≤ s.owed_len.val := by
  unfold discovery.Link.finish_apply6 at run
  obtain ⟨⟨rows, back⟩, borrow, run⟩ := Library.bind_ok_inv run
  obtain ⟨written, update, run⟩ := Library.bind_ok_inv run
  obtain ⟨s1, timed, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨s2, asked, run⟩ := Library.bind_ok_inv run
  have timed := schedule_keeps_parts mem timed
  have asked : LinkRecord.Keeps [.due] s1 s2 := by
    split at asked
    · exact .of_eq (Library.ok_inj asked).symm
    · obtain ⟨_, -, asked⟩ := Library.bind_ok_inv asked
      exact schedule_keeps_parts mem asked
  have shorter := resolve_owed_na_len mem run
  rw [asked.owed_len, timed.owed_len] at shorter
  exact ⟨rows, back, written, borrow, update,
    ((timed.trans asked).trans (resolve_owed_na_keeps_parts mem run)).mono, shorter⟩

/-- Once the row is written, `resolve_owed_na` settles the frames that waited for the address. -/
theorem finish_apply6_settles {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {at_ : Usize} {place : nd.Neighbour6}
    (run : discovery.Link.finish_apply6 mem s now at_ place = ok s') :
    ∃ mid, LinkRecord.Keeps [.ndCache, .due] s mid ∧
      discovery.Link.resolve_owed_na mem mid now place.address place.entry = ok s' := by
  unfold discovery.Link.finish_apply6 at run
  obtain ⟨⟨rows, back⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨written, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨s1, timed, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨s2, asked, run⟩ := Library.bind_ok_inv run
  have row : LinkRecord.Keeps [.ndCache] s { s with nd := { s.nd with cache := back written } } := by frame_same
  have asked : LinkRecord.Keeps [.due] s1 s2 := by
    split at asked
    · exact .of_eq (Library.ok_inj asked).symm
    · obtain ⟨_, -, asked⟩ := Library.bind_ok_inv asked
      exact schedule_keeps_parts mem asked
  exact ⟨s2, ((row.trans (schedule_keeps_parts mem timed)).trans asked).mono, run⟩

theorem finish_apply6_keeps_parts {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {at_ : Usize}
    {place : nd.Neighbour6} (run : discovery.Link.finish_apply6 mem s now at_ place = ok s') :
    LinkRecord.Keeps [.ndCache, .due, .owed, .owedStart, .owedLen] s s' := by
  obtain ⟨_, back, written, -, -, rest, -⟩ := finish_apply6_writes mem run
  have row : LinkRecord.Keeps [.ndCache] s { s with nd := { s.nd with cache := back written } } := by frame_same
  exact (row.trans rest).mono

end LinkEffect

import DnsEngine.Effect.Lib.Bind
import DnsEngine.Lemmas.Responder.Lookup.AnswerNoDupBase

/-! # The number of rows that `node` takes

`node` counts the rows it takes in an `i32`. A zone holds no two copies of one record. So each row it takes has a record of its own in the
answer, and the answer has at most 65,536 records. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config}

/-- `added` rows of zone `z` before row `i` went to `answer`. `places` has the place there of each one's copy. -/
def Counted (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (i : Nat) (added : Int) (answer : List Dns.RR) : Prop :=
  ∃ places : List Nat, places.Nodup ∧ added = places.length ∧ ∀ k ∈ places, ∃ (inAnswer : k < answer.length) (j : Nat) (inRows : j < rows.length),
    j < i ∧ rows[j].zone = z ∧ ∃ y, rrOf o rows[j] = some y ∧ Dns.SameRR answer[k] y

variable {rows : List responder.RecordRow} {o : Dns.Bytes} {z : Usize} {i : Nat} {added : Int} {answer : List Dns.RR}

theorem Counted.most (counted : Counted rows o z i added answer) : 0 ≤ added ∧ added ≤ answer.length := by
  obtain ⟨places, distinct, rfl, all⟩ := counted
  have := (List.subperm_of_subset distinct (l₂ := List.range answer.length) fun k mem => List.mem_range.mpr (all k mem).1).length_le
  simp only [List.length_range] at this
  omega

theorem Counted.pass (counted : Counted rows o z i added answer) : Counted rows o z (i + 1) added answer := by
  obtain ⟨places, distinct, count, all⟩ := counted
  exact ⟨places, distinct, count, fun k mem => have ⟨inAnswer, j, inRows, before, row⟩ := all k mem; ⟨inAnswer, j, inRows, by omega, row⟩⟩

/-- The next row goes to the answer, or a copy of it is there. -/
theorem Counted.take {s : responder.Server M Z R B O S X} (good : StoreGood MI config s)
    (counted : Counted (recordRows MI s) (octetsOf MI s) z i added answer) {answer' : List Dns.RR} (grown : answer <+: answer')
    (inRows : i < (recordRows MI s).length) (zone : (recordRows MI s)[i].zone = z) {y : Dns.RR}
    (isRow : rrOf (octetsOf MI s) (recordRows MI s)[i] = some y) (copy : ∃ x ∈ answer', Dns.SameRR x y) :
    Counted (recordRows MI s) (octetsOf MI s) z (i + 1) (added + 1) answer' := by
  obtain ⟨places, distinct, rfl, all⟩ := counted
  obtain ⟨_, mem, copy⟩ := copy
  obtain ⟨k, inAnswer, rfl⟩ := List.getElem_of_mem mem
  refine ⟨k :: places, List.nodup_cons.mpr ⟨fun again => ?_, distinct⟩, by simp, List.forall_mem_cons.mpr
    ⟨⟨inAnswer, i, inRows, by omega, zone, y, isRow, copy⟩, fun k mem => ?_⟩⟩
  · obtain ⟨before, j, _, earlier, zone', _, isRow', copy'⟩ := all k again
    rw [grown.getElem before] at copy'
    exact DnsResponderLookupNoDup.nodup_rows MI good earlier inRows (zone'.trans zone.symm) isRow' isRow
      (DnsResponderLookupAbsent.sameRR_trans' (DnsResponderLookupAbsent.sameRR_symm' copy') copy)
  · obtain ⟨before, j, inRows', earlier, zone', y', isRow', copy'⟩ := all k mem
    rw [grown.getElem before] at copy'
    exact ⟨before.trans_le grown.length_le, j, inRows', by omega, zone', y', isRow', copy'⟩

/-- A reply has at most 65,536 answers. -/
theorem answers_few {held : List Dns.RR} {phase : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (inv : Inv MI config held phase s rp) : rp.answers.val ≤ 65536 := by
  obtain ⟨_, rows⟩ := inv.rows
  obtain ⟨_, _, at_⟩ := rows.built
  obtain ⟨_, _, ready⟩ := inv.good.sizes.arenas
  have few := ready.sections_le
  have fit := at_.sections_fit
  have same := ready.sections_ref
  rw [at_.sections_ref, ok.injEq] at same
  rw [← same] at few
  omega

/-- The count can go up by one. -/
theorem count_next (added : I32) (low : 0 ≤ added.val) (few : added.val ≤ 65536) : ∃ next : I32, next.val = added.val + 1 :=
  have ⟨next, _, isNext⟩ := DnsEffect.Lib.ok_of_spec (IScalar.add_spec (x := added) (y := 1#i32) (by scalar_tac) (by scalar_tac))
  ⟨next, isNext⟩

end DnsResponderLookupReturns

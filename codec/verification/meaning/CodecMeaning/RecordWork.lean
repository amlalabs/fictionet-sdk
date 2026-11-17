module

public import CodecMeaning.Record

@[expose] public section

set_option autoImplicit false

/-! The record dispatcher cannot revisit an already-settled field. Work is
counted at the `settle_field` callback boundary; a field parser's computation
inside that callback remains its own obligation. `Shape` is the existing
semantic agreement with the code emitted by `layout!`, not a cost premise.
-/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning.Work

theorem settleAt_advances {F E S PT : Type} (field : Field E S PT) (refusals : Refusals E)
    (before after : layout.Record F E S PT) (ending : Bool)
    (position : before.at.val < Usize.max)
    (returned : settleAt field refusals before ending = ok (.Ok true, after)) :
    after.at.val = before.at.val + 1 := by
  cases part : layout.field field.L field.fromPart field.fromFlaw (field.get before.parts) ending
      (field.role.boundary before.left) ((before.used = 0#usize) && (before.at = 0#usize)) before.base with
  | ret result =>
    rcases result with ⟨outcome, parser⟩
    cases outcome with
    | Err error => simp [settleAt, part] at returned
    | Ok found =>
      cases found with
      | none => simp [settleAt, part] at returned
      | some value =>
        rw [settleAt_some field before ending parser value part] at returned
        cases settled : field.settle refusals before.seen before.left.val value with
        | error error => simp [settled] at returned
        | ok state =>
          rcases state with ⟨seen, left⟩
          simp only [settled, Result.ok.injEq, Prod.mk.injEq, true_and] at returned
          rw [← returned]
          exact moved_at field before parser seen left position
  | vis effect resume => simp [settleAt, part] at returned
  | div => simp [settleAt, part] at returned

/-- A finite prefix of actual field callbacks made by `Record.settle_loop`.
Only a successful `true` result recurs; waiting and errors end the prefix. -/
inductive RecordCalls {F E S PT : Type} (fields : layout.Fields F E S PT) (done : Usize)
    (ending : Bool) : layout.Record F E S PT → Nat → Prop where
  | stop (state : layout.Record F E S PT) : RecordCalls fields done ending state 0
  | next {before after : layout.Record F E S PT} {cost : Nat}
      (available : before.at.val < done.val)
      (returned : fields.settle_field before ending = ok (.Ok true, after))
      (tail : RecordCalls fields done ending after cost) :
      RecordCalls fields done ending before (cost + 1)
  | wait {before after : layout.Record F E S PT}
      (available : before.at.val < done.val)
      (returned : fields.settle_field before ending = ok (.Ok false, after)) :
      RecordCalls fields done ending before 1
  | error {before after : layout.Record F E S PT} {error : E}
      (available : before.at.val < done.val)
      (returned : fields.settle_field before ending = ok (.Err error, after)) :
      RecordCalls fields done ending before 1

/-- For every actual layout shape, any prefix of its field dispatcher makes
at most one callback per remaining field plus its last waiting/error call.
This says nothing about an arbitrary callback's internal runtime. -/
theorem recordCalls_bound {F Wi E S PT V : Type} (writer : layout.Writes F Wi E S PT V)
    (fields : List (Field E S PT)) (value : S → F) (refusals : Refusals E) (initial : S)
    (shape : Shape writer fields value refusals initial) (done : Usize)
    (doneResult : writer.FieldsInst.DONE = ok done) {state : layout.Record F E S PT} {cost : Nat} {ending : Bool}
    (trace : RecordCalls writer.FieldsInst done ending state cost) :
    cost ≤ fields.length - state.at.val + 1 := by
  obtain ⟨configured, configuredResult, configuredLength⟩ := shape.done
  have same : configured = done := Result.ok_injective (configuredResult.symm.trans doneResult)
  subst configured
  induction trace with
  | stop => omega
  | @next before after cost available returned tail ih =>
    have present : before.at.val < fields.length := by omega
    let field := fields[before.at.val]'present
    have selected : fields[before.at.val]? = some field := by simp [field, present]
    have agreement := shape.settle before.at.val field selected before ending rfl
    rw [agreement] at returned
    have limit : before.at.val < Usize.max := by scalar_tac
    have advanced := settleAt_advances field refusals before after ending limit returned
    omega
  | wait => omega
  | error => omega

#print axioms settleAt_advances
#print axioms recordCalls_bound

end CodecMeaning.Work

module

public import HttpsigProofs.Lemmas.Item
public import HttpsigProofs.Lemmas.Framing
public import StructuredFields.Ascii
import all FictionetProtoHttpsig.Groups.sf_parse
import all FictionetProtoHttpsig.Groups.sf_parse_field

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem branch_error {α : Type} (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err error) =
      .ok (.Break (.Err error)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) error)
  exact run

private theorem residual_error (error : sf.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Usize (core.convert.FromSame sf.Error) (.Err error) = .ok (.Err error) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      Usize (core.convert.FromSame sf.Error) error error rfl)
  exact run

/-- The Item field scans leading SP and an Item. A successful Item is
    followed by the trailing SP scan and the full-consumption test. -/
inductive ItemFieldScanRun (input : Slice U8) (nodes : Slice sf.Node) :
    core.result.Result Usize sf.Error → Slice sf.Node → Nat → Prop where
  | rejected (leading : SpacesScanRun input ⟨0#usize, 0#usize⟩ start)
      (item : ItemScanRun input start nodes (.Err error) next out visits)
      (inside : next.at.val ≤ input.val.length) :
      ItemFieldScanRun input nodes (.Err error) out
        (prefixScanWork StructuredFields.sp input.val + visits)
  | finished (leading : SpacesScanRun input ⟨0#usize, 0#usize⟩ start)
      (item : ItemScanRun input start nodes (.Ok index) next out visits)
      (trailing : SpacesScanRun input next stop)
      (result : (if stop.at = Slice.len input then .Ok stop.used else .Err .Syntax) = outcome) :
      ItemFieldScanRun input nodes outcome out
        (prefixScanWork StructuredFields.sp input.val + visits +
          prefixScanWork StructuredFields.sp (input.val.drop next.at.val) + 1)

theorem item_field_scan_run_erases (trace : ItemFieldScanRun input nodes result out visits) :
    sf.parse input .Item nodes = .ok (result, out) := by
  cases trace with
  | rejected leading item _ =>
    simp [sf.parse, sf.parse_field, leading.run, item_scan_run_erases item, branch_error, residual_error]
  | finished leading item trailing outcome =>
    rename_i _ _ _ _ stop
    rw [← outcome]
    by_cases done : stop.at = Slice.len input
    · simp [sf.parse, sf.parse_field, leading.run, item_scan_run_erases item, branch_ok, trailing.run, done]
    · have different : stop.at.val ≠ input.val.length := by simpa using done
      simp [sf.parse, sf.parse_field, leading.run, item_scan_run_erases item, branch_ok, trailing.run, done, different]

theorem item_field_scan_run_bound (trace : ItemFieldScanRun input nodes result out visits) :
    visits ≤ 32 * input.val.length + 16 := by
  cases trace with
  | rejected leading item inside =>
    obtain ⟨forward, bound⟩ := item_scan_run_bound item
    have lead := leading.counted
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.sub_zero] at lead
    simp only at bound
    omega
  | finished leading item trailing _ =>
    obtain ⟨forward, bound⟩ := item_scan_run_bound item
    have lead := leading.counted
    have trail := trailing.counted
    have advances := trailing.forward
    have inside := trailing.bound
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.sub_zero] at lead
    simp only at bound
    omega

/-- The public translated Item parser agrees with the RFC field parser
    on any input, subject to the caller-provided arena capacity. -/
theorem parse_item_refines_with_scans (input : Slice U8) (nodes : Slice sf.Node) :
    ∃ result out, sf.parse input .Item nodes = .ok (result, out) ∧
      out.val.length = nodes.val.length ∧
      HasReaderSearchWork input nodes.val.length 0 input.val.length ∧
      (∃ scans, ItemFieldScanRun input nodes result out scans) ∧
      (result = .Err .Capacity ∧ nodes.val.length ≤ input.val.length ∨
        match StructuredFields.parse .item (input.val.map charOf) with
        | some (.item item) =>
          ∃ used, result = .Ok used ∧ used.val ≤ out.val.length ∧ used.val ≤ input.val.length ∧
            ItemRepresents input used out 0#usize item
        | _ => result = .Err .Syntax) := by
  let initial : sf.Reader := ⟨0#usize, 0#usize⟩
  obtain ⟨start, leading, used, _, position, _, leadingRest⟩ :=
    spaces_refines initial input (by simp [initial])
  have leadScan := spaces_scan_run leading (by simp [initial])
  have startUsed : start.used = 0#usize := used
  have rfc : StructuredFields.parse .item (input.val.map charOf) = (do
      let (item, suffix) ← StructuredFields.item ((input.val.drop start.at.val).map charOf)
      if (suffix.dropWhile StructuredFields.sp).isEmpty then some (.item item) else none) := by
    have trim : (input.val.drop start.at.val).map charOf =
        (input.val.map charOf).dropWhile StructuredFields.sp := by simpa [initial] using leadingRest
    rw [StructuredFields.parse_item_grammar, ← trim]
  obtain ⟨result, next, out, itemRun, _, bound, _, arena, sameSize, credit, measured, ⟨_, itemScan⟩, agrees⟩ :=
    item_refines_with_scans input start nodes position (by simp [startUsed])
  have work := measured.asReaderSearchWork.full_input bound
  have budget : next.used.val ≤ input.val.length := by
    rw [startUsed] at credit
    simp only [UScalar.ofNatCore_val_eq] at credit
    omega
  change sf.Reader.spaces ⟨0#usize, 0#usize⟩ input = .ok start at leading
  rw [rfc]
  rcases agrees with ⟨rfl, full⟩ | agrees
  · refine ⟨.Err .Capacity, out, ?_, sameSize, work, ⟨_, .rejected leadScan itemScan bound⟩, .inl ⟨rfl, ?_⟩⟩
    · simp [sf.parse, sf.parse_field, leading, itemRun, branch_error, residual_error]
    · exact full ▸ budget
  · cases parsed : StructuredFields.item ((input.val.drop start.at.val).map charOf) with
    | none =>
      rw [parsed] at agrees
      subst result
      refine ⟨.Err .Syntax, out, ?_, sameSize, work, ⟨_, .rejected leadScan itemScan bound⟩, .inr ?_⟩
      · simp [sf.parse, sf.parse_field, leading, itemRun, branch_error, residual_error]
      · rfl
    | some pair =>
      obtain ⟨item, tail⟩ := pair
      rw [parsed] at agrees
      obtain ⟨rfl, model, _, suffix, _⟩ := agrees
      obtain ⟨stop, trailing, kept, _, stopBound, _, trailingRest⟩ :=
        spaces_refines next input bound
      have trailScan := spaces_scan_run trailing bound
      rw [suffix] at trailingRest
      have reachedEnd : stop.at = Slice.len input ↔ (tail.dropWhile StructuredFields.sp).isEmpty = true := by
        rw [← trailingRest, List.isEmpty_map]
        constructor
        · intro eq
          simp [List.drop_eq_nil_of_le (show input.val.length ≤ stop.at.val by simp [eq])]
        · intro empty
          apply UScalar.eq_imp
          have eq := congrArg List.length (List.isEmpty_iff.mp empty)
          simp only [List.length_drop, List.length_nil] at eq
          have posEq : stop.at.val = input.val.length := by omega
          simpa using posEq
      by_cases atEnd : stop.at = Slice.len input
      · have done := reachedEnd.mp atEnd
        refine ⟨.Ok stop.used, out, ?_, sameSize, work,
          ⟨_, .finished leadScan itemScan trailScan (by simp [atEnd])⟩, .inr ?_⟩
        · simp [sf.parse, sf.parse_field, leading, itemRun, branch_ok, trailing, atEnd]
        · change (match (if (tail.dropWhile StructuredFields.sp).isEmpty then
                some (StructuredFields.Field.item item) else none) with
            | some (.item item) => ∃ used, _ ∧ _ ∧ _ ∧ ItemRepresents input used out 0#usize item
            | _ => _)
          rw [ite_eq_left done]
          refine ⟨stop.used, rfl, by rwa [kept], by rwa [kept], ?_⟩
          simpa only [kept, startUsed] using model
      · have notDone : (tail.dropWhile StructuredFields.sp).isEmpty ≠ true :=
          fun done => atEnd (reachedEnd.mpr done)
        have different : stop.at.val ≠ input.val.length := by
          intro eq
          apply atEnd
          apply UScalar.eq_imp
          exact eq
        refine ⟨.Err .Syntax, out, ?_, sameSize, work,
          ⟨_, .finished leadScan itemScan trailScan (by simp [atEnd])⟩, .inr ?_⟩
        · simp [sf.parse, sf.parse_field, leading, itemRun, branch_ok, trailing, different]
        · change (match (if (tail.dropWhile StructuredFields.sp).isEmpty then
                some (StructuredFields.Field.item item) else none) with
            | some (.item item) => ∃ used, _ ∧ _ ∧ _ ∧ ItemRepresents input used out 0#usize item
            | _ => _)
          rw [ite_eq_right notDone]

theorem parse_item_refines (input : Slice U8) (nodes : Slice sf.Node) :
    ∃ result out, sf.parse input .Item nodes = .ok (result, out) ∧
      out.val.length = nodes.val.length ∧
      HasReaderSearchWork input nodes.val.length 0 input.val.length ∧
      (result = .Err .Capacity ∧ nodes.val.length ≤ input.val.length ∨
        match StructuredFields.parse .item (input.val.map charOf) with
        | some (.item item) =>
          ∃ used, result = .Ok used ∧ used.val ≤ out.val.length ∧ used.val ≤ input.val.length ∧
            ItemRepresents input used out 0#usize item
        | _ => result = .Err .Syntax) := by
  obtain ⟨result, out, run, size, search, _, agrees⟩ := parse_item_refines_with_scans input nodes
  exact ⟨result, out, run, size, search, agrees⟩

theorem parse_collection_err (input : Slice U8) (kind : sf.FieldKind) (nodes out : Slice sf.Node)
    (start next : sf.Reader) (error : sf.Error)
    (hkind : kind = .List ∨ kind = .Dictionary)
    (hsp : sf.Reader.spaces ⟨0#usize, 0#usize⟩ input = .ok start)
    (hcol : sf.Reader.collection start input nodes kind .Overwrite = .ok (.Err error, next, out)) :
    sf.parse input kind nodes = .ok (.Err error, out) := by
  rcases hkind with rfl | rfl <;>
    simp [sf.parse, sf.parse_field, hsp, hcol, branch_error, residual_error]

theorem parse_collection_ok (input : Slice U8) (kind : sf.FieldKind) (nodes out : Slice sf.Node)
    (start next stop : sf.Reader)
    (hkind : kind = .List ∨ kind = .Dictionary)
    (hsp : sf.Reader.spaces ⟨0#usize, 0#usize⟩ input = .ok start)
    (hcol : sf.Reader.collection start input nodes kind .Overwrite = .ok (.Ok (), next, out))
    (htrail : sf.Reader.spaces next input = .ok stop)
    (hend : stop.at = Slice.len input) :
    sf.parse input kind nodes = .ok (.Ok stop.used, out) := by
  rcases hkind with rfl | rfl <;>
    simp [sf.parse, sf.parse_field, hsp, hcol, branch_ok, htrail, hend]

end HttpsigInterface

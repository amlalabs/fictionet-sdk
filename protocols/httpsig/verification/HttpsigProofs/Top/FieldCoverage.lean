module

public import HttpsigProofs.Lemmas.Coverage
public import FictionetProtoHttpsig.Groups.signature_value_Combined
public import FictionetProtoHttpsig.Groups.signature_value_ByteMode
public import FictionetProtoHttpsig.Groups.signature_value_Combined
import all FictionetProtoHttpsig.Groups.signature_value_Combined
import all FictionetProtoHttpsig.Groups.signature_value_FieldOccurrences
import all FictionetProtoHttpsig.Groups.signature_value_write_binary_field_loop
import all FictionetProtoHttpsig.Groups.signature_value_write_field
import all FictionetProtoHttpsig.Groups.signature_value_write_request

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- Field names determine which occurrences contribute. Only matching
    occurrences require equal reads of their field values. -/
def FieldReadsAgree (fieldName : Slice U8) (fields : Slice signature.Field) (a b : Slice U8) : Prop :=
  ∀ (index : Usize) (field : signature.Field), Slice.index_usize fields index = .ok field →
    sf.Span.of field.name a = sf.Span.of field.name b ∧
    ∀ spelling, sf.Span.of field.name a = .ok (.Ok spelling) →
      signature.value.equal_ci spelling fieldName = .ok true →
      sf.Span.of field.value a = sf.Span.of field.value b

private theorem bind_agrees {α β : Type} (result : Result α) {f g : α → Result β}
    (next : ∀ x, result = .ok x → f x = g x) :
    (result >>= f) = (result >>= g) := by
  cases result with
  | ret value =>
    change Aeneas.Std.bind (.ok value) f = Aeneas.Std.bind (.ok value) g
    simpa only [bind_ok] using next value rfl
  | vis effect k =>
    cases effect with
    | fail error =>
      change Aeneas.Std.bind (.vis (.fail error) k) f = Aeneas.Std.bind (.vis (.fail error) k) g
      simp only [bind_vis]
      congr 1
      funext x
      exact x.elim
  | div =>
    change Aeneas.Std.bind .div f = Aeneas.Std.bind .div g
    simp only [bind_div]

private theorem combine_field_loop_agrees
    (fieldName : Slice U8) (fields : Slice signature.Field) (a b : Slice U8)
    (agree : FieldReadsAgree fieldName fields a b) (remaining : Nat)
    (out : Slice U8) (index : Usize) (occurrences : signature.value.FieldOccurrences) (written : Usize) (kind : Option sf.FieldKind)
    (position : index.val + remaining = fields.val.length) :
    signature.value.combine_fields_loop fieldName fields a out index occurrences written kind =
      signature.value.combine_fields_loop fieldName fields b out index occurrences written kind := by
  induction remaining generalizing out index occurrences written kind with
  | zero =>
    have last : index = Slice.len fields := by
      apply UScalar.eq_imp
      simpa using position
    conv_lhs => rw [signature.value.combine_fields_loop.eq_1]
    conv_rhs => rw [signature.value.combine_fields_loop.eq_1]
    simp only [last, ite_true]
  | succ remaining ih =>
    have inside : index.val < fields.val.length := by omega
    have notEnd : index ≠ Slice.len fields := by
      intro eq
      have h := congrArg UScalar.val eq
      have eqLength : index.val = fields.val.length := by simpa using h
      omega
    have cap := Slice.length_ineq fields
    obtain ⟨next, advance, value⟩ := returns
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextPos : next.val = index.val + 1 := value
    have rest (out : Slice U8) (occurrences : signature.value.FieldOccurrences) (written : Usize) (kind : Option sf.FieldKind) :=
      ih out next occurrences written kind (by omega)
    conv_lhs => rw [signature.value.combine_fields_loop.eq_1]
    conv_rhs => rw [signature.value.combine_fields_loop.eq_1]
    simp only [ite_eq_right notEnd]
    apply bind_agrees
    intro field fieldRun
    obtain ⟨nameAgree, valueAgree⟩ := agree index field fieldRun
    rw [nameAgree]
    apply bind_agrees
    intro r nameRun
    apply bind_agrees
    intro cf control
    cases cf with
    | Break _ => rfl
    | Continue spelling =>
      have read : r = .Ok spelling := by
        cases r with
        | Ok value =>
          obtain ⟨_, run, rfl⟩ := returns
            (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) value)
          have eq := Result.ok_injective (control.symm.trans run)
          cases eq
          rfl
        | Err error =>
          obtain ⟨_, run, rfl⟩ := returns
            (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := Slice U8) error)
          have eq := Result.ok_injective (control.symm.trans run)
          cases eq
      have selected : sf.Span.of field.name a = .ok (.Ok spelling) := by rw [nameAgree, nameRun, read]
      apply bind_agrees
      intro matched sameName
      cases matched with
      | false =>
        simp only [Bool.false_eq_true, ite_false, advance, bind_ok]
        exact rest out occurrences written kind
      | true =>
        simp only [ite_true, valueAgree spelling selected sameName]
        cases occurrences with
        | Absent =>
          simp only [signature.value.FieldOccurrences.is_absent, bind_ok, ite_true]
          apply bind_agrees
          intro raw _
          apply bind_agrees
          intro val _
          cases val with
          | Break _ => rfl
          | Continue value =>
            apply bind_agrees
            rintro ⟨part, back⟩ _
            apply bind_agrees
            rintro ⟨wrote, observed⟩ _
            apply bind_agrees
            intro result _
            cases result with
            | Break _ => rfl
            | Continue len =>
              apply bind_agrees
              intro stop _
              simp only [advance, bind_ok]
              exact rest (back observed) .Present stop field.structured
        | Present =>
          simp only [signature.value.FieldOccurrences.is_absent, bind_ok, Bool.false_eq_true, ite_false]
          apply bind_agrees
          intro separator _
          apply bind_agrees
          rintro ⟨placed, continued, afterSep⟩ _
          apply bind_agrees
          intro status _
          cases status with
          | Break _ => rfl
          | Continue _ =>
            apply bind_agrees
            intro raw _
            apply bind_agrees
            intro val _
            cases val with
            | Break _ => rfl
            | Continue value =>
              apply bind_agrees
              rintro ⟨part, back⟩ _
              apply bind_agrees
              rintro ⟨wrote, observed⟩ _
              apply bind_agrees
              intro result _
              cases result with
              | Break _ => rfl
              | Continue len =>
                apply bind_agrees
                intro stop _
                simp only [advance, bind_ok]
                exact rest (back observed) .Present stop kind

/-- Changing the octets of an unselected field occurrence in the same field
    layout leaves the translated ordinary field combination result unchanged. -/
theorem combine_fields_covered_reads (fieldName : Slice U8) (fields : Slice signature.Field)
    (a b out : Slice U8) (agree : FieldReadsAgree fieldName fields a b) :
    signature.value.combine_fields fieldName fields a out =
      signature.value.combine_fields fieldName fields b out := by
  exact combine_field_loop_agrees fieldName fields a b agree fields.val.length
    out 0#usize .Absent 0#usize none (by simp)

private theorem binary_field_loop_agrees
    (fieldName : Slice U8) (fields : Slice signature.Field) (a b : Slice U8)
    (agree : FieldReadsAgree fieldName fields a b) (remaining : Nat)
    (scratch out : Slice U8) (index pos : Usize)
    (position : index.val + remaining = fields.val.length) :
    signature.value.write_binary_field_loop fieldName fields a scratch out index pos =
      signature.value.write_binary_field_loop fieldName fields b scratch out index pos := by
  induction remaining generalizing scratch out index pos with
  | zero =>
    have last : index = Slice.len fields := by
      apply UScalar.eq_imp
      simpa using position
    conv_lhs => rw [signature.value.write_binary_field_loop.eq_1]
    conv_rhs => rw [signature.value.write_binary_field_loop.eq_1]
    simp only [last, ite_true]
  | succ remaining ih =>
    have inside : index.val < fields.val.length := by omega
    have notEnd : index ≠ Slice.len fields := by
      intro eq
      have h := congrArg UScalar.val eq
      have eqLength : index.val = fields.val.length := by simpa using h
      omega
    have cap := Slice.length_ineq fields
    obtain ⟨next, advance, value⟩ := returns
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextPos : next.val = index.val + 1 := value
    have rest (scratch out : Slice U8) (pos : Usize) :=
      ih scratch out next pos (by omega)
    conv_lhs => rw [signature.value.write_binary_field_loop.eq_1]
    conv_rhs => rw [signature.value.write_binary_field_loop.eq_1]
    simp only [ite_eq_right notEnd]
    apply bind_agrees
    intro field fieldRun
    obtain ⟨nameAgree, valueAgree⟩ := agree index field fieldRun
    rw [nameAgree]
    apply bind_agrees
    intro r nameRun
    apply bind_agrees
    intro cf control
    cases cf with
    | Break _ => rfl
    | Continue spelling =>
      have read : r = .Ok spelling := by
        cases r with
        | Ok value =>
          obtain ⟨_, run, rfl⟩ := returns
            (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) value)
          have eq := Result.ok_injective (control.symm.trans run)
          cases eq
          rfl
        | Err error =>
          obtain ⟨_, run, rfl⟩ := returns
            (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := Slice U8) error)
          have eq := Result.ok_injective (control.symm.trans run)
          cases eq
      have selected : sf.Span.of field.name a = .ok (.Ok spelling) := by rw [nameAgree, nameRun, read]
      apply bind_agrees
      intro matched sameName
      cases matched with
      | false =>
        simp only [Bool.false_eq_true, ite_false, advance, bind_ok]
        exact rest scratch out pos
      | true =>
        simp only [ite_true, valueAgree spelling selected sameName]
        by_cases first : pos = 0#usize
        on_goal 1 =>
          have opening : (pos != 0#usize) = false := by simp [first]
          simp only [opening, Bool.false_eq_true, ite_false]
        on_goal 2 =>
          have afterFirst : (pos != 0#usize) = true := bne_iff_ne.mpr first
          simp only [afterFirst, ite_true]
          apply bind_agrees
          intro separator _
          apply bind_agrees
          rintro ⟨placed, afterSep, nextPos⟩ _
          apply bind_agrees
          intro status _
          cases status
          case Break => rfl
        all_goals
          apply bind_agrees
          intro raw _
          apply bind_agrees
          intro fromSpan _
          cases fromSpan with
          | Break _ => rfl
          | Continue value =>
            apply bind_agrees
            rintro ⟨normalized, afterNormalize⟩ _
            apply bind_agrees
            intro checked _
            cases checked with
            | Break _ => rfl
            | Continue length =>
              apply bind_agrees
              intro bytes _
              apply bind_agrees
              rintro ⟨space, back⟩ _
              apply bind_agrees
              rintro ⟨written, observed⟩ _
              apply bind_agrees
              intro result _
              cases result with
              | Break _ => rfl
              | Continue len =>
                apply bind_agrees
                intro offset _
                simp only [advance, bind_ok]
                exact rest afterNormalize (back observed) offset

/-- Binary serialization depends on the field names and the matching values
    in the shared field layout. Its complete result includes both buffers. -/
theorem write_binary_field_covered_reads
    (fieldName : Slice U8) (fields : Slice signature.Field)
    (a b scratch out : Slice U8) (agree : FieldReadsAgree fieldName fields a b) :
    signature.value.write_binary_field fieldName fields a scratch out =
      signature.value.write_binary_field fieldName fields b scratch out := by
  exact binary_field_loop_agrees fieldName fields a b agree fields.val.length
    scratch out 0#usize 0#usize (by simp)

/-- Only field-name reads and matching value reads matter to a covered field.
    The field metadata and the header/trailer ranges are shared. -/
theorem write_field_covered_reads
    (fieldName key : Slice U8) (flags : U8) (messageFields : signature.Fields)
    (left right : signature.Context) (scratch : signature.Scratch) (out : Slice U8)
    (geometry : left.fields = right.fields)
    (agree : ∀ range selected, signature.value.selected_fields right.fields range = .ok (.Ok selected) →
      FieldReadsAgree fieldName selected left.bytes right.bytes) :
    signature.value.write_field fieldName key flags messageFields left scratch out =
      signature.value.write_field fieldName key flags messageFields right scratch out := by
  unfold signature.value.write_field
  rw [geometry]
  apply bind_agrees
  intro trailerMask _
  apply bind_agrees
  intro range _
  apply bind_agrees
  intro selected selectedRun
  apply bind_agrees
  intro flow flowRun
  cases flow with
  | Break _ => rfl
  | Continue fields =>
    have read : selected = .Ok fields := by
      cases selected with
      | Ok val =>
        obtain ⟨_, run, rfl⟩ := returns
          (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := signature.Error) val)
        have eq := Result.ok_injective (flowRun.symm.trans run)
        cases eq
        rfl
      | Err error =>
        obtain ⟨_, run, rfl⟩ := returns
          (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := Slice signature.Field) error)
        have eq := Result.ok_injective (flowRun.symm.trans run)
        cases eq
    have selectedFields := agree range fields (read ▸ selectedRun)
    apply bind_agrees
    intro binaryMask _
    split
    · rw [write_binary_field_covered_reads fieldName fields left.bytes right.bytes scratch.bytes out
        selectedFields]
    · apply bind_agrees
      intro structuredMask _
      apply bind_agrees
      intro activeMask _
      split
      · rw [combine_fields_covered_reads fieldName fields left.bytes right.bytes out selectedFields]
      · rw [combine_fields_covered_reads fieldName fields left.bytes right.bytes scratch.bytes selectedFields]

/-- A field component selected from a request depends on that field's reads
    under ordinary, structured, dictionary-member, and binary processing. -/
theorem request_field_write_covered_reads
    (fieldName key : Slice U8) (flags : U8) (request : signature.Request)
    (left right : signature.Context) (scratch : signature.Scratch) (out : Slice U8)
    (classified : signature.derived fieldName = .ok .Field)
    (geometry : left.fields = right.fields)
    (agree : ∀ range selected, signature.value.selected_fields right.fields range = .ok (.Ok selected) →
      FieldReadsAgree fieldName selected left.bytes right.bytes) :
    signature.value.write_request fieldName key flags request left scratch out =
      signature.value.write_request fieldName key flags request right scratch out := by
  simp only [signature.value.write_request, classified, bind_ok]
  exact write_field_covered_reads fieldName key flags request.fields left right scratch out geometry agree

end HttpsigInterface

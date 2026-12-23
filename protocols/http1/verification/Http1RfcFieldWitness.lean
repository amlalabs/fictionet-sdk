import Http1RfcField
import Http1RfcStartWitness
import Http1BridgeLines

/-! # Witnesses and mutants for the field-line and field-section theorems

The field line `a:b` (one row over the octets `a:b`) for the theorems of
`Http1RfcField`, and the refutation of each theorem with one translated
function broken. The acceptance file checks them; nothing else imports this
module. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc.Witness

/-- `a:b` -/
def lineAB : Slice U8 := slice [97#u8, 58#u8, 98#u8] (by simp; scalar_tac)

/-- The row of the line `a:b`, marked clean, as the lines scanner leaves it. -/
def rowAB : http1.lines.Row := { http1.lines.Row.EMPTY with «end» := 3#u32, clean := true }

/-- The row table holding `rowAB`. -/
def rowsAB : Slice http1.lines.Row :=
  ⟨_, Aeneas.Data.ListN.ListN.fromList [rowAB], by simp; scalar_tac⟩

theorem rowsAB_val : rowsAB.val = [rowAB] := Aeneas.Data.ListN.ListN.from_to_inverse

theorem rowAB_start : rowAB.start.val = 0 := by simp [rowAB, Http1BridgeLines.row_EMPTY_eq]

theorem rowAB_end : rowAB.end.val = 3 := rfl

/-- The octets of `a:b`, as the spec reads them. -/
def octetsAB : Bytes := [97, 58, 98]

theorem lineAB_octets :
    ((lineAB.val.take rowAB.end.val).drop rowAB.start.val).map (fun b : U8 => UInt8.ofNat b.val) =
      octetsAB := by
  rw [lineAB, slice_val, rowAB_start, rowAB_end]; decide

theorem strict_lines : StrictLines strictChoices := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem lineAB_field : RecvFieldLine strictChoices octetsAB ⟨[97], [98]⟩ :=
  (parseFieldLine_iff strictChoices rfl rfl _ _).mpr (by decide)

theorem lineAB_clean : rowAB.clean = (((lineAB.val.take rowAB.end.val).drop rowAB.start.val).map
    (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) := by
  rw [lineAB_octets]; decide

theorem lineAB_bounds : rowAB.start.val ≤ rowAB.end.val ∧ rowAB.end.val ≤ lineAB.val.length := by
  rw [lineAB, slice_val, rowAB_start, rowAB_end]; decide

theorem sectionAB : RecvFieldSection strictChoices true false [octetsAB] [⟨[97], [98]⟩] :=
  (recvFieldSection_strict_iff strictChoices strict_lines true _ _).mpr (by decide)

theorem rowsAB_rows : ∀ k, k < (1#usize).val → ∃ row, rowsAB.val[k]? = some row ∧
    row.start.val ≤ row.end.val ∧ row.end.val ≤ lineAB.val.length ∧
    [octetsAB][k]? = some (((lineAB.val.take row.end.val).drop row.start.val).map
      (fun b : U8 => UInt8.ofNat b.val)) ∧
    row.clean = (((lineAB.val.take row.end.val).drop row.start.val).map
      (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) := by
  intro k hk
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0
  refine ⟨rowAB, by rw [rowsAB_val]; rfl, lineAB_bounds.1, lineAB_bounds.2, ?_, lineAB_clean⟩
  rw [lineAB_octets]; rfl

theorem rowsAB_length : (1#usize).val ≤ rowsAB.val.length := by
  rw [rowsAB_val]; decide

/-- `field_line_recv` with a reader that finds no field line anywhere: `a:b`
would not be one. -/
theorem field_line_refuted
    (claim : ∀ (sec : Slice U8) (row : http1.lines.Row) (ch : Choices),
      ch.nul = .reject → ch.otherCtl = .reject →
      row.start.val ≤ row.end.val → row.end.val ≤ sec.val.length →
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) →
      ∃ sh row', (fun (_ : Slice U8) (r : http1.lines.Row) =>
          (ok (http1.field.Shape.Bad, r) : Result (http1.field.Shape × http1.lines.Row))) sec row =
          ok (sh, row') ∧
        ((∃ f, RecvFieldLine ch (((sec.val.take row.end.val).drop row.start.val).map
          (fun b : U8 => UInt8.ofNat b.val)) f) ↔ sh = .Field) ∧
        ∀ f, RecvFieldLine ch (((sec.val.take row.end.val).drop row.start.val).map
            (fun b : U8 => UInt8.ofNat b.val)) f →
          row'.start = row.start ∧ row'.end = row.end ∧
          row.start.val ≤ row'.name_end.val ∧ row'.name_end.val ≤ row'.value_start.val ∧
          row'.value_start.val ≤ row'.value_end.val ∧ row'.value_end.val ≤ row.end.val ∧
          f.name = ((sec.val.take row'.name_end.val).drop row.start.val).map
            (fun b : U8 => UInt8.ofNat b.val) ∧
          f.value = ((sec.val.take row'.value_end.val).drop row'.value_start.val).map
            (fun b : U8 => UInt8.ofNat b.val)) : False := by
  obtain ⟨sh, row', h, hiff, -⟩ := claim lineAB rowAB strictChoices rfl rfl lineAB_bounds.1
    lineAB_bounds.2 lineAB_clean
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [lineAB_octets] at hiff
  cases hiff.mp ⟨_, lineAB_field⟩

end Http1Rfc.Witness

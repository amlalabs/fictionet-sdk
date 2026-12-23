import Http1RfcFieldFold
import Http1RfcFieldWitness

/-! # Witness for the field section with obs-fold replaced

The section `a:b CRLF SP c CRLF` (two rows, the second a continuation line)
for `field_section_fold_recv`. The acceptance file checks it; nothing else
imports this module. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc.Witness

/-- `a:b` CRLF SP `c` CRLF -/
def foldSec : Slice U8 :=
  slice [97#u8, 58#u8, 98#u8, 13#u8, 10#u8, 32#u8, 99#u8, 13#u8, 10#u8] (by simp; scalar_tac)

/-- The row of `a:b`, marked clean, as the lines scanner leaves it. -/
def foldRow0 : http1.lines.Row := { http1.lines.Row.EMPTY with «end» := 3#u32, clean := true }

/-- The row of SP `c`, marked clean. -/
def foldRow1 : http1.lines.Row :=
  { http1.lines.Row.EMPTY with start := 5#u32, «end» := 7#u32, clean := true }

/-- The row table holding both rows. -/
def foldRows : Slice http1.lines.Row :=
  ⟨_, Aeneas.Data.ListN.ListN.fromList [foldRow0, foldRow1], by simp; scalar_tac⟩

theorem foldRows_val : foldRows.val = [foldRow0, foldRow1] :=
  Aeneas.Data.ListN.ListN.from_to_inverse

/-- The two lines, as the spec reads them. -/
def foldLines : List Bytes := [[97, 58, 98], [32, 99]]

theorem foldRow0_start : foldRow0.start.val = 0 := by simp [foldRow0, Http1BridgeLines.row_EMPTY_eq]

theorem foldRow0_next : foldRow0.next.val = 0 := by simp [foldRow0, Http1BridgeLines.row_EMPTY_eq]

theorem foldRow1_next : foldRow1.next.val = 0 := by simp [foldRow1, Http1BridgeLines.row_EMPTY_eq]

theorem foldRow0_end : foldRow0.end.val = 3 := rfl

theorem foldRow1_start : foldRow1.start.val = 5 := rfl

theorem foldRow1_end : foldRow1.end.val = 7 := rfl

theorem two_val : (2#usize : Usize).val = 2 := by simp

theorem foldRows_length : (2#usize).val ≤ foldRows.val.length := by
  rw [foldRows_val, two_val]
  decide

theorem foldRows_rows : ∀ k, k < (2#usize).val → ∃ row, foldRows.val[k]? = some row ∧
    row.start.val ≤ row.end.val ∧ row.end.val < foldSec.val.length ∧
    foldSec.val[row.end.val]? = some 13#u8 ∧ row.next.val = 0 ∧
    foldLines[k]? = some (((foldSec.val.take row.end.val).drop row.start.val).map
      (fun b : U8 => UInt8.ofNat b.val)) ∧
    row.clean = (((foldSec.val.take row.end.val).drop row.start.val).map
      (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) := by
  intro k hk
  rw [two_val] at hk
  rw [foldRows_val, foldSec, slice_val]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · refine ⟨foldRow0, rfl, ?_⟩
    rw [foldRow0_start, foldRow0_end, foldRow0_next]
    decide
  · refine ⟨foldRow1, rfl, ?_⟩
    rw [foldRow1_start, foldRow1_end, foldRow1_next]
    decide

theorem foldRows_apart : ∀ k, k + 1 < (2#usize).val → ∃ row row', foldRows.val[k]? = some row ∧
    foldRows.val[k + 1]? = some row' ∧ row.end.val + 2 ≤ row'.start.val := by
  intro k hk
  rw [two_val] at hk
  rcases (by omega : k = 0) with rfl
  refine ⟨foldRow0, foldRow1, by rw [foldRows_val]; rfl, by rw [foldRows_val]; rfl, ?_⟩
  rw [foldRow0_end, foldRow1_start]

theorem foldSec_big : foldSec.val.length + 2 ≤ Usize.max := by
  rw [foldSec, slice_val]
  simp only [List.length_cons, List.length_nil]
  scalar_tac

/-- The spec reads the two lines as one field, `a: b c`, with the obs-fold
replaced by one SP. -/
theorem foldSection :
    RecvFieldSection strictChoices true true foldLines [⟨[97], [98, 32, 99]⟩] :=
  parseFieldsFold_sound strictChoices strict_lines true _ _ (by decide)

/-- With no obs-fold allowed the spec reads no section from the two lines. -/
theorem foldLines_strict (fs : List Field) :
    ¬ RecvFieldSection strictChoices true false foldLines fs := by
  rw [recvFieldSection_strict_iff strictChoices strict_lines true _ _]
  intro h
  have : parseFieldsStrict foldLines = none := by decide
  rw [this] at h
  cases h

end Http1Rfc.Witness

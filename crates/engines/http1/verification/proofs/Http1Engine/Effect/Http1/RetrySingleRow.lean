import Http1Engine.Effect.Http1.RetryWrittenChecks
import Http1SendTokenList

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender.SingleRow

private theorem ows (bytes : Slice U8) (c : http1.field.Cursor) :
    ∃ space i, http1.field.Cursor.ows c bytes = ok (space, { c with «at» := i }) ∧
      c.at.val ≤ i.val := by
  obtain ⟨line, view⟩ := part bytes 0#usize c.end
  obtain ⟨n, count, size⟩ := spaces_spec line c.at
  have fits : c.at.val + n.val ≤ Usize.max := by
    have bound := CodecInputProofs.cnt_le wsByte (line.val.drop c.at.val)
    rw [List.length_drop] at bound
    scalar_tac
  simp only [http1.field.Cursor.ows, view, count, lift, bind_ok]
  exact ⟨_, _, rfl, by rw [wadd_val _ _ fits]; omega⟩

variable {M : Type} (inst : http1.field.Member M) (cost : M → Nat)

/-- A successful member advances within the same row. Charge one
extra byte for the comma that must precede another member. -/
def Reads (bytes : Slice U8) : Prop :=
  ∀ (m : M) (rows : Slice http1.lines.Row) (c : http1.field.Cursor),
    c.next = 0#usize → c.at.val < bytes.val.length → cost m ≤ c.at.val →
    ∃ result, inst.member m bytes rows c = ok result ∧
      (result.1 = true → c.at.val < result.2.2.at.val ∧ result.2.2.next = 0#usize ∧
        cost result.2.1 ≤ result.2.2.at.val + 1)

private theorem loop {bytes : Slice U8} (read : Reads inst cost bytes)
    (rows : Slice http1.lines.Row) (m : M) (sender : Bool) (c : http1.field.Cursor)
    (last : c.next = 0#usize) (valid first open_ bound going : Bool)
    (budget : cost m ≤ c.at.val + (if open_ then 0 else 1)) :
    ∃ result, http1.field.list_loop inst bytes rows m sender c valid first open_ bound going =
      ok result ∧ (result.1 = true → cost result.2 ≤ Usize.max + 1) := by
  have fits : cost m ≤ Usize.max + 1 := by split at budget <;> scalar_tac
  cases going with
  | false => exact ⟨_, Field.list_loop_stop .., fun _ => fits⟩
  | true =>
    obtain ⟨space, i, skip, le⟩ := ows bytes c
    rw [Field.list_loop_eq _ _ _ _ _ _ _ _ _ _ _ _ skip]
    simp only [http1.field.Cursor.peek,
      show (c.next != 0#usize) = false by simp [last], Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i inside
      obtain ⟨b, byte, _⟩ := at_spec bytes i
      rw [byte, bind_ok]
      split
      · exact ⟨_, Field.list_loop_stop .., fun _ => fits⟩
      rename_i more
      have fit : i.val < bytes.val.length := by
        by_contra outside
        apply more
        rw [Field.end_eq]
        exact Result.ok_injective (byte.symm.trans (at_ge bytes i (by omega)))
      split
      · simp only [http1.field.Cursor.bump, inside, ↓reduceIte, lift, bind_ok]
        have step := wadd_val i 1#usize (by scalar_tac)
        exact loop read rows m sender { c with «at» := core.num.Usize.wrapping_add i 1#usize }
          last _ _ _ _ _ (by simp [step]; split at budget <;> omega)
      split
      · rename_i allowed
        have available : cost m ≤ i.val := by
          have yes := (Bool.and_eq_true _ _ |>.mp allowed).1
          simp [yes] at budget
          omega
        refine (read m rows { c with «at» := i } last fit available).elim fun result spec => ?_
        obtain ⟨ran, after⟩ := spec
        obtain ⟨okMember, next, pos⟩ := result
        simp only [ran, bind_ok, uncurry_apply_pair]
        cases okMember with
        | false => exact ⟨_, Field.list_loop_stop .., by simp⟩
        | true =>
          obtain ⟨gt, final, size⟩ := after rfl
          dsimp only at gt
          exact loop read rows next sender pos final true false false true true size
      · exact ⟨_, Field.list_loop_stop .., fun _ => fits⟩
    · rw [bind_ok, ite_eq_left rfl]
      exact ⟨_, Field.list_loop_stop .., fun _ => fits⟩
termination_by Usize.max - c.at.val
decreasing_by all_goals scalar_tac

abbrev table (bytes : Slice U8) := Array.make 1#usize [Http1Rfc.SendTokenList.oneRow bytes]

theorem make (bytes : Slice U8) : http1.send.single_row bytes = ok (table bytes) := by
  simp only [http1.send.single_row, table, Http1Rfc.SendTokenList.oneRow, lift, bind_ok]

theorem read_row (bytes : Slice U8) :
    http1.lines.row (table bytes).to_slice (core.num.Usize.wrapping_sub 1#usize 1#usize) =
      ok (Http1Rfc.SendTokenList.oneRow bytes) := by
  rw [Http1BridgeLines.row_spec, wsub_val _ _ (by decide)]
  rfl

theorem last_row (bytes : Slice U8) :
    (UScalar.cast .Usize (Http1Rfc.SendTokenList.oneRow bytes).next : Usize) = 0#usize := by
  apply UScalar.eq_of_val_eq
  rw [Head.cast32]
  simp [Http1Rfc.SendTokenList.oneRow, Http1BridgeLines.row_EMPTY_eq]

theorem list {bytes : Slice U8} (read : Reads inst cost bytes) (m : M) (empty : cost m = 0)
    (sender : Bool) :
    ∃ result, http1.field.list inst bytes (table bytes).to_slice 1#usize m sender = ok result ∧
      (result.1 = true → cost result.2 ≤ Usize.max + 1) := by
  simp only [http1.field.list, http1.field.Cursor.new, http1.field.Cursor.line,
    read_row, bind_ok, lift, show ¬ (1#usize : Usize) = 0#usize by decide, ↓reduceIte]
  exact loop inst cost read _ _ _ _ (last_row bytes) _ _ _ _ _ (by rw [empty]; exact Nat.zero_le _)

end Http1EnginePorts.Sender.SingleRow

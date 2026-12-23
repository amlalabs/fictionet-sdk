import TcpLayer.Effect.Conn.InUse
import StorageLaws
import FictionetLayerTcp.Groups.Owed
import FictionetLayerTcp.Groups.Prepared
import FictionetLayerTcp.Groups.stream_Tcp_in_use_loop

/-! `Tcp.in_use` answers false exactly when no reset waits in the ring and no row is in use. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp Machines.Storage

set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "rowInUse" => user.Conn.in_use mem.coreconvertAsRefSelf_BufferSliceU8Inst
  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
  mem.coreconvertAsMutSelf_RunsSliceRunInst

theorem Tcp.in_use_loop_false_iff (rows : RowsLawful rowOps) (t : R) (count : Usize) (left : Nat) :
    ∀ at_ : Usize, count.val - at_.val = left →
      (stream.Tcp.in_use_loop mem t count at_ = ok false ↔
        ∀ (i : Usize) row, at_.val ≤ i.val → i.val < count.val → (rowOps).row t i = ok (some row) →
          rowInUse row = ok false) := by
  induction left with
  | zero =>
    intro at_ gap
    rw [stream.Tcp.in_use_loop.eq_def]
    have done : ¬ at_ < count := by intro h; have : at_.val < count.val := h; omega
    simp only [done, ↓reduceIte, true_iff]
    intro i row low high; omega
  | succ left ih =>
    intro at_ gap
    have inside : at_ < count := by change at_.val < count.val; omega
    have room : at_.val + (1#usize : Usize).val ≤ Usize.max := by
      have := count.hBounds; have : at_.val < count.val := inside; scalar_tac
    obtain ⟨next, advance, value⟩ := Library.ok_of_spec (Usize.add_spec room)
    have value : next.val = at_.val + 1 := value
    have rest := ih next (by omega)
    obtain ⟨o, _, read, _⟩ := rows.1 t at_
    rw [stream.Tcp.in_use_loop.eq_def]
    simp only [inside, ↓reduceIte, read, Std.bind_ok]
    have split_ : ∀ {i : Usize}, at_.val ≤ i.val → i = at_ ∨ next.val ≤ i.val := by
      intro i low
      by_cases same : i.val = at_.val
      · exact Or.inl (UScalar.eq_of_val_eq same)
      · exact Or.inr (by omega)
    cases o with
    | none =>
      simp only [advance, Std.bind_ok]
      rw [rest]
      refine ⟨fun all i row low high present => ?_, fun all i row low high present => all i row (by omega) high present⟩
      rcases split_ low with rfl | later
      · rw [read] at present; cases Library.ok_inj present
      · exact all i row later high present
    | some row =>
      obtain ⟨b, used⟩ := Conn.in_use_answers mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row
      simp only [used, Std.bind_ok]
      cases b with
      | true =>
        simp only [↓reduceIte]
        refine ⟨fun h => (by cases Library.ok_inj h), fun all => ?_⟩
        have := all at_ row (Nat.le_refl _) inside read
        rw [used] at this
        exact this
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, advance, Std.bind_ok]
        rw [rest]
        refine ⟨fun all i other low high present => ?_, fun all i other low high present => all i other (by omega) high present⟩
        rcases split_ low with rfl | later
        · rw [read] at present
          cases Library.ok_inj present
          exact used
        · exact all i other later high present

theorem Tcp.in_use_false_iff (rows : RowsLawful rowOps) {s : fictionet_layer_tcp.Tcp M B E R O} {count : Usize}
    (counted : (rowOps).count s.rows = ok count) :
    stream.Tcp.in_use mem s = ok false ↔
      s.owed_len = 0#usize ∧ ∀ (i : Usize) row, i.val < count.val → (rowOps).row s.rows i = ok (some row) →
        rowInUse row = ok false := by
  unfold stream.Tcp.in_use
  by_cases owed : s.owed_len > 0#usize
  · have : s.owed_len ≠ 0#usize := by intro h; rw [h] at owed; scalar_tac
    simp [owed, this]
  · have : s.owed_len = 0#usize := by scalar_tac
    rw [ite_eq_right owed, counted, Std.bind_ok, and_iff_right this]
    rw [Tcp.in_use_loop_false_iff mem rows s.rows count _ 0#usize rfl]
    exact ⟨fun all i row high => all i row (Nat.zero_le _) high, fun all i row _ high => all i row high⟩

/-- The call answers on every table. -/
theorem Tcp.in_use_loop_answers (rows : RowsLawful rowOps) (t : R) (count : Usize) (left : Nat) :
    ∀ at_ : Usize, count.val - at_.val = left → ∃ b, stream.Tcp.in_use_loop mem t count at_ = ok b := by
  induction left with
  | zero =>
    intro at_ gap
    rw [stream.Tcp.in_use_loop.eq_def]
    have done : ¬ at_ < count := by intro h; have : at_.val < count.val := h; omega
    exact ⟨false, by simp only [done, ↓reduceIte]⟩
  | succ left ih =>
    intro at_ gap
    have inside : at_ < count := by change at_.val < count.val; omega
    have room : at_.val + (1#usize : Usize).val ≤ Usize.max := by
      have := count.hBounds; have : at_.val < count.val := inside; scalar_tac
    obtain ⟨next, advance, value⟩ := Library.ok_of_spec (Usize.add_spec room)
    have value : next.val = at_.val + 1 := value
    obtain ⟨b, rest⟩ := ih next (by omega)
    obtain ⟨o, _, read, _⟩ := rows.1 t at_
    rw [stream.Tcp.in_use_loop.eq_def]
    simp only [inside, ↓reduceIte, read, Std.bind_ok]
    cases o with
    | none => exact ⟨b, by simp only [advance, Std.bind_ok, rest]⟩
    | some row =>
      obtain ⟨used, answered⟩ := Conn.in_use_answers mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row
      cases used with
      | true => exact ⟨true, by simp only [answered, Std.bind_ok, ↓reduceIte]⟩
      | false =>
        exact ⟨b, by simp only [answered, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, advance, rest]⟩

theorem Tcp.in_use_answers (rows : RowsLawful rowOps) {s : fictionet_layer_tcp.Tcp M B E R O} {count : Usize}
    (counted : (rowOps).count s.rows = ok count) : ∃ b, stream.Tcp.in_use mem s = ok b := by
  unfold stream.Tcp.in_use
  by_cases owed : s.owed_len > 0#usize
  · exact ⟨true, by simp [owed]⟩
  · rw [ite_eq_right owed, counted, Std.bind_ok]
    exact Tcp.in_use_loop_answers mem rows s.rows count _ 0#usize rfl

/-- The call reads the rows and the length of the ring only. -/
theorem Tcp.in_use_congr {s s' : fictionet_layer_tcp.Tcp M B E R O} (rows : s'.rows = s.rows)
    (owed : s'.owed_len = s.owed_len) : stream.Tcp.in_use mem s' = stream.Tcp.in_use mem s := by
  unfold stream.Tcp.in_use; rw [rows, owed]

end TcpEffect

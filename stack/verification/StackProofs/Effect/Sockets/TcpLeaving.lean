import FictionetStack.Groups.sockets_tcp_TcpSockets_leaving
import Library
import FictionetStack.Groups.sockets_tcp_TcpSockets_any_leaving_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_rows

/-! `TcpSockets.leaving` and `any_leaving`, the one place proofs read them: whether an entry names a
removed socket whose row still owes something, and whether one of the first `rows` entries does. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The socket of the entry was removed and its row is not over. -/
def isLeaving (e : sockets.TcpEntry) : Bool :=
  match e.state with
  | .Leaving => true
  | .Free | .Named => false

variable {s : sockets.tcp.TcpSockets TM TE B G C O} {es : Slice sockets.TcpEntry}

private theorem leaving_eq
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref s.entries = ok es) (i : Usize) :
    sockets.tcp.TcpSockets.leaving tcp s i = ok (es[i]?.any isLeaving) := by
  unfold sockets.tcp.TcpSockets.leaving
  simp only [read, core.slice.Slice.get, Std.bind_ok]
  cases here : es[i]? with
  | none => simp_all
  | some e => cases state : e.state <;> simp_all [isLeaving]

/-- The entry at `i` is asked; a place past the slice is leaving nothing. -/
theorem tcpSockets_leaving_iff {i : Usize} {gone : Bool} :
    sockets.tcp.TcpSockets.leaving tcp s i = ok gone ↔
      ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref s.entries = ok es ∧
        gone = es[i]?.any isLeaving := by
  constructor
  · intro run
    have native := run
    unfold sockets.tcp.TcpSockets.leaving at native
    obtain ⟨es, read, _⟩ := Library.bind_ok_inv native
    exact ⟨es, read, Library.ok_inj (run.symm.trans (leaving_eq read i))⟩
  · rintro ⟨es, read, rfl⟩
    exact leaving_eq read i

private theorem any_leaving_loop_eq
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref s.entries = ok es) (rows : Usize) :
    ∀ (left : Nat) (i : Usize), rows.val - i.val = left →
      sockets.tcp.TcpSockets.any_leaving_loop tcp s rows i =
        ok (((es.val.take rows.val).drop i.val).any isLeaving) := by
  intro left
  induction left with
  | zero =>
    intro i over
    rw [sockets.tcp.TcpSockets.any_leaving_loop.eq_def, ite_eq_right (by scalar_tac),
      List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
    rfl
  | succ left ih =>
    intro i more
    have inside : i.val < rows.val := by omega
    obtain ⟨next, add, step⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have step : next.val = i.val + 1 := by simpa using step
    rw [sockets.tcp.TcpSockets.any_leaving_loop.eq_def, ite_eq_left (by scalar_tac), leaving_eq read,
      Std.bind_ok]
    have rest := ih next (by omega)
    by_cases there : i.val < es.val.length
    · have taken : i.val < (es.val.take rows.val).length := by rw [List.length_take]; omega
      have here : es[i]? = some es.val[i.val] := by simp [there]
      rw [List.drop_eq_getElem_cons taken, List.any_cons, List.getElem_take, here, Option.any_some]
      cases isLeaving es.val[i.val] with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, add, Std.bind_ok, Bool.false_or, rest, step]
    · have none_ : es[i]? = none := by simp; omega
      rw [none_, Option.any_none, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, add, Std.bind_ok, rest, step]
      rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]

/-- One of the entries, one for each row of the layer, is leaving. With no row nothing is read. -/
theorem tcpSockets_any_leaving_iff {any : Bool} :
    sockets.tcp.TcpSockets.any_leaving tcp s = ok any ↔
      ∃ rows, sockets.tcp.TcpSockets.rows tcp s = ok rows ∧
        ((rows.val = 0 ∧ any = false) ∨
          ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref s.entries = ok es ∧
            any = (es.val.take rows.val).any isLeaving) := by
  unfold sockets.tcp.TcpSockets.any_leaving
  constructor
  · intro run
    obtain ⟨rows, count, run⟩ := Library.bind_ok_inv run
    refine ⟨rows, count, ?_⟩
    have native := run
    rw [sockets.tcp.TcpSockets.any_leaving_loop.eq_def] at native
    split at native
    · obtain ⟨_, first, _⟩ := Library.bind_ok_inv native
      obtain ⟨es, read, _⟩ := tcpSockets_leaving_iff.mp first
      exact .inr ⟨es, read, Library.ok_inj (run.symm.trans (any_leaving_loop_eq read rows _ 0#usize rfl))⟩
    · exact .inl ⟨by scalar_tac, (Library.ok_inj native).symm⟩
  · rintro ⟨rows, count, ⟨none_, rfl⟩ | ⟨es, read, rfl⟩⟩
    · rw [count, Std.bind_ok, sockets.tcp.TcpSockets.any_leaving_loop.eq_def, ite_eq_right (by scalar_tac)]
    · rw [count, Std.bind_ok, any_leaving_loop_eq read rows _ 0#usize rfl]
      rfl

end StackEffect

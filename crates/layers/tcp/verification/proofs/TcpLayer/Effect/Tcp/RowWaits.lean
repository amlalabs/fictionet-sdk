import CoreProofs.Lemmas.Loop.Admissible
import FictionetLayerTcp.Groups.Tcp_row_waits_loop
import StorageLaws
import TcpLayer.Effect.Tcp.ChosenOwed
import TcpLayer.Effect.Tcp.OwedAt
import TcpLayer.Effect.Tcp.SameEnds

/-! # `Tcp::row_waits`, the one place proofs read it

Whether the row waits for a reply that was owed between its ends when it opened (`NoneMarked`).
It answers for every queue that lies in its storage, and reads of the rows only
that one's ends and state. In TIME-WAIT a row waits for none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (OwedRing owedAt)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s : Tcp M Bf Rn Rw Ow}

/-- From the place `n` of the queue on, no reply between such ends is marked. -/
structure NoneMarked (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (E : conn.Ends → Prop) (n : Nat) (s : Tcp M Bf Rn Rw Ow) : Prop where
  ring : OwedRing lw s
  unmarked : ∀ ⦃k item⦄, n ≤ k → k < s.owed_len.val → owedAt lw s k = some item → E item.ends → item.goes_first = false

/-- Whether a reply between `ends` from the `nth` on is marked. -/
private abbrev owedFrom (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends)
    (nth : Usize) : Result Bool :=
  Tcp.row_waits_loop mem s.rows s.owed s.owed_start s.owed_len s.owed_behind s.reply_last s.key
    s.cookies s.cookie_sent_at s.generation s.turn s.prepared s.built s.reports_owed s.advice_owed
    s.too_big s.device_mtu s.micros s.deferred_mask s.deferred_at s.text_untimed s.clock s.flows ends nth

private theorem loop_total (ring : OwedRing lw s) (ends : conn.Ends) (n : Nat) :
    ∀ nth : Usize, s.owed_len.val - nth.val = n →
      ∃ waits, owedFrom mem s ends nth = ok waits ∧
        (waits = false → NoneMarked lw (· = ends) nth.val s) := by
  induction n with
  | zero =>
    intro nth past
    exact ⟨false, by rw [owedFrom, Tcp.row_waits_loop, ite_eq_right (by scalar_tac)],
      fun _ => ⟨ring, fun _ _ late inside => absurd inside (by omega)⟩⟩
  | succ n ih =>
    intro nth left
    have below : nth.val < s.owed_len.val := by omega
    obtain ⟨reply, read, here⟩ := Tcp.owed_at_spec (nth := nth) ring below
    obtain ⟨same, compare, is⟩ := same_ends_spec reply.ends ends
    obtain ⟨next, plus, nextVal⟩ :=
      Library.ok_of_spec (UScalar.add_spec (x := nth) (y := 1#usize) (by scalar_tac))
    obtain ⟨waits, rest, none_⟩ := ih next (by simp at nextVal; omega)
    have goes (first : reply.ends = ends → reply.goes_first = false) (quiet : waits = false) :
        NoneMarked lw (· = ends) nth.val s := ⟨ring, fun k item late inside at_ its => by
      rcases Nat.eq_or_lt_of_le late with rfl | later
      · cases here.symm.trans at_
        exact first its
      · exact (none_ quiet).unmarked (by simp at nextVal; omega) inside at_ its⟩
    rw [owedFrom, Tcp.row_waits_loop, ite_eq_left (show nth < s.owed_len from below), read, bind_ok]
    cases marked : reply.goes_first with
    | false =>
      simp only [plus, bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact ⟨waits, rest, goes fun _ => marked⟩
    | true =>
      simp only [compare, plus, bind_ok, ↓reduceIte]
      cases same with
      | true => exact ⟨true, rfl, nofun⟩
      | false => exact ⟨waits, rest, goes fun its => (nomatch is.mpr its)⟩

/-- Of a row in TIME-WAIT it answers no, else by the queue. -/
private theorem row_waits_of_row {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    fictionet_layer_tcp.Tcp.row_waits mem s at_ =
      match row.incarnation.state with
      | .TimeWait => ok false
      | _ => owedFrom mem s row.incarnation.ends (chosenOwed s) := by
  rw [fictionet_layer_tcp.Tcp.row_waits, read, bind_ok]
  cases state : row.incarnation.state <;> simp only [state, Tcp.chosen_owed_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- It answers. Of a row that is not in TIME-WAIT it answers no only when no reply from the chosen one on is marked between the
row's ends. -/
theorem Tcp.row_waits_spec
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (ring : OwedRing lw s) (at_ : Usize) : ∃ waits, fictionet_layer_tcp.Tcp.row_waits mem s at_ = ok waits ∧ ∀ row,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      row.incarnation.state ≠ .TimeWait → waits = false → NoneMarked lw (· = row.incarnation.ends) (chosenOwed s).val s := by
  obtain ⟨row, _, read, -⟩ := rows.1 s.rows at_
  cases row with
  | none =>
    exact ⟨false, by rw [fictionet_layer_tcp.Tcp.row_waits, read, bind_ok],
      fun _ there => by cases Library.ok_inj (read.symm.trans there)⟩
  | some row =>
    rw [row_waits_of_row read]
    split
    · rename_i closing
      exact ⟨false, rfl, fun _ there open_ => by cases Library.ok_inj (read.symm.trans there); exact absurd closing open_⟩
    · obtain ⟨waits, loop, none_⟩ := loop_total ring row.incarnation.ends _ (chosenOwed s) rfl
      exact ⟨waits, loop, fun _ there _ => by cases Library.ok_inj (read.symm.trans there); exact none_⟩

theorem Tcp.row_waits_total
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (ring : OwedRing lw s) (at_ : Usize) : ∃ waits, fictionet_layer_tcp.Tcp.row_waits mem s at_ = ok waits :=
  (Tcp.row_waits_spec rows ring at_).imp fun _ => And.left

private theorem loop_rows (table : Rw) {ends : conn.Ends} :
    ∀ nth waits, owedFrom mem s ends nth = ok waits →
      owedFrom mem { s with rows := table } ends nth = ok waits := by
  unfold owedFrom
  apply Tcp.row_waits_loop.fixpoint_induct
    (motive := fun f => ∀ nth waits, f nth = ok waits →
      owedFrom mem { s with rows := table } ends nth = ok waits)
  · exact Loop.answers_admissible1 _
  · intro f ih nth waits run
    rw [owedFrom, Tcp.row_waits_loop]
    dsimp only at run ⊢
    rw [Tcp.owed_at_congr mem (a := { s with rows := table }) (b := s) rfl rfl]
    split at run
    · rename_i below
      rw [ite_eq_left below]
      obtain ⟨reply, read, run⟩ := Library.bind_ok_inv run
      rw [read, bind_ok]
      have rest (more : (do let next ← nth + 1#usize; f next) = ok waits) :
          (do let next ← nth + 1#usize; owedFrom mem { s with rows := table } ends next) = ok waits := by
        obtain ⟨next, plus, more⟩ := Library.bind_ok_inv more
        rw [plus, bind_ok]
        exact ih _ _ more
      split at run <;> rename_i first
      · rw [ite_eq_left first]
        obtain ⟨same, compare, run⟩ := Library.bind_ok_inv run
        rw [compare, bind_ok]
        cases same with
        | true => exact run
        | false => exact rest run
      · rw [ite_eq_right first]
        exact rest run
    · rename_i past
      rw [ite_eq_right past]
      exact run

/-- It answers alike for a table whose row has the same ends and state. -/
theorem Tcp.row_waits_rows {table : Rw} {at_ : Usize} {row row' : Option (conn.Conn Bf Rn)} {waits : Bool}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok row)
    (read' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table at_ = ok row')
    (same : row'.map (fun r => (r.incarnation.ends, r.incarnation.state)) = row.map fun r =>
      (r.incarnation.ends, r.incarnation.state))
    (run : fictionet_layer_tcp.Tcp.row_waits mem s at_ = ok waits) :
    fictionet_layer_tcp.Tcp.row_waits mem { s with rows := table } at_ = ok waits := by
  cases row <;> cases row' <;> try cases same
  · rw [fictionet_layer_tcp.Tcp.row_waits, read, bind_ok] at run
    rwa [fictionet_layer_tcp.Tcp.row_waits, read', bind_ok]
  · obtain ⟨ends, state⟩ := Prod.mk.inj (Option.some.inj same)
    rw [row_waits_of_row read] at run
    rw [row_waits_of_row read', state, ends]
    split at run
    · exact run
    · exact loop_rows table _ _ run

end TcpEffect

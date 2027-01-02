import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.ChooseRowsCold
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop

/-! # `Tcp::choose_len` on two hosts whose tables differ in one row's path MSS

Its two circular walks offer rows (`offer_rel`) from the turn on until one
is chosen or the walk is back at its start: by induction on the rows left
to visit (`chooseLenRem`), the two hosts answer alike; so does
`choose_len`, which runs the clock, the deferred rows and the owed queue
first.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame

set_option autoImplicit false

namespace TcpLayerPrepareFrame

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- One step of a walk: the next cursor is in range and leaves fewer rows to visit. -/
theorem walk_step {count start cursor next nc : Usize} {n : Nat}
    (hs : start.val < count.val) (hc : cursor.val < count.val)
    (e1 : cursor + 1#usize = ok next)
    (e2 : (if next = count then ok 0#usize else ok next) = ok nc) (hne : ¬ nc = start)
    (hrem : TcpEffect.Tcp.chooseLenRem count start cursor ≤ n + 1) :
    nc.val < count.val ∧ TcpEffect.Tcp.chooseLenRem count start nc ≤ n := by
  obtain ⟨hlt, -, -, hrem', -⟩ := TcpEffect.Tcp.chooseLenStep_next hs hc (usize_succ_ok e1) e2
  exact ⟨hlt, by have := hrem' hne; omega⟩

theorem walk0_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (now : U64) :
    ∀ (n : Nat) (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (count start cursor : Usize),
      start.val < count.val → cursor.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start cursor ≤ n → RowsPath mem at_ pm s.rows t' →
      RelOk (PairR mem at_ pm) (TcpEffect.Tcp.chooseLenWalk₀ mem now s count start cursor)
        (TcpEffect.Tcp.chooseLenWalk₀ mem now { s with rows := t' } count start cursor)
  | 0, _, _, _, _, _, hs, hc, hn, _ => by
    have := TcpEffect.Tcp.chooseLenRem_pos hs hc; omega
  | n + 1, s, t', count, start, cursor, hs, hc, hn, hP => by
    have ih := walk0_rel (at_ := at_) (pm := pm) lawful now n
    rw [TcpEffect.Tcp.choose_len_loop0_eq mem now s count start cursor hs hc,
      TcpEffect.Tcp.choose_len_loop0_eq mem now _ count start cursor hs hc]
    rel_run mem at_ pm
    all_goals
      obtain ⟨h1, h2⟩ := walk_step hs hc ‹_› ‹_› ‹_› hn
      exact ih _ _ _ _ _ hs h1 h2 (by rows_close)

theorem walk1_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (now : U64) :
    ∀ (n : Nat) (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (count start cursor : Usize),
      start.val < count.val → cursor.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start cursor ≤ n → RowsPath mem at_ pm s.rows t' →
      RelOk (PairR mem at_ pm) (TcpEffect.Tcp.chooseLenWalk₁ mem now s count start cursor)
        (TcpEffect.Tcp.chooseLenWalk₁ mem now { s with rows := t' } count start cursor)
  | 0, _, _, _, _, _, hs, hc, hn, _ => by
    have := TcpEffect.Tcp.chooseLenRem_pos hs hc; omega
  | n + 1, s, t', count, start, cursor, hs, hc, hn, hP => by
    have ih := walk1_rel (at_ := at_) (pm := pm) lawful now n
    rw [TcpEffect.Tcp.choose_len_loop1_eq mem now s count start cursor hs hc,
      TcpEffect.Tcp.choose_len_loop1_eq mem now _ count start cursor hs hc]
    rel_run mem at_ pm
    all_goals
      obtain ⟨h1, h2⟩ := walk_step hs hc ‹_› ‹_› ‹_› hn
      exact ih _ _ _ _ _ hs h1 h2 (by rows_close)

theorem next_owed_rel {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw)
    (hP : RowsPath mem at_ pm s.rows t') :
    RelOk (PairR mem at_ pm) (Tcp.next_owed mem s) (Tcp.next_owed mem { s with rows := t' }) := by
  rintro ⟨answer, asked⟩ run
  have same : asked.rows = s.rows := by cases TcpEffect.Tcp.next_owed_run run <;> rfl
  exact ⟨_, TcpEffect.Tcp.next_owed_rows t' run, rfl, rfl, by dsimp only; rwa [same]⟩

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_pairR $mm (next_owed_rel (at_ := $ix) (pm := $pm) $mm _ _ ?_)
          (fun _ _ _ _ => ?_)); rows_close))

theorem choose_len_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (hP : RowsPath mem at_ pm s.rows t')
    (now : U64) :
    RelOk (PairR mem at_ pm) (Tcp.choose_len mem s now) (Tcp.choose_len mem { s with rows := t' } now) := by
  rw [TcpEffect.Tcp.choose_len_eq, TcpEffect.Tcp.choose_len_eq]
  simp only [TcpEffect.Tcp.chooseOwing, TcpEffect.Tcp.chooseAfterRows]
  rel_run mem at_ pm
  any_goals exact next_owed_rel mem _ _ (by rows_close)
  all_goals
    have hs := TcpEffect.Tcp.chooseLenStart_lt ‹_› ‹_›
    first
      | exact walk0_rel mem lawful _ _ _ _ _ _ _ hs hs (le_refl _) (by rows_close)
      | exact walk1_rel mem lawful _ _ _ _ _ _ _ hs hs (le_refl _) (by rows_close)

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_pairR $mm (choose_len_rel (at_ := $ix) (pm := $pm) $mm ‹_› _ _ ?_ _)
          (fun _ _ _ _ => ?_)); rows_close))

end TcpLayerPrepareFrame

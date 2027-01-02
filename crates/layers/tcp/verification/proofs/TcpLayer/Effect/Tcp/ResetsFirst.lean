import FictionetLayerTcp.Groups.Tcp_resets_first_loop
import FictionetLayerTcp.Groups.Tcp_flush_resets_first_loop
import Library
import TcpLayer.Effect.Tcp.OwedGoFirst

/-! # The resets that leave before the SYN of an active OPEN

`Tcp::flush_resets_first` is a run of `Tcp::flush_row_reset` at some rows, one after another, and `Tcp::owed_go_first` if a
connection opens: what each of those keeps, the whole keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize}
  {ends : conn.Ends} {opens : Bool}

private theorem flush_resets_first_loop_sim {R : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop}
    (first : ∀ {a b i}, R a b → Tcp.reset_first mem a.rows i at_ ends = Tcp.reset_first mem b.rows i at_ ends)
    (step : ∀ {a b c i}, Tcp.flush_row_reset mem a i = ok c → R a b →
      ∃ d, Tcp.flush_row_reset mem b i = ok d ∧ R c d) {count i : Usize} {s' : Tcp M Bf Rn Rw Ow}
    (run : Tcp.flush_resets_first_loop mem s at_ ends count i = ok s') (start : R s t) :
    ∃ t', Tcp.flush_resets_first_loop mem t at_ ends count i = ok t' ∧ R s' t' := by
  induction left : count.val - i.val generalizing s t i with
  | zero =>
    have over : ¬ i < count := fun below => by have : i.val < count.val := below; omega
    rw [Tcp.flush_resets_first_loop, ite_eq_right over] at run ⊢
    exact ⟨t, rfl, Library.ok_inj run ▸ start⟩
  | succ left ih =>
    have below : i < count := show i.val < count.val by omega
    rw [Tcp.flush_resets_first_loop, ite_eq_left below] at run ⊢
    obtain ⟨yes, asked, run⟩ := Library.bind_ok_inv run
    obtain ⟨mid, moved, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, one, run⟩ := Library.bind_ok_inv run
    have after : next.val = i.val + 1 := by simpa using Library.add_val one
    obtain ⟨mid', moved', same⟩ : ∃ d, (if yes then Tcp.flush_row_reset mem t i else ok t) = ok d ∧ R mid d := by
      cases yes with
      | true => exact step moved start
      | false => exact ⟨t, rfl, Library.ok_inj moved ▸ start⟩
    simp only [(first start).symm.trans asked, bind_ok, moved', one]
    exact ih run same (by omega)

/-- Two hosts that its steps keep alike are alike after `Tcp::flush_resets_first`. -/
theorem flush_resets_first_sim {R : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop}
    (first : ∀ {a b i}, R a b → Tcp.reset_first mem a.rows i at_ ends = Tcp.reset_first mem b.rows i at_ ends)
    (step : ∀ {a b c i}, Tcp.flush_row_reset mem a i = ok c → R a b →
      ∃ d, Tcp.flush_row_reset mem b i = ok d ∧ R c d)
    (mark : ∀ {a b c}, Tcp.owed_go_first mem a ends = ok c → R a b → ∃ d, Tcp.owed_go_first mem b ends = ok d ∧ R c d)
    {s' : Tcp M Bf Rn Rw Ow} (run : Tcp.flush_resets_first mem s at_ ends opens = ok s') (start : R s t)
    (counts : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows) :
    ∃ t', Tcp.flush_resets_first mem t at_ ends opens = ok t' ∧ R s' t' := by
  obtain ⟨_, counted, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨mid, loop', same⟩ := flush_resets_first_loop_sim first step loop start
  simp only [Tcp.flush_resets_first, ← counts, counted, loop', bind_ok]
  cases opens with
  | false => exact ⟨mid, rfl, Library.ok_inj run ▸ same⟩
  | true => exact mark run same

/-- Where a connection opens, the replies owed between `ends` are marked last. -/
theorem flush_resets_first_marks (run : Tcp.flush_resets_first mem s at_ ends true = ok t) :
    ∃ mid, Tcp.owed_go_first mem mid ends = ok t := by
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨mid, -, run⟩ := Library.bind_ok_inv run
  exact ⟨mid, run⟩

/-- What its steps keep, `Tcp::flush_resets_first` keeps. -/
theorem flush_resets_first_induct {P : Tcp M Bf Rn Rw Ow → Prop}
    (run : Tcp.flush_resets_first mem s at_ ends opens = ok t)
    (step : ∀ {a b i}, Tcp.flush_row_reset mem a i = ok b → P a → P b)
    (mark : ∀ {a b}, Tcp.owed_go_first mem a ends = ok b → P a → P b) (start : P s) : P t := by
  obtain ⟨_, -, -, last⟩ := flush_resets_first_sim (R := fun a b => a = b ∧ P a) (fun same => same.1 ▸ rfl)
    (fun moved same => same.1 ▸ ⟨_, moved, rfl, step moved same.2⟩)
    (fun marked same => same.1 ▸ ⟨_, marked, rfl, mark marked same.2⟩) run ⟨rfl, start⟩ rfl
  exact last

private theorem flush_resets_first_loop_map {f : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow}
    (rows : ∀ a, (f a).rows = a.rows)
    (step : ∀ a i, Tcp.flush_row_reset mem (f a) i = (do let b ← Tcp.flush_row_reset mem a i; ok (f b)))
    {count : Usize} (left : Nat) : ∀ {s : Tcp M Bf Rn Rw Ow} {i : Usize}, count.val - i.val = left →
      Tcp.flush_resets_first_loop mem (f s) at_ ends count i =
        (do let t ← Tcp.flush_resets_first_loop mem s at_ ends count i; ok (f t)) := by
  induction left with
  | zero =>
    intro s i done
    have over : ¬ i < count := fun below => by have : i.val < count.val := below; omega
    rw [Tcp.flush_resets_first_loop, Tcp.flush_resets_first_loop, ite_eq_right over, ite_eq_right over, bind_ok]
  | succ left ih =>
    intro s i rest
    have below : i < count := show i.val < count.val by omega
    have top := count.hBounds
    obtain ⟨next, one, after⟩ := Library.usize_add_ok i 1#usize (by simp; scalar_tac)
    replace after : next.val = i.val + 1 := by simpa using after
    rw [Tcp.flush_resets_first_loop, Tcp.flush_resets_first_loop, ite_eq_left below, ite_eq_left below, rows,
      Std.bind_assoc]
    refine congrArg _ (funext fun yes => ?_)
    cases yes <;> simp only [Bool.false_eq_true, ↓reduceIte, step, Std.bind_assoc, bind_ok, one,
      ih (show count.val - next.val = left by omega)]

/-- What changes no row and goes through its steps goes through `Tcp::flush_resets_first`. -/
theorem flush_resets_first_map {f : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow} (rows : ∀ a, (f a).rows = a.rows)
    (step : ∀ a i, Tcp.flush_row_reset mem (f a) i = (do let b ← Tcp.flush_row_reset mem a i; ok (f b)))
    (mark : ∀ a, Tcp.owed_go_first mem (f a) ends = (do let b ← Tcp.owed_go_first mem a ends; ok (f b))) :
    Tcp.flush_resets_first mem (f s) at_ ends opens =
      (do let t ← Tcp.flush_resets_first mem s at_ ends opens; ok (f t)) := by
  unfold Tcp.flush_resets_first
  rw [rows, Std.bind_assoc]
  refine congrArg _ (funext fun _ => ?_)
  rw [flush_resets_first_loop_map rows step _ rfl]
  cases opens <;> simp only [Std.bind_assoc, bind_ok, mark, Bool.false_eq_true, ↓reduceIte]

private theorem resets_first_loop_congr {here there : Rw} {count : Usize}
    (same : ∀ i : Usize, i.val < count.val →
      Tcp.reset_first mem here i at_ ends = Tcp.reset_first mem there i at_ ends) (left : Nat) :
    ∀ {resets i : Usize}, count.val - i.val = left →
      Tcp.resets_first_loop mem here at_ ends count resets i = Tcp.resets_first_loop mem there at_ ends count resets i := by
  induction left with
  | zero =>
    intro resets i done
    have over : ¬ i < count := fun below => by have : i.val < count.val := below; omega
    rw [Tcp.resets_first_loop, Tcp.resets_first_loop, ite_eq_right over, ite_eq_right over]
  | succ left ih =>
    intro resets i rest
    have below : i.val < count.val := by omega
    have top := count.hBounds
    obtain ⟨next, one, after⟩ := Library.usize_add_ok i 1#usize (by simp; scalar_tac)
    replace after : next.val = i.val + 1 := by simpa using after
    rw [Tcp.resets_first_loop, Tcp.resets_first_loop, ite_eq_left (show i < count from below),
      ite_eq_left (show i < count from below), same i below]
    simp only [one, bind_ok, ih (show count.val - next.val = left by omega)]

private theorem flush_resets_first_loop_none {count : Usize} (left : Nat) : ∀ {resets i n : Usize},
    count.val - i.val = left → Tcp.resets_first_loop mem s.rows at_ ends count resets i = ok n →
    resets.val ≤ n.val ∧ (n = resets → Tcp.flush_resets_first_loop mem s at_ ends count i = ok s) := by
  induction left with
  | zero =>
    intro resets i n done run
    have over : ¬ i < count := fun below => by have : i.val < count.val := below; omega
    rw [Tcp.resets_first_loop, ite_eq_right over] at run
    rw [Tcp.flush_resets_first_loop, ite_eq_right over]
    cases Library.ok_inj run
    exact ⟨le_rfl, fun _ => rfl⟩
  | succ left ih =>
    intro resets i n rest run
    have below : i < count := show i.val < count.val by omega
    rw [Tcp.resets_first_loop, ite_eq_left below] at run
    rw [Tcp.flush_resets_first_loop, ite_eq_left below]
    obtain ⟨b, first, run⟩ := Library.bind_ok_inv run
    obtain ⟨more, grown, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, one, run⟩ := Library.bind_ok_inv run
    have after : next.val = i.val + 1 := by simpa using Library.add_val one
    obtain ⟨least, none_⟩ := ih (by omega) run
    cases b with
    | true =>
      have : more.val = resets.val + 1 := by simpa using Library.add_val grown
      exact ⟨by omega, fun same => by rw [same] at least; omega⟩
    | false =>
      cases Library.ok_inj grown
      exact ⟨least, fun same => by simp only [first, bind_ok, Bool.false_eq_true, ↓reduceIte, one, none_ same]⟩

/-- Where no reset leaves first, only the replies already owed get their mark. -/
theorem flush_resets_first_none (none_ : Tcp.resets_first mem s at_ ends = ok 0#usize) :
    Tcp.flush_resets_first mem s at_ ends opens = if opens then Tcp.owed_go_first mem s ends else ok s := by
  obtain ⟨count, counted, run⟩ := Library.bind_ok_inv none_
  rw [Tcp.flush_resets_first, counted, bind_ok, (flush_resets_first_loop_none _ rfl run).2 rfl, bind_ok]

private theorem resets_first_loop_quiet {rows : Rw} {count : Usize}
    (quiet : ∀ i : Usize, i.val < count.val → Tcp.reset_first mem rows i at_ ends = ok false) (left : Nat) :
    ∀ {resets i : Usize}, count.val - i.val = left →
      Tcp.resets_first_loop mem rows at_ ends count resets i = ok resets := by
  induction left with
  | zero =>
    intro resets i done
    rw [Tcp.resets_first_loop, ite_eq_right fun below => by have : i.val < count.val := below; omega]
  | succ left ih =>
    intro resets i rest
    have below : i.val < count.val := by omega
    have top := count.hBounds
    obtain ⟨next, one, after⟩ := Library.usize_add_ok i 1#usize (by simp; scalar_tac)
    replace after : next.val = i.val + 1 := by simpa using after
    rw [Tcp.resets_first_loop, ite_eq_left (show i < count from below), quiet i below]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, one, ih (show count.val - next.val = left by omega)]

/-- Where no row owes a reset, none leaves first. -/
theorem resets_first_quiet {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (quiet : ∀ i : Usize, ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok o ∧
      ∀ row, o = some row → row.reset = .None) : Tcp.resets_first mem s at_ ends = ok 0#usize := by
  rw [Tcp.resets_first, counted, bind_ok]
  refine resets_first_loop_quiet (fun i _ => ?_) _ rfl
  obtain ⟨o, read, none_⟩ := quiet i
  cases o with
  | none => simp only [Tcp.reset_first, read, bind_ok]
  | some row => simp only [Tcp.reset_first, read, bind_ok, none_ row rfl]

/-- `Tcp::resets_first` reads the rows only as `Tcp::reset_first` does. -/
theorem resets_first_congr {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (counts : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok count)
    (same : ∀ i : Usize, i.val < count.val →
      Tcp.reset_first mem t.rows i at_ ends = Tcp.reset_first mem s.rows i at_ ends) :
    Tcp.resets_first mem t at_ ends = Tcp.resets_first mem s at_ ends := by
  unfold Tcp.resets_first
  rw [counted, counts, bind_ok, bind_ok]
  exact resets_first_loop_congr same _ rfl

end TcpEffect

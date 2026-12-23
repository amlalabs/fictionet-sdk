import TcpLayer.Lemmas.Timers.Burst.Lex6Le

/-! # Row sums over tables that agree where a function reads

`sumRows_congr`: two tables with the same count, each slot holding a row in
one exactly when it does in the other, and the rows agreeing under `f`,
have the same sum of `f`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- An empty slot adds nothing. -/
theorem rowVal_none (t : Rw) (f : conn.Conn Bf Rn → Nat) (u : Usize)
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t u = ok none) :
    rowVal mem t f u.val = 0 := by
  unfold rowVal
  split
  · rename_i h
    exfalso
    obtain ⟨u', r, hu, hr'⟩ := h
    have : u' = u := UScalar.eq_of_val_eq hu
    subst this
    rw [hr, ok.injEq] at hr'
    cases hr'
  · rfl

/-- Two tables whose rows at `u` agree under `f` have the same value there. -/
theorem rowVal_congr (t t' : Rw) (f : conn.Conn Bf Rn → Nat) (u : Usize)
    {o o' : Option (conn.Conn Bf Rn)}
    (ho : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t u = ok o)
    (ho' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' u = ok o')
    (hmap : o.map f = o'.map f) : rowVal mem t' f u.val = rowVal mem t f u.val := by
  cases o with
  | none =>
    cases o' with
    | none => rw [rowVal_none mem t' f u ho', rowVal_none mem t f u ho]
    | some r' => cases hmap
  | some r =>
    cases o' with
    | none => cases hmap
    | some r' =>
      simp only [Option.map_some, Option.some.injEq] at hmap
      rw [rowVal_of_eq mem t' f u r' ho', rowVal_of_eq mem t f u r ho, hmap]

/-- Tables that agree under `f` slot by slot have the same sum of `f`. -/
theorem sumRows_congr (t t' : Rw) (f : conn.Conn Bf Rn → Nat) (n : Usize)
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n)
    (hc' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' = ok n)
    (agree : ∀ u : Usize, u.val < n.val → ∃ o o',
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t u = ok o ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' u = ok o' ∧
      o.map f = o'.map f) :
    sumRows mem t' f = sumRows mem t f := by
  unfold sumRows
  rw [rowsCount_of_eq mem t n hc, rowsCount_of_eq mem t' n hc']
  apply list_range_sum_congr
  intro k hk
  let u : Usize := UScalar.ofNatCore k (Nat.lt_trans hk n.hBounds)
  have hu : u.val = k := UScalar.ofNatCore_val_eq _
  obtain ⟨o, o', ho, ho', hmap⟩ := agree u (by rw [hu]; exact hk)
  rw [← hu]
  exact rowVal_congr mem t t' f u ho ho' hmap

end TcpLayerNoHangs

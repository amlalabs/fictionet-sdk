import TcpLayer.Lemmas.Timers.Progress
import TcpLayer.Effect.Tcp.StepClock
/-! # Phase 4: `burst` metric and Clauses 5–6 foundations

Defines the 6-level lexicographic `burst : Tcp M Bf Rn Rw Ow → Nat` metric via
parametric `lex6` (completely symbolic bases so kernel checks run in milliseconds):
1. `L6`: `seq.FAR.val - s.clock.val` (strictly drops whenever `s.clock` advances)
2. `L5`: `if s.deferred_mask ≠ 0 ∧ s.deferred_at < s.clock then 1 else 0`
3. `L4`: `sumRows probeAnsBit` (strictly drops if ZWP clears `probe_answered`)
4. `L3`: `sumRows (tickingCount s.clock)` (strictly drops whenever `tick` fires
   any of `time_wait`, `idle`, `retransmit`, `ack` at `s.clock`)
5. `L2`: `s.owed_len + sumRows resetBit` (strictly drops on every `Prepared.Reset`
   via `take_owed`, and never increases on `offer_reset`)
6. `L1`: `sumRows rowSendProgress` (`synUnsentBit`, `LIMIT - send.next`,
   `resendRank`, `keep_alive_owed`, `ack_owed`)
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopTimersWake (far_val)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersProgress (offer_reset_facts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurst

/-! ## Parametric 6-level lexicographic packing (`lex2`, `lex6`) -/

def lex2 (B a b : Nat) : Nat := a * B + b

theorem lex2_lt_mul {B T a b : Nat} (ha : a < B) (hb : b < T) :
    lex2 T a b < B * T := by
  unfold lex2
  have h1 : (a + 1) * T ≤ B * T := Nat.mul_le_mul_right T ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem lex2_lt_left {B a1 a2 b1 b2 : Nat} (ha : a1 < a2) (hb1 : b1 < B) :
    lex2 B a1 b1 < lex2 B a2 b2 := by
  unfold lex2
  have h1 : (a1 + 1) * B ≤ a2 * B := Nat.mul_le_mul_right B ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem lex2_lt_right {B a b1 b2 : Nat} (hb : b1 < b2) :
    lex2 B a b1 < lex2 B a b2 := by
  unfold lex2; omega

theorem lex2_le {B a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    lex2 B a1 b1 ≤ lex2 B a2 b2 := by
  unfold lex2
  have := Nat.mul_le_mul_right B ha
  omega

/-- Pack 6 bounded `Nat` tiers `(a6, a5, a4, a3, a2, a1)` with bases `(b1..b5)`. -/
def lex6 (b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 : Nat) : Nat :=
  let t1 := a1
  let t2 := lex2 b1 a2 t1
  let t3 := lex2 (b2 * b1) a3 t2
  let t4 := lex2 (b3 * (b2 * b1)) a4 t3
  let t5 := lex2 (b4 * (b3 * (b2 * b1))) a5 t4
  lex2 (b5 * (b4 * (b3 * (b2 * b1)))) a6 t5

theorem lex6_lt_6 {b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 c6 c5 c4 c3 c2 c1 : Nat}
    (ha1 : a1 < b1) (ha2 : a2 < b2) (ha3 : a3 < b3) (ha4 : a4 < b4) (ha5 : a5 < b5)
    (h6 : a6 < c6) :
    lex6 b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 < lex6 b1 b2 b3 b4 b5 c6 c5 c4 c3 c2 c1 := by
  unfold lex6
  have ht2 := lex2_lt_mul ha2 ha1
  have ht3 := lex2_lt_mul ha3 ht2
  have ht4 := lex2_lt_mul ha4 ht3
  have ht5 := lex2_lt_mul ha5 ht4
  exact lex2_lt_left h6 ht5

theorem lex6_lt_5 {b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 c5 c4 c3 c2 c1 : Nat}
    (ha1 : a1 < b1) (ha2 : a2 < b2) (ha3 : a3 < b3) (ha4 : a4 < b4)
    (h5 : a5 < c5) :
    lex6 b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 < lex6 b1 b2 b3 b4 b5 a6 c5 c4 c3 c2 c1 := by
  unfold lex6
  have ht2 := lex2_lt_mul ha2 ha1
  have ht3 := lex2_lt_mul ha3 ht2
  have ht4 := lex2_lt_mul ha4 ht3
  exact lex2_lt_right (lex2_lt_left h5 ht4)

theorem lex6_lt_4 {b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 c5 c4 c3 c2 c1 : Nat}
    (ha1 : a1 < b1) (ha2 : a2 < b2) (ha3 : a3 < b3) (ha4 : a4 < b4)
    (h5 : a5 ≤ c5) (h4 : a4 < c4) :
    lex6 b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 < lex6 b1 b2 b3 b4 b5 a6 c5 c4 c3 c2 c1 := by
  by_cases h5lt : a5 < c5
  · exact lex6_lt_5 ha1 ha2 ha3 ha4 h5lt
  · have h5eq : a5 = c5 := by omega
    subst h5eq
    unfold lex6
    have ht2 := lex2_lt_mul ha2 ha1
    have ht3 := lex2_lt_mul ha3 ht2
    exact lex2_lt_right (lex2_lt_right (lex2_lt_left h4 ht3))

theorem lex6_lt_3 {b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 c5 c4 c3 c2 c1 : Nat}
    (ha1 : a1 < b1) (ha2 : a2 < b2) (ha3 : a3 < b3) (ha4 : a4 < b4)
    (h5 : a5 ≤ c5) (h4 : a4 ≤ c4) (h3 : a3 < c3) :
    lex6 b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 < lex6 b1 b2 b3 b4 b5 a6 c5 c4 c3 c2 c1 := by
  by_cases h4lt : a4 < c4
  · exact lex6_lt_4 ha1 ha2 ha3 ha4 h5 h4lt
  · by_cases h5lt : a5 < c5
    · exact lex6_lt_5 ha1 ha2 ha3 ha4 h5lt
    · have h5eq : a5 = c5 := by omega
      have h4eq : a4 = c4 := by omega
      subst h5eq; subst h4eq
      unfold lex6
      have ht2 := lex2_lt_mul ha2 ha1
      exact lex2_lt_right (lex2_lt_right (lex2_lt_right (lex2_lt_left h3 ht2)))

theorem lex6_lt_2 {b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 c5 c4 c3 c2 c1 : Nat}
    (ha1 : a1 < b1) (ha2 : a2 < b2) (ha3 : a3 < b3) (ha4 : a4 < b4)
    (h5 : a5 ≤ c5) (h4 : a4 ≤ c4) (h3 : a3 ≤ c3) (h2 : a2 < c2) :
    lex6 b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 < lex6 b1 b2 b3 b4 b5 a6 c5 c4 c3 c2 c1 := by
  by_cases h3lt : a3 < c3
  · exact lex6_lt_3 ha1 ha2 ha3 ha4 h5 h4 h3lt
  · by_cases h4lt : a4 < c4
    · exact lex6_lt_4 ha1 ha2 ha3 ha4 h5 h4lt
    · by_cases h5lt : a5 < c5
      · exact lex6_lt_5 ha1 ha2 ha3 ha4 h5lt
      · have h5eq : a5 = c5 := by omega
        have h4eq : a4 = c4 := by omega
        have h3eq : a3 = c3 := by omega
        subst h5eq; subst h4eq; subst h3eq
        unfold lex6
        exact lex2_lt_right (lex2_lt_right (lex2_lt_right (lex2_lt_right (lex2_lt_left h2 ha1))))

theorem lex6_lt_1 {b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 c5 c4 c3 c2 c1 : Nat}
    (ha1 : a1 < b1) (ha2 : a2 < b2) (ha3 : a3 < b3) (ha4 : a4 < b4)
    (h5 : a5 ≤ c5) (h4 : a4 ≤ c4) (h3 : a3 ≤ c3) (h2 : a2 ≤ c2) (h1 : a1 < c1) :
    lex6 b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 < lex6 b1 b2 b3 b4 b5 a6 c5 c4 c3 c2 c1 := by
  by_cases h2lt : a2 < c2
  · exact lex6_lt_2 ha1 ha2 ha3 ha4 h5 h4 h3 h2lt
  · by_cases h3lt : a3 < c3
    · exact lex6_lt_3 ha1 ha2 ha3 ha4 h5 h4 h3lt
    · by_cases h4lt : a4 < c4
      · exact lex6_lt_4 ha1 ha2 ha3 ha4 h5 h4lt
      · by_cases h5lt : a5 < c5
        · exact lex6_lt_5 ha1 ha2 ha3 ha4 h5lt
        · have h5eq : a5 = c5 := by omega
          have h4eq : a4 = c4 := by omega
          have h3eq : a3 = c3 := by omega
          have h2eq : a2 = c2 := by omega
          subst h5eq; subst h4eq; subst h3eq; subst h2eq
          unfold lex6
          exact lex2_lt_right (lex2_lt_right (lex2_lt_right (lex2_lt_right (lex2_lt_right h1))))

theorem lex6_le {b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 c5 c4 c3 c2 c1 : Nat}
    (ha1 : a1 < b1) (ha2 : a2 < b2) (ha3 : a3 < b3) (ha4 : a4 < b4)
    (h5 : a5 ≤ c5) (h4 : a4 ≤ c4) (h3 : a3 ≤ c3) (h2 : a2 ≤ c2) (h1 : a1 ≤ c1) :
    lex6 b1 b2 b3 b4 b5 a6 a5 a4 a3 a2 a1 ≤ lex6 b1 b2 b3 b4 b5 a6 c5 c4 c3 c2 c1 := by
  by_cases h1lt : a1 < c1
  · exact Nat.le_of_lt (lex6_lt_1 ha1 ha2 ha3 ha4 h5 h4 h3 h2 h1lt)
  · by_cases h2lt : a2 < c2
    · exact Nat.le_of_lt (lex6_lt_2 ha1 ha2 ha3 ha4 h5 h4 h3 h2lt)
    · by_cases h3lt : a3 < c3
      · exact Nat.le_of_lt (lex6_lt_3 ha1 ha2 ha3 ha4 h5 h4 h3lt)
      · by_cases h4lt : a4 < c4
        · exact Nat.le_of_lt (lex6_lt_4 ha1 ha2 ha3 ha4 h5 h4lt)
        · by_cases h5lt : a5 < c5
          · exact Nat.le_of_lt (lex6_lt_5 ha1 ha2 ha3 ha4 h5lt)
          · have h5eq : a5 = c5 := by omega
            have h4eq : a4 = c4 := by omega
            have h3eq : a3 = c3 := by omega
            have h2eq : a2 = c2 := by omega
            have h1eq : a1 = c1 := by omega
            subst h5eq; subst h4eq; subst h3eq; subst h2eq; subst h1eq
            exact le_refl _

/-! ## Finite sums over row tables (`sumRows`) -/

section RowSums

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem usize_le_max (u : Usize) : u.val ≤ Usize.max := by
  scalar_tac

/-- Row count of table `t`, or `0` if reading fails. -/
noncomputable def rowsCount (t : Rw) : Nat := by
  classical
  exact if h : ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count t = ok n then
    (Classical.choose h).val
  else 0

theorem rowsCount_le_max (t : Rw) : rowsCount mem t ≤ Usize.max := by
  unfold rowsCount
  split
  · exact usize_le_max _
  · exact Nat.zero_le _

theorem rowsCount_of_eq (t : Rw) (n : Usize)
    (h : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t = ok n) :
    rowsCount mem t = n.val := by
  unfold rowsCount
  have hex : ∃ m, mem.fictionet_corelayerRowsSelf_RowsConnInst.count t = ok m := ⟨n, h⟩
  simp only [hex, ↓reduceDIte]
  have hm := Classical.choose_spec hex
  exact congrArg UScalar.val (ok_inj (hm.symm.trans h))

/-- Value of `f` on row `k` of table `t` (or `0` if empty/out of bounds). -/
noncomputable def rowVal (t : Rw) (f : conn.Conn Bf Rn → Nat) (k : Nat) : Nat := by
  classical
  exact if h : ∃ (u : Usize) (r : conn.Conn Bf Rn), u.val = k ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t u = ok (some r) then
    f (Classical.choose (Classical.choose_spec h))
  else 0

theorem rowVal_le (t : Rw) (f : conn.Conn Bf Rn → Nat) (B : Nat) (k : Nat)
    (hf : ∀ r, f r ≤ B) : rowVal mem t f k ≤ B := by
  unfold rowVal
  split
  · exact hf _
  · exact Nat.zero_le _

theorem rowVal_of_eq (t : Rw) (f : conn.Conn Bf Rn → Nat) (u : Usize) (r : conn.Conn Bf Rn)
    (hr : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t u = ok (some r)) :
    rowVal mem t f u.val = f r := by
  unfold rowVal
  have hex : ∃ (u' : Usize) (r' : conn.Conn Bf Rn), u'.val = u.val ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t u' = ok (some r') := ⟨u, r, rfl, hr⟩
  simp only [hex, ↓reduceDIte]
  have hsp := Classical.choose_spec (Classical.choose_spec hex)
  have hu : Classical.choose hex = u := UScalar.eq_of_val_eq hsp.1
  have hr'' : ok (some (Classical.choose (Classical.choose_spec hex))) = ok (some r) :=
    hsp.2.symm.trans ((congrArg (mem.fictionet_corelayerRowsSelf_RowsConnInst.row t) hu).trans hr)
  exact congrArg f (Option.some.inj (ok_inj hr''))

theorem rowVal_congr_at (t1 t2 : Rw) (f : conn.Conn Bf Rn → Nat) (k : Nat)
    (hrow : ∀ u : Usize, u.val = k →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t1 u =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row t2 u) :
    rowVal mem t1 f k = rowVal mem t2 f k := by
  by_cases h1 : ∃ (u : Usize) (r : conn.Conn Bf Rn), u.val = k ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t1 u = ok (some r)
  · obtain ⟨u, r, hu, hr1⟩ := h1
    have hr2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t2 u = ok (some r) := by
      rw [← hrow u hu]; exact hr1
    rw [← hu, rowVal_of_eq mem t1 f u r hr1, rowVal_of_eq mem t2 f u r hr2]
  · have h2 : ¬ ∃ (u : Usize) (r : conn.Conn Bf Rn), u.val = k ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row t2 u = ok (some r) := by
      rintro ⟨u, r, hu, hr2⟩
      exact h1 ⟨u, r, hu, by rw [hrow u hu]; exact hr2⟩
    unfold rowVal
    simp only [h1, h2, ↓reduceDIte]

/-- Sum of `f` over all slots `0 .. rowsCount mem t`. -/
noncomputable def sumRows (t : Rw) (f : conn.Conn Bf Rn → Nat) : Nat :=
  ((List.range (rowsCount mem t)).map (rowVal mem t f)).sum

private theorem list_range_sum_le (n B : Nat) (g : Nat → Nat) (hg : ∀ k, k < n → g k ≤ B) :
    ((List.range n).map g).sum ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have h1 := ih (fun k hk => hg k (by omega))
    have h2 := hg n (Nat.lt_succ_self n)
    rw [Nat.succ_mul]
    omega

private theorem list_range_sum_congr (n : Nat) (g1 g2 : Nat → Nat)
    (heq : ∀ k, k < n → g1 k = g2 k) :
    ((List.range n).map g1).sum = ((List.range n).map g2).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    rw [ih (fun k hk => heq k (by omega)), heq n (Nat.lt_succ_self n)]

private theorem list_range_sum_update (n idx : Nat) (g1 g2 : Nat → Nat)
    (hidx : idx < n) (hother : ∀ k, k < n → k ≠ idx → g2 k = g1 k) :
    ((List.range n).map g2).sum + g1 idx = ((List.range n).map g1).sum + g2 idx := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    by_cases h : idx = n
    · subst h
      have heq := list_range_sum_congr idx g2 g1 (fun k hk => hother k (by omega) (by omega))
      omega
    · have h1 := ih (by omega) (fun k hk hne => hother k (by omega) hne)
      have h2 := hother n (Nat.lt_succ_self n) (Ne.symm h)
      omega

theorem sumRows_le_mul (t : Rw) (f : conn.Conn Bf Rn → Nat) (B : Nat)
    (hf : ∀ r, f r ≤ B) :
    sumRows mem t f ≤ Usize.max * B := by
  have h1 : sumRows mem t f ≤ rowsCount mem t * B := by
    unfold sumRows
    exact list_range_sum_le _ B _ (fun k _ => rowVal_le mem t f B k hf)
  have h2 := Nat.mul_le_mul_right B (rowsCount_le_max mem t)
  exact le_trans h1 h2

theorem sumRows_congr (t1 t2 : Rw) (f : conn.Conn Bf Rn → Nat)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t1 =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count t2)
    (hrow : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t1 j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t2 j) :
    sumRows mem t1 f = sumRows mem t2 f := by
  unfold sumRows
  have hrc : rowsCount mem t1 = rowsCount mem t2 := by unfold rowsCount; rw [hcnt]
  rw [hrc]
  exact list_range_sum_congr _ _ _ (fun k _ => rowVal_congr_at mem t1 t2 f k (fun u _ => hrow u))

theorem sumRows_update (t1 t2 : Rw) (f : conn.Conn Bf Rn → Nat)
    (n at_ : Usize) (r1 r2 : conn.Conn Bf Rn)
    (hcnt1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t1 = ok n)
    (hcnt2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t2 = ok n)
    (hlt : at_.val < n.val)
    (hr1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t1 at_ = ok (some r1))
    (hr2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t2 at_ = ok (some r2))
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row t2 j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t1 j) :
    sumRows mem t2 f + f r1 = sumRows mem t1 f + f r2 := by
  unfold sumRows
  have hrc1 : rowsCount mem t1 = n.val := rowsCount_of_eq mem t1 n hcnt1
  have hrc2 : rowsCount mem t2 = n.val := rowsCount_of_eq mem t2 n hcnt2
  rw [hrc1, hrc2]
  rw [← rowVal_of_eq mem t1 f at_ r1 hr1, ← rowVal_of_eq mem t2 f at_ r2 hr2]
  apply list_range_sum_update n.val at_.val (rowVal mem t1 f) (rowVal mem t2 f) hlt
  intro k _ hne
  exact rowVal_congr_at mem t2 t1 f k (fun u hu => hother u (fun heq => hne (by rw [← hu, heq])))

end RowSums

/-! ## Per-row and host-level `burst` components -/

def probeAnsBit {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  (if row.reopen.from_tw then 2 else 0) +
  (match row.incarnation.probe_answered with
   | conn.Answered.Yes => 1
   | conn.Answered.No => 0)

theorem probeAnsBit_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : probeAnsBit row ≤ 3 := by
  unfold probeAnsBit; cases row.reopen.from_tw <;> cases row.incarnation.probe_answered <;> decide

def timerReached (t clk : U64) : Nat :=
  if t.val < seq.FAR.val ∧ t.val ≤ clk.val then 1 else 0

theorem timerReached_le (t clk : U64) : timerReached t clk ≤ 1 := by
  unfold timerReached; split <;> decide

def tickingCount {Bf Rn : Type} (clk : U64) (row : conn.Conn Bf Rn) : Nat :=
  if (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 then 0
  else
    timerReached row.incarnation.timers.time_wait clk +
    (match row.incarnation.state with
      | conn.State.TimeWait =>
        if row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = true ∧ clk = seq.FAR then 1 else 0
      | _ => 0) +
    timerReached row.incarnation.timers.idle clk +
    timerReached row.incarnation.timers.retransmit clk +
    timerReached row.incarnation.timers.ack clk +
    (match row.incarnation.state with | conn.State.Closed => 0 | _ => 1)

theorem tickingCount_le {Bf Rn : Type} (clk : U64) (row : conn.Conn Bf Rn) :
    tickingCount clk row ≤ 6 := by
  unfold tickingCount
  split
  · exact Nat.zero_le 6
  · have h1 := timerReached_le row.incarnation.timers.time_wait clk
    have h2 := timerReached_le row.incarnation.timers.idle clk
    have h3 := timerReached_le row.incarnation.timers.retransmit clk
    have h4 := timerReached_le row.incarnation.timers.ack clk
    have htw : (match row.incarnation.state with
        | conn.State.TimeWait =>
          if row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = true ∧ clk = seq.FAR then 1 else 0
        | _ => 0) ≤ 1 := by
      cases row.incarnation.state <;> simp only []
      all_goals try exact Nat.zero_le 1
      split <;> decide
    have hlive : (match row.incarnation.state with | conn.State.Closed => 0 | _ => 1) ≤ 1 := by
      cases row.incarnation.state <;> decide
    omega

def resetBit {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.reset with
  | conn.Reset.None => 0
  | conn.Reset.Owed _ _ _ _ _ _ _ => 1

theorem resetBit_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : resetBit row ≤ 1 := by
  unfold resetBit; cases row.reset <;> simp

def synUnsentBit {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.isn, row.incarnation.state with
  | conn.Isn.Due, conn.State.SynSent => if row.incarnation.send.max = row.incarnation.send.iss then 1 else 0
  | conn.Isn.Due, conn.State.SynReceived => if row.incarnation.send.max = row.incarnation.send.iss then 1 else 0
  | _, _ => 0

theorem synUnsentBit_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : synUnsentBit row ≤ 1 := by
  unfold synUnsentBit
  cases row.incarnation.isn <;> cases row.incarnation.state <;> simp only []
  all_goals try exact Nat.zero_le 1
  all_goals (split <;> decide)

def resendRank {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.resend with
  | conn.Resend.No => 0
  | conn.Resend.First => 1
  | conn.Resend.Lost => 2 + (seq.LIMIT.val - min row.incarnation.send_cold.rxt.val seq.LIMIT.val)

theorem resendRank_lt {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    resendRank row < seq.LIMIT.val + 4 := by
  unfold resendRank
  have hmin := Nat.min_le_right row.incarnation.send_cold.rxt.val seq.LIMIT.val
  cases row.incarnation.resend <;> simp only [] <;> omega

def rowSendProgress {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  synUnsentBit row * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) +
  (seq.LIMIT.val - min row.incarnation.send.next.val seq.LIMIT.val) * (4 * (seq.LIMIT.val + 4)) +
  resendRank row * 4 +
  (match row.incarnation.keep_alive_owed with | conn.KeepAlive.Owed => 2 | conn.KeepAlive.No => 0) +
  (if row.incarnation.ack_owed = true then 1 else 0)

def B_ROW : Nat := 2 * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4)))

theorem B_ROW_pos : 0 < B_ROW := by
  unfold B_ROW
  exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) (Nat.succ_pos _)))

theorem rowSendProgress_lt {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    rowSendProgress row < B_ROW := by
  unfold rowSendProgress B_ROW
  have h1 := synUnsentBit_le row
  have h2 := resendRank_lt row
  have hka : (match row.incarnation.keep_alive_owed with | conn.KeepAlive.Owed => 2 | conn.KeepAlive.No => 0) ≤ 2 := by
    cases row.incarnation.keep_alive_owed <;> decide
  have ha : (if row.incarnation.ack_owed = true then 1 else 0) ≤ 1 := by split <;> decide
  have hnx : seq.LIMIT.val - min row.incarnation.send.next.val seq.LIMIT.val ≤ seq.LIMIT.val := Nat.sub_le _ _
  have hmul1 : synUnsentBit row * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) ≤
      1 * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) := Nat.mul_le_mul_right _ h1
  have hmul2 : (seq.LIMIT.val - min row.incarnation.send.next.val seq.LIMIT.val) * (4 * (seq.LIMIT.val + 4)) ≤
      seq.LIMIT.val * (4 * (seq.LIMIT.val + 4)) := Nat.mul_le_mul_right _ hnx
  have hexp : ∀ n : Nat,
      1 * ((n + 1) * (4 * (n + 4))) + n * (4 * (n + 4)) + 4 * (n + 4) =
      2 * ((n + 1) * (4 * (n + 4))) := fun n => by ring
  have he := hexp seq.LIMIT.val
  omega

/-- The retry budget counts each outbound MSS that preparation can use.
A tentative reopen includes its saved TIME-WAIT row so restoring it
cannot increase the budget. -/
def rowMssBudget {B E : Type} (row : conn.Conn B E) : Nat :=
  (match row.incarnation.state with
    | .Closed | .Listen => 0
    | _ => row.incarnation.agreed.send_mss.val) +
  ((row.reopen.saved.map fun saved => saved.agreed.send_mss.val).getD 0)

theorem rowMssBudget_le {B E : Type} (row : conn.Conn B E) :
    rowMssBudget row ≤ 2 * U64.max := by
  have live : row.incarnation.agreed.send_mss.val ≤ U64.max := by scalar_tac
  unfold rowMssBudget
  cases saved : row.reopen.saved with
  | none => cases row.incarnation.state <;> simp_all <;> omega
  | some old =>
    have savedBound : old.agreed.send_mss.val ≤ U64.max := by scalar_tac
    cases row.incarnation.state <;> simp_all <;> omega

theorem rowMssBudget_eq {B E : Type} {before after : conn.Conn B E}
    (state : after.incarnation.state = before.incarnation.state)
    (mss : after.incarnation.agreed.send_mss = before.incarnation.agreed.send_mss)
    (saved : after.reopen.saved = before.reopen.saved) :
    rowMssBudget after = rowMssBudget before := by
  unfold rowMssBudget
  rw [state, mss, saved]

theorem rowMssBudget_live_lt {B E : Type} {before after : conn.Conn B E}
    (tuple : HasFourTuple before.incarnation.state)
    (state : after.incarnation.state = before.incarnation.state)
    (mss : after.incarnation.agreed.send_mss.val < before.incarnation.agreed.send_mss.val)
    (saved : after.reopen.saved = before.reopen.saved) :
    rowMssBudget after < rowMssBudget before := by
  unfold rowMssBudget
  rw [state, saved]
  cases live : before.incarnation.state <;>
    first | exact Nat.add_lt_add_right mss _ | simp [HasFourTuple, live] at tuple

/-! ## Host-level `burst` definition and tier bounds -/

section BurstDef

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

def B1 : Nat := (Usize.max + 1) * B_ROW
def B2 : Nat := 2 * (Usize.max + 1)
def B3 : Nat := 6 * (Usize.max + 1) + 1
def B4 : Nat := 3 * (Usize.max + 1)
def B5 : Nat := 2

noncomputable def L1 (s : Tcp M Bf Rn Rw Ow) : Nat := sumRows mem s.rows rowSendProgress
noncomputable def L2 (s : Tcp M Bf Rn Rw Ow) : Nat := s.owed_len.val + sumRows mem s.rows resetBit
noncomputable def L3 (s : Tcp M Bf Rn Rw Ow) : Nat := sumRows mem s.rows (tickingCount s.clock)
noncomputable def L4 (s : Tcp M Bf Rn Rw Ow) : Nat := sumRows mem s.rows probeAnsBit
def L5 (s : Tcp M Bf Rn Rw Ow) : Nat :=
  if s.deferred_mask ≠ 0#u8 ∧ s.deferred_at.val < s.clock.val then 1 else 0
def L6 (s : Tcp M Bf Rn Rw Ow) : Nat := seq.FAR.val - s.clock.val

/-- 6-level lexicographic `burst` measure for Clauses 5 & 6 of `Phase4Timers.progress_step`. -/
noncomputable def burst (s : Tcp M Bf Rn Rw Ow) : Nat :=
  lex6 B1 B2 B3 B4 B5 (L6 s) (L5 s) (L4 mem s) (L3 mem s) (L2 mem s) (L1 mem s)

def B_MSS : Nat := Usize.max * (2 * U64.max) + 1

noncomputable def mssBudget (s : Tcp M Bf Rn Rw Ow) : Nat :=
  sumRows mem s.rows rowMssBudget

/-- A path-MTU retry consumes MSS budget while keeping every earlier tier. -/
noncomputable def retryBurst (s : Tcp M Bf Rn Rw Ow) : Nat :=
  burst mem s * B_MSS + mssBudget mem s

theorem mssBudget_lt (s : Tcp M Bf Rn Rw Ow) : mssBudget mem s < B_MSS :=
  Nat.lt_succ_of_le (sumRows_le_mul mem s.rows rowMssBudget _ rowMssBudget_le)

theorem retryBurst_le {s s' : Tcp M Bf Rn Rw Ow}
    (previous : burst mem s' ≤ burst mem s) (mss : mssBudget mem s' ≤ mssBudget mem s) :
    retryBurst mem s' ≤ retryBurst mem s :=
  lex2_le previous mss

theorem retryBurst_lt_of_burst {s s' : Tcp M Bf Rn Rw Ow}
    (previous : burst mem s' < burst mem s) : retryBurst mem s' < retryBurst mem s :=
  lex2_lt_left previous (mssBudget_lt mem s')

theorem burst_le_of_retryBurst_le {s s' : Tcp M Bf Rn Rw Ow}
    (bound : retryBurst mem s' ≤ retryBurst mem s) : burst mem s' ≤ burst mem s := by
  by_contra larger
  exact (not_lt_of_ge bound) (retryBurst_lt_of_burst mem (Nat.lt_of_not_ge larger))

theorem retryBurst_lt_of_mss {s s' : Tcp M Bf Rn Rw Ow}
    (previous : burst mem s' = burst mem s) (mss : mssBudget mem s' < mssBudget mem s) :
    retryBurst mem s' < retryBurst mem s := by
  unfold retryBurst
  rw [previous]
  exact Nat.add_lt_add_left mss _

theorem mssBudget_update {s s' : Tcp M Bf Rn Rw Ow} {n i : Usize}
    {before after : conn.Conn Bf Rn}
    (oldCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (newCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows = ok n)
    (bound : i.val < n.val)
    (oldRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some before))
    (newRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some after))
    (other : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) :
    mssBudget mem s' + rowMssBudget before = mssBudget mem s + rowMssBudget after :=
  sumRows_update mem s.rows s'.rows rowMssBudget n i before after
    oldCount newCount bound oldRead newRead other

theorem L1_lt (s : Tcp M Bf Rn Rw Ow) : L1 mem s < B1 := by
  unfold L1 B1
  have hle := sumRows_le_mul mem s.rows rowSendProgress B_ROW (fun r => Nat.le_of_lt (rowSendProgress_lt r))
  have hpos := B_ROW_pos
  have : Usize.max * B_ROW + B_ROW = (Usize.max + 1) * B_ROW := by rw [Nat.add_mul, Nat.one_mul]
  omega

theorem L2_lt (s : Tcp M Bf Rn Rw Ow) : L2 mem s < B2 := by
  unfold L2 B2
  have h1 := usize_le_max s.owed_len
  have h2 := sumRows_le_mul mem s.rows resetBit 1 resetBit_le
  rw [Nat.mul_one] at h2
  omega

theorem L3_lt (s : Tcp M Bf Rn Rw Ow) : L3 mem s < B3 := by
  unfold L3 B3
  have h := sumRows_le_mul mem s.rows (tickingCount s.clock) 6 (tickingCount_le s.clock)
  omega

theorem L4_lt (s : Tcp M Bf Rn Rw Ow) : L4 mem s < B4 := by
  unfold L4 B4
  have h := sumRows_le_mul mem s.rows probeAnsBit 3 probeAnsBit_le
  omega

theorem L5_lt (s : Tcp M Bf Rn Rw Ow) : L5 s < B5 := by
  unfold L5 B5; split <;> decide

theorem burst_lt_of_clock_gt {s s' : Tcp M Bf Rn Rw Ow}
    (hlt : s.clock.val < s'.clock.val) : burst mem s' < burst mem s := by
  have hfar : s'.clock.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
  unfold burst
  exact lex6_lt_6 (L1_lt mem s') (L2_lt mem s') (L3_lt mem s') (L4_lt mem s') (L5_lt s')
    (by unfold L6; omega)

theorem burst_lt_of_L5 {s s' : Tcp M Bf Rn Rw Ow}
    (hclk : s'.clock = s.clock) (h5 : L5 s' < L5 s) : burst mem s' < burst mem s := by
  unfold burst
  rw [show L6 s' = L6 s by unfold L6; rw [hclk]]
  exact lex6_lt_5 (L1_lt mem s') (L2_lt mem s') (L3_lt mem s') (L4_lt mem s') h5

theorem burst_lt_of_L4 {s s' : Tcp M Bf Rn Rw Ow}
    (hclk : s'.clock = s.clock) (h5 : L5 s' ≤ L5 s) (h4 : L4 mem s' < L4 mem s) :
    burst mem s' < burst mem s := by
  unfold burst
  rw [show L6 s' = L6 s by unfold L6; rw [hclk]]
  exact lex6_lt_4 (L1_lt mem s') (L2_lt mem s') (L3_lt mem s') (L4_lt mem s') h5 h4

theorem burst_lt_of_L3 {s s' : Tcp M Bf Rn Rw Ow}
    (hclk : s'.clock = s.clock) (h5 : L5 s' ≤ L5 s) (h4 : L4 mem s' ≤ L4 mem s)
    (h3 : L3 mem s' < L3 mem s) : burst mem s' < burst mem s := by
  unfold burst
  rw [show L6 s' = L6 s by unfold L6; rw [hclk]]
  exact lex6_lt_3 (L1_lt mem s') (L2_lt mem s') (L3_lt mem s') (L4_lt mem s') h5 h4 h3

theorem burst_lt_of_L2 {s s' : Tcp M Bf Rn Rw Ow}
    (hclk : s'.clock = s.clock) (h5 : L5 s' ≤ L5 s) (h4 : L4 mem s' ≤ L4 mem s)
    (h3 : L3 mem s' ≤ L3 mem s) (h2 : L2 mem s' < L2 mem s) :
    burst mem s' < burst mem s := by
  unfold burst
  rw [show L6 s' = L6 s by unfold L6; rw [hclk]]
  exact lex6_lt_2 (L1_lt mem s') (L2_lt mem s') (L3_lt mem s') (L4_lt mem s') h5 h4 h3 h2

theorem burst_lt_of_L1 {s s' : Tcp M Bf Rn Rw Ow}
    (hclk : s'.clock = s.clock) (h5 : L5 s' ≤ L5 s) (h4 : L4 mem s' ≤ L4 mem s)
    (h3 : L3 mem s' ≤ L3 mem s) (h2 : L2 mem s' ≤ L2 mem s) (h1 : L1 mem s' < L1 mem s) :
    burst mem s' < burst mem s := by
  unfold burst
  rw [show L6 s' = L6 s by unfold L6; rw [hclk]]
  exact lex6_lt_1 (L1_lt mem s') (L2_lt mem s') (L3_lt mem s') (L4_lt mem s') h5 h4 h3 h2 h1

theorem burst_le_of_eq_or_lt {s s' : Tcp M Bf Rn Rw Ow}
    (hclk : s'.clock = s.clock) (h5 : L5 s' ≤ L5 s) (h4 : L4 mem s' ≤ L4 mem s)
    (h3 : L3 mem s' ≤ L3 mem s) (h2 : L2 mem s' ≤ L2 mem s) (h1 : L1 mem s' ≤ L1 mem s) :
    burst mem s' ≤ burst mem s := by
  unfold burst
  rw [show L6 s' = L6 s by unfold L6; rw [hclk]]
  exact lex6_le (L1_lt mem s') (L2_lt mem s') (L3_lt mem s') (L4_lt mem s') h5 h4 h3 h2 h1

/-! ## Per-row lexicographic order (`rowBurstLe`, `rowBurstLt`) -/

def rowBurstLe (clk : U64) (r1 r2 : conn.Conn Bf Rn) : Prop :=
  probeAnsBit r2 < probeAnsBit r1 ∨
  (probeAnsBit r2 = probeAnsBit r1 ∧
    (tickingCount clk r2 < tickingCount clk r1 ∨
      (tickingCount clk r2 = tickingCount clk r1 ∧
        (resetBit r2 < resetBit r1 ∨
          (resetBit r2 = resetBit r1 ∧ rowSendProgress r2 ≤ rowSendProgress r1)))))

def rowBurstLt (clk : U64) (r1 r2 : conn.Conn Bf Rn) : Prop :=
  probeAnsBit r2 < probeAnsBit r1 ∨
  (probeAnsBit r2 = probeAnsBit r1 ∧
    (tickingCount clk r2 < tickingCount clk r1 ∨
      (tickingCount clk r2 = tickingCount clk r1 ∧
        (resetBit r2 < resetBit r1 ∨
          (resetBit r2 = resetBit r1 ∧ rowSendProgress r2 < rowSendProgress r1)))))

theorem rowBurstLe_refl (clk : U64) (r : conn.Conn Bf Rn) : rowBurstLe clk r r :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩⟩

theorem rowBurstLe_trans {clk : U64} {r1 r2 r3 : conn.Conn Bf Rn}
    (h12 : rowBurstLe clk r1 r2) (h23 : rowBurstLe clk r2 r3) : rowBurstLe clk r1 r3 := by
  rcases h12 with h4 | ⟨h4e, h3 | ⟨h3e, h2 | ⟨h2e, h1⟩⟩⟩
  · rcases h23 with h4' | ⟨h4e', _⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rcases h23 with h4' | ⟨h4e', h3' | ⟨h3e', _⟩⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
  · rcases h23 with h4' | ⟨h4e', h3' | ⟨h3e', h2' | ⟨h2e', _⟩⟩⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    · exact Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
    · exact Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
  · rcases h23 with h4' | ⟨h4e', h3' | ⟨h3e', h2' | ⟨h2e', h1'⟩⟩⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    · exact Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
    · exact Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, le_trans h1' h1⟩⟩⟩

theorem burst_le_of_row_update {s s' : Tcp M Bf Rn Rw Ow} {n at_ : Usize} {r1 r2 : conn.Conn Bf Rn}
    (hclk : s'.clock = s.clock)
    (hL5 : L5 s' ≤ L5 s)
    (howed : s'.owed_len.val ≤ s.owed_len.val)
    (hcnt1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hcnt2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows = ok n)
    (hlt : at_.val < n.val)
    (hr1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some r1))
    (hr2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some r2))
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hrow : rowBurstLe s.clock r1 r2) :
    burst mem s' ≤ burst mem s := by
  have hu4 := sumRows_update mem s.rows s'.rows probeAnsBit n at_ r1 r2 hcnt1 hcnt2 hlt hr1 hr2 hother
  have hu3 := sumRows_update mem s.rows s'.rows (tickingCount s.clock) n at_ r1 r2 hcnt1 hcnt2 hlt hr1 hr2 hother
  have hu2 := sumRows_update mem s.rows s'.rows resetBit n at_ r1 r2 hcnt1 hcnt2 hlt hr1 hr2 hother
  have hu1 := sumRows_update mem s.rows s'.rows rowSendProgress n at_ r1 r2 hcnt1 hcnt2 hlt hr1 hr2 hother
  have hL3_eq : L3 mem s' = sumRows mem s'.rows (tickingCount s.clock) := by unfold L3; rw [hclk]
  rcases hrow with h4 | ⟨h4e, h3 | ⟨h3e, h2 | ⟨h2e, h1⟩⟩⟩
  · exact Nat.le_of_lt (burst_lt_of_L4 mem hclk hL5 (by unfold L4; omega))
  · exact Nat.le_of_lt (burst_lt_of_L3 mem hclk hL5 (by unfold L4; omega) (by rw [hL3_eq]; unfold L3; omega))
  · exact Nat.le_of_lt (burst_lt_of_L2 mem hclk hL5 (by unfold L4; omega) (by rw [hL3_eq]; unfold L3; omega)
      (by unfold L2; omega))
  · exact burst_le_of_eq_or_lt mem hclk hL5 (by unfold L4; omega) (by rw [hL3_eq]; unfold L3; omega)
      (by unfold L2; omega) (by unfold L1; omega)

theorem burst_lt_of_row_update {s s' : Tcp M Bf Rn Rw Ow} {n at_ : Usize} {r1 r2 : conn.Conn Bf Rn}
    (hclk : s'.clock = s.clock)
    (hL5 : L5 s' ≤ L5 s)
    (howed : s'.owed_len.val ≤ s.owed_len.val)
    (hcnt1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hcnt2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows = ok n)
    (hlt : at_.val < n.val)
    (hr1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some r1))
    (hr2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some r2))
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hrow : rowBurstLt s.clock r1 r2) :
    burst mem s' < burst mem s := by
  have hu4 := sumRows_update mem s.rows s'.rows probeAnsBit n at_ r1 r2 hcnt1 hcnt2 hlt hr1 hr2 hother
  have hu3 := sumRows_update mem s.rows s'.rows (tickingCount s.clock) n at_ r1 r2 hcnt1 hcnt2 hlt hr1 hr2 hother
  have hu2 := sumRows_update mem s.rows s'.rows resetBit n at_ r1 r2 hcnt1 hcnt2 hlt hr1 hr2 hother
  have hu1 := sumRows_update mem s.rows s'.rows rowSendProgress n at_ r1 r2 hcnt1 hcnt2 hlt hr1 hr2 hother
  have hL3_eq : L3 mem s' = sumRows mem s'.rows (tickingCount s.clock) := by unfold L3; rw [hclk]
  rcases hrow with h4 | ⟨h4e, h3 | ⟨h3e, h2 | ⟨h2e, h1⟩⟩⟩
  · exact burst_lt_of_L4 mem hclk hL5 (by unfold L4; omega)
  · exact burst_lt_of_L3 mem hclk hL5 (by unfold L4; omega) (by rw [hL3_eq]; unfold L3; omega)
  · exact burst_lt_of_L2 mem hclk hL5 (by unfold L4; omega) (by rw [hL3_eq]; unfold L3; omega)
      (by unfold L2; omega)
  · exact burst_lt_of_L1 mem hclk hL5 (by unfold L4; omega) (by rw [hL3_eq]; unfold L3; omega)
      (by unfold L2; omega) (by unfold L1; omega)

/-! ## Unconditional host-level `burst` transitions -/

theorem clear_deferred_burst_lt
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hdm : s.deferred_mask ≠ 0#u8)
    (hlt : s.deferred_at.val < s.clock.val)
    (hcd : Tcp.clear_deferred mem s = ok s1) :
    burst mem s1 < burst mem s := by
  obtain ⟨t', ht', _, _⟩ := clear_deferred_spec mem hRows s (fun _ => ⟨n, hcnt⟩)
  rw [ht'] at hcd; obtain rfl := ok_inj hcd
  have hclk : (TcpLayerTopTimersDeferred.cleared s t').clock = s.clock := rfl
  apply burst_lt_of_L5 mem hclk
  unfold L5 TcpLayerTopTimersDeferred.cleared
  simp [hdm, hlt]

theorem take_owed_burst_lt (s s1 : Tcp M Bf Rn Rw Ow) (owed : Owed)
    (h : Tcp.take_owed mem s = ok (owed, s1)) :
    burst mem s1 < burst mem s := by
  unfold Tcp.take_owed at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i1, _, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨hi2_le, hi2_eq⟩ := sub_ok s.owed_len 1#usize i2 hi2
  split at h
  · rename_i h0
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hs1⟩; subst hs1
    let s1' : Tcp M Bf Rn Rw Ow :=
      { s with owed_start := i1, owed_len := i2,
               deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED, deferred_at := seq.FAR }
    have hL5_le : L5 s1' ≤ L5 s := by
      unfold L5; dsimp only [s1']; simp [h0]
    exact burst_lt_of_L2 mem rfl hL5_le (le_refl _) (le_refl _)
      (by
        unfold L2
        change i2.val + sumRows mem s.rows resetBit < s.owed_len.val + sumRows mem s.rows resetBit
        have : (1#usize).val = 1 := rfl
        omega)
  · rcases Prod.mk.inj (ok_inj h) with ⟨_, hs1⟩; subst hs1
    let s1' : Tcp M Bf Rn Rw Ow :=
      { s with owed_start := i1, owed_len := i2,
               deferred_mask := s.deferred_mask &&& ~~~DEFERRED_OWED }
    have hL5_le : L5 s1' ≤ L5 s := by
      unfold L5
      dsimp only [s1']
      split
      · rename_i h1
        have hdm_ne : s.deferred_mask ≠ 0#u8 := by
          intro h0; apply h1.1; rw [h0]
          apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        split
        · exact le_refl _
        · rename_i hn2; exact absurd ⟨hdm_ne, h1.2⟩ hn2
      · exact Nat.zero_le _
    exact burst_lt_of_L2 mem rfl hL5_le (le_refl _) (le_refl _)
      (by
        unfold L2
        change i2.val + sumRows mem s.rows resetBit < s.owed_len.val + sumRows mem s.rows resetBit
        have : (1#usize).val = 1 := rfl
        omega)

private theorem owe_with_burst_fields
    (s s1 : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (rep : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (h : Tcp.owe_with_ts mem s ends rep tos hop ts_p ts_v ts_e = ok s1) :
    s1.rows = s.rows ∧ s1.clock = s.clock ∧
    s1.deferred_mask = s.deferred_mask ∧ s1.deferred_at = s.deferred_at ∧
    s1.owed_len.val ≤ s.owed_len.val + 1 := by
  unfold Tcp.owe_with_ts at h
  obtain ⟨⟨places, back⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_succ _⟩
  · cases rep with
    | None =>
      obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, Nat.le_succ _⟩
    | Reset _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      have hiv : i.val = s.owed_len.val + 1 := add_ok s.owed_len 1#usize i hi
      obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, le_of_eq hiv⟩
    | ResetAck _ =>
      simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      have hiv : i.val = s.owed_len.val + 1 := add_ok s.owed_len 1#usize i hi
      obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, le_of_eq hiv⟩

theorem offer_reset_burst_and_retry_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (o : Option Usize) (n : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (h : Tcp.offer_reset mem s at_ now = ok (o, s1)) :
    burst mem s1 ≤ burst mem s ∧ retryBurst mem s1 ≤ retryBurst mem s := by
  unfold Tcp.offer_reset at h
  obtain ⟨places, _, h⟩ := bind_ok_inv h
  dsimp only at h
  split at h
  · rcases Prod.mk.inj (ok_inj h) with ⟨_, hs1⟩; subst hs1; exact ⟨le_refl _, le_refl _⟩
  · by_cases hgt : s.clock.val < Machines.callTime now
    · rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
      have hst_clk : (stepped s now).clock.val = Machines.callTime now := by
        rw [stepped_clock, effNow_val]; omega
      have hs1_clk : s1.clock.val = Machines.callTime now := by
        obtain ⟨⟨o0, back0⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        cases o0 with
        | none =>
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hs1⟩; subst hs1; exact hst_clk
        | some row =>
          cases hr : row.reset with
          | None =>
            simp only [hr] at h
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hs1⟩; subst hs1; exact hst_clk
          | Owed ends sq tos hop ts_p ts_v ts_e =>
            simp only [hr] at h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨o1, _, h⟩ := bind_ok_inv h
            have hs1_eq : s1 = { s2 with prepared := Prepared.Reset } := by
              cases hts : o1.ts_present with
              | false =>
                simp only [hts, Bool.false_eq_true, ↓reduceIte] at h
                exact (Prod.mk.inj (ok_inj h)).2.symm
              | true =>
                simp only [hts, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                exact (Prod.mk.inj (ok_inj h)).2.symm
            subst hs1_eq
            obtain ⟨_, hclk2, _, _, _⟩ := owe_with_burst_fields mem _ s2 ends (.Reset sq) tos hop ts_p ts_v ts_e hs2
            change s2.clock.val = Machines.callTime now; rw [hclk2]; exact hst_clk
      have lowers := burst_lt_of_clock_gt mem (s := s) (s' := s1) (by omega)
      exact ⟨Nat.le_of_lt lowers, Nat.le_of_lt (retryBurst_lt_of_burst mem lowers)⟩
    · rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
      have hstep_eq : stepped s now = s := by
        unfold stepped
        have hng : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
          have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
          rwa [TcpLayerStepClock.clockAt_val] at hv)
        simp [hng]
      rw [hstep_eq] at h
      obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
      rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
      cases o0 with
      | none =>
        have hbn : back0 none = s.rows := hRows.2.2.2 s.rows at_ back0 hmut0
        rcases Prod.mk.inj (ok_inj h) with ⟨_, hs1⟩; subst hs1
        have : { s with rows := back0 none } = s := by rw [hbn]
        rw [this]
        exact ⟨le_refl _, le_refl _⟩
      | some row =>
        cases hr : row.reset with
        | None =>
          simp only [hr] at h
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hs1⟩; subst hs1
          obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
          have selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = ok (some row) := by
            rw [hread1 at_]; simp
          have other j (hj : j ≠ at_) :
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
            rw [hread1 j]; simp [hj]
          have previous := burst_le_of_row_update mem (s := s) (s' := { s with rows := back0 (some row) })
            rfl (le_refl _) (le_refl _) hcnt (hc1.trans hcnt) hat hrow0 selected other (rowBurstLe_refl s.clock row)
          have mss := mssBudget_update mem (s := s) (s' := { s with rows := back0 (some row) })
            hcnt (hc1.trans hcnt) hat hrow0 selected other
          exact ⟨previous, retryBurst_le mem previous (by omega)⟩
        | Owed ends sq tos hop ts_p ts_v ts_e =>
          simp only [hr] at h
          obtain ⟨⟨st', b⟩, hst', h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨b1, _, h⟩ := bind_ok_inv h
          obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨o1, _, h⟩ := bind_ok_inv h
          have hs1_eq : s1 = { s2 with prepared := Prepared.Reset } := by
            cases hts : o1.ts_present with
            | false =>
              simp only [hts, Bool.false_eq_true, ↓reduceIte] at h
              exact (Prod.mk.inj (ok_inj h)).2.symm
            | true =>
              simp only [hts, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              exact (Prod.mk.inj (ok_inj h)).2.symm
          subst hs1_eq
          have hst_eq : st' = row.incarnation.state := by
            cases hs : row.incarnation.state <;> rw [hs] at hst' <;> exact (Prod.mk.inj (ok_inj hst')).1.symm
          subst hst_eq
          let r2 : conn.Conn Bf Rn := { row with incarnation.state := row.incarnation.state, owes := b1, reset := conn.Reset.None }
          obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 r2
          obtain ⟨hrows2, hclk2, hdm2, hda2, howed2⟩ :=
            owe_with_burst_fields mem _ s2 ends (.Reset sq) tos hop ts_p ts_v ts_e hs2
          dsimp only at hrows2 hclk2 hdm2 hda2 howed2
          have hclk2' : ({ s2 with prepared := Prepared.Reset } : Tcp M Bf Rn Rw Ow).clock = s.clock := hclk2
          have hcnt2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n := by
            rw [hrows2]; exact hc1.trans hcnt
          have hhr2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = ok (some r2) := by
            rw [hrows2, hread1 at_]; simp
          have hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
            intro j hj; rw [hrows2, hread1 j]; simp [hj]
          have hu4 := sumRows_update mem s.rows s2.rows probeAnsBit n at_ row r2 hcnt hcnt2 hat hrow0 hhr2 hother
          have hu3 := sumRows_update mem s.rows s2.rows (tickingCount s.clock) n at_ row r2 hcnt hcnt2 hat hrow0 hhr2 hother
          have hu2 := sumRows_update mem s.rows s2.rows resetBit n at_ row r2 hcnt hcnt2 hat hrow0 hhr2 hother
          have hu1 := sumRows_update mem s.rows s2.rows rowSendProgress n at_ row r2 hcnt hcnt2 hat hrow0 hhr2 hother
          have hp4 : probeAnsBit r2 = probeAnsBit row := rfl
          have hp3 : tickingCount s.clock r2 = tickingCount s.clock row := rfl
          have hp1 : rowSendProgress r2 = rowSendProgress row := rfl
          have hp2_row : resetBit row = 1 := by unfold resetBit; rw [hr]
          have hp2_r2 : resetBit r2 = 0 := rfl
          have hL4 : L4 mem { s2 with prepared := Prepared.Reset } ≤ L4 mem s := by
            unfold L4; change sumRows mem s2.rows probeAnsBit ≤ sumRows mem s.rows probeAnsBit; omega
          have hL3 : L3 mem { s2 with prepared := Prepared.Reset } ≤ L3 mem s := by
            unfold L3; change sumRows mem s2.rows (tickingCount s2.clock) ≤ sumRows mem s.rows (tickingCount s.clock)
            rw [hclk2]; omega
          have hL2 : L2 mem { s2 with prepared := Prepared.Reset } ≤ L2 mem s := by
            unfold L2; change s2.owed_len.val + sumRows mem s2.rows resetBit ≤ s.owed_len.val + sumRows mem s.rows resetBit
            omega
          have hL1 : L1 mem { s2 with prepared := Prepared.Reset } ≤ L1 mem s := by
            unfold L1; change sumRows mem s2.rows rowSendProgress ≤ sumRows mem s.rows rowSendProgress; omega
          have hL5 : L5 ({ s2 with prepared := Prepared.Reset } : Tcp M Bf Rn Rw Ow) ≤ L5 s := by
            unfold L5
            change (if s2.deferred_mask ≠ 0#u8 ∧ s2.deferred_at.val < s2.clock.val then 1 else 0) ≤ _
            rw [hdm2, hda2, hclk2]
          have previous := burst_le_of_eq_or_lt mem hclk2' hL5 hL4 hL3 hL2 hL1
          have mss := mssBudget_update mem (s := s) (s' := { s2 with prepared := Prepared.Reset })
            hcnt hcnt2 hat hrow0 hhr2 hother
          have same : rowMssBudget r2 = rowMssBudget row := rfl
          exact ⟨previous, retryBurst_le mem previous (by omega)⟩

theorem offer_reset_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (o : Option Usize) (n : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (h : Tcp.offer_reset mem s at_ now = ok (o, s1)) :
    burst mem s1 ≤ burst mem s :=
  (offer_reset_burst_and_retry_le mem hRows s s1 at_ now o n hcnt hat h).1

theorem write_chosen_reset_burst_lt (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8)
    (hp : s.prepared = Prepared.Reset)
    (h : Tcp.write_chosen mem s now out = ok (s'', out')) :
    burst mem s'' < burst mem s := by
  unfold Tcp.write_chosen at h
  rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
  have hp' : (stepped s now).prepared = Prepared.Reset := by unfold stepped; split <;> exact hp
  simp only [hp'] at h
  obtain ⟨⟨s2, out1⟩, hwr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  rcases Prod.mk.inj (ok_inj h) with ⟨hs'', _⟩; subst hs''
  unfold Tcp.write_reset at hwr
  obtain ⟨⟨owed, s3⟩, htake, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
  obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
  obtain ⟨⟨_, _⟩, _, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
  simp only [lift, bind_ok] at hwr
  obtain ⟨⟨_, _⟩, _, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
  rcases Prod.mk.inj (ok_inj hwr) with ⟨hs2, _⟩; subst hs2
  have htake_lt := take_owed_burst_lt mem (stepped s now) s3 owed htake
  have hprep_eq : burst mem { s3 with prepared := Prepared.Nothing } = burst mem s3 := rfl
  rw [hprep_eq]
  by_cases hgt : s.clock.val < Machines.callTime now
  · have hclk_s3 : s3.clock = (stepped s now).clock := by
      unfold Tcp.take_owed at htake
      obtain ⟨_, _, htake⟩ := bind_ok_inv htake
      obtain ⟨_, _, htake⟩ := bind_ok_inv htake
      obtain ⟨_, _, htake⟩ := bind_ok_inv htake
      obtain ⟨_, _, htake⟩ := bind_ok_inv htake
      simp only [lift, bind_ok] at htake
      split at htake <;> (rcases Prod.mk.inj (ok_inj htake) with ⟨_, hs3⟩; rw [← hs3])
    have hclk_gt : s.clock.val < s3.clock.val := by rw [hclk_s3, stepped_clock, effNow_val]; omega
    exact burst_lt_of_clock_gt mem hclk_gt
  · have hstep_eq : stepped s now = s := by
      unfold stepped
      have hng : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
        have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
        rwa [TcpLayerStepClock.clockAt_val] at hv)
      simp [hng]
    rw [hstep_eq] at htake_lt
    exact htake_lt

theorem unsent_chosen_reset_burst_lt (s s'' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hp : s.prepared = Prepared.Reset)
    (h : Tcp.unsent_chosen mem s now = ok s'') :
    burst mem s'' < burst mem s := by
  unfold Tcp.unsent_chosen at h
  rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
  have hp' : (stepped s now).prepared = Prepared.Reset := by unfold stepped; split <;> exact hp
  simp only [hp'] at h
  obtain ⟨⟨owed, s2⟩, htake, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain rfl := ok_inj h
  have htake_lt := take_owed_burst_lt mem (stepped s now) s2 owed htake
  have hprep_eq : burst mem { s2 with prepared := Prepared.Nothing } = burst mem s2 := rfl
  rw [hprep_eq]
  by_cases hgt : s.clock.val < Machines.callTime now
  · have hclk_s2 : s2.clock = (stepped s now).clock := by
      unfold Tcp.take_owed at htake
      obtain ⟨_, _, htake⟩ := bind_ok_inv htake
      obtain ⟨_, _, htake⟩ := bind_ok_inv htake
      obtain ⟨_, _, htake⟩ := bind_ok_inv htake
      obtain ⟨_, _, htake⟩ := bind_ok_inv htake
      simp only [lift, bind_ok] at htake
      split at htake <;> (rcases Prod.mk.inj (ok_inj htake) with ⟨_, hs2⟩; rw [← hs2])
    have hclk_gt : s.clock.val < s2.clock.val := by rw [hclk_s2, stepped_clock, effNow_val]; omega
    exact burst_lt_of_clock_gt mem hclk_gt
  · have hstep_eq : stepped s now = s := by
      unfold stepped
      have hng : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
        have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
        rwa [TcpLayerStepClock.clockAt_val] at hv)
      simp [hng]
    rw [hstep_eq] at htake_lt
    exact htake_lt

private def refusalClearsPersist {B E : Type} (sent : conn.Conn B E) : Bool :=
  match sent.incarnation.congestion.recovery with
  | .Timeout => decide (sent.send.next = sent.send.una ∧
      sent.send.next ≠ sent.send.max ∧ sent.timers.persist ≠ seq.FAR)
  | _ => false

private def minDeadline (a b : U64) : U64 := if a < b then a else b

private theorem minDeadline_val (a b : U64) : (minDeadline a b).val = min a.val b.val := by
  unfold minDeadline
  split <;> rename_i order
  · have lt : a.val < b.val := by simpa [UScalar.lt_equiv] using order
    exact (Nat.min_eq_left lt.le).symm
  · have nlt : ¬ a.val < b.val := by simpa [UScalar.lt_equiv] using order
    exact (Nat.min_eq_right (Nat.le_of_not_gt nlt)).symm

private def refusalWake (t : conn.Timers) : U64 :=
  minDeadline (minDeadline (minDeadline t.retransmit seq.FAR)
    (minDeadline t.time_wait t.ack)) t.idle

private theorem minDeadline_ok (a b : U64) : seq.min64 a b = ok (minDeadline a b) := by
  unfold seq.min64 minDeadline
  split <;> rfl

private theorem refusalWake_settle (t : conn.Timers) :
    conn.Timers.settle { t with persist := seq.FAR } =
      ok { t with persist := seq.FAR, wake := refusalWake t } := by
  unfold conn.Timers.settle refusalWake
  simp only [minDeadline_ok, bind_ok]

/-- A refusal records the send result, moves the cursor to the end of the
existing flight in timeout recovery, and clears the persist deadline tied to
leaving the oldest byte. -/
def refusedRow {B E : Type} (sent : conn.Conn B E) : conn.Conn B E :=
  { sent with
    incarnation.send.next := match sent.incarnation.congestion.recovery with
      | .Timeout => sent.incarnation.send.max
      | _ => sent.incarnation.send.next
    incarnation.timers.persist :=
      if refusalClearsPersist sent then seq.FAR else sent.timers.persist
    incarnation.timers.wake :=
      if refusalClearsPersist sent then refusalWake sent.timers else sent.timers.wake }


/-- Whether a planned segment occupies sequence space: text, a SYN or a FIN. -/
def planOccupies (p : output.Plan) : Bool :=
  p.text > 0#u64 || (p.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8

/-- The recovery phase a refusal acts on: the row's own when the refused segment
occupied sequence space, none when it was an acknowledgment alone. -/
def refusalPhase {B E : Type} (occ : Bool) (sent : conn.Conn B E) : congestion.Recovery :=
  if occ then sent.incarnation.congestion.recovery else .None

/-- The row after a refusal of a segment that occupied sequence space (`occ`) or did not:
an acknowledgment alone sent nothing of the flight and leaves the row as `sent` made it. -/
def unsentAfterSent {B E : Type} (occ : Bool) (sent : conn.Conn B E) : conn.Conn B E :=
  { sent with
    incarnation.send.next := match refusalPhase occ sent with
      | .Timeout => sent.incarnation.send.max
      | _ => sent.incarnation.send.next
    incarnation.timers.persist :=
      if occ && refusalClearsPersist sent then seq.FAR else sent.timers.persist
    incarnation.timers.wake :=
      if occ && refusalClearsPersist sent then refusalWake sent.timers else sent.timers.wake }

theorem unsentAfterSent_true {B E : Type} (sent : conn.Conn B E) :
    unsentAfterSent true sent = refusedRow sent := rfl

theorem unsentAfterSent_false {B E : Type} (sent : conn.Conn B E) :
    unsentAfterSent false sent = sent := rfl

theorem refusalPhase_timeout {B E : Type} {occ : Bool} {sent : conn.Conn B E}
    (h : refusalPhase occ sent = .Timeout) :
    occ = true ∧ sent.incarnation.congestion.recovery = .Timeout := by
  cases occ
  · exact absurd h (by simp [refusalPhase])
  · exact ⟨rfl, h⟩

theorem refused_after_sent_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (sent : conn.Conn B E) (plan : output.Plan) :
    output.Conn.refused_after_sent iR iM eR eM sent plan =
      ok (unsentAfterSent (planOccupies plan) sent) := by
  unfold output.Conn.refused_after_sent
  simp only [lift, bind_ok]
  cases occ : planOccupies plan
  · have hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false := occ
    rw [unsentAfterSent_false]
    cases phase : sent.incarnation.congestion.recovery <;>
      simp only [hocc, uncurry_apply_pair, bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
      rw [← phase]
  have hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true := occ
  rw [unsentAfterSent_true]
  simp only [hocc, Bool.true_and]
  unfold refusedRow refusalClearsPersist
  cases phase : sent.incarnation.congestion.recovery <;>
    simp only [phase, uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte]
  case None => rw [← phase]
  case Fast => rw [← phase]
  case Timeout =>
    by_cases rewound : sent.send.next = sent.send.una <;>
      by_cases moves : sent.send.next ≠ sent.send.max <;>
      by_cases finite : sent.timers.persist ≠ seq.FAR <;>
      simp only [rewound, moves, finite, ne_eq, bne_iff_ne, not_not] at *
    all_goals
      simp [rewound, moves, finite, refusalWake_settle, ← phase]

/-- A refusal only clears persist when the send cursor moves above SND.UNA. -/
theorem refusedRow_persist {B E : Type} {sent : conn.Conn B E}
    (bound : sent.send.next.val ≤ sent.send.max.val) :
    let row := refusedRow sent
    row.timers.persist = sent.timers.persist ∨
      (row.timers.persist = seq.FAR ∧ row.send.una.val < row.send.next.val) := by
  cases phase : sent.incarnation.congestion.recovery
  case None => exact Or.inl (by simp [refusedRow, refusalClearsPersist, phase])
  case Fast => exact Or.inl (by simp [refusedRow, refusalClearsPersist, phase])
  case Timeout =>
    by_cases clears : sent.send.next = sent.send.una ∧
      sent.send.next ≠ sent.send.max ∧ sent.timers.persist ≠ seq.FAR
    · have unequal : sent.send.next.val ≠ sent.send.max.val :=
        fun equality => clears.2.1 (UScalar.eq_of_val_eq equality)
      have progress := Nat.lt_of_le_of_ne bound unequal
      rw [clears.1] at progress
      have check : refusalClearsPersist sent = true := by
        unfold refusalClearsPersist
        rw [phase]
        exact decide_eq_true clears
      exact Or.inr ⟨by simp only [refusedRow, check, ↓reduceIte],
        by simpa only [refusedRow, phase] using progress⟩
    · exact Or.inl (by simp only [refusedRow, refusalClearsPersist, phase, clears, decide_false,
          Bool.false_eq_true, ↓reduceIte])

theorem refusedRow_persistWake {B E : Type} {sent : conn.Conn B E} {clock : U64}
    (wake : PersistWake clock sent) : PersistWake clock (refusedRow sent) := by
  cases phase : sent.incarnation.congestion.recovery
  case None => simpa [PersistWake, refusedRow, refusalClearsPersist, phase] using wake
  case Fast => simpa [PersistWake, refusedRow, refusalClearsPersist, phase] using wake
  case Timeout =>
    by_cases rewound : sent.send.next = sent.send.una
    · by_cases stays : sent.send.next = sent.send.max
      · intro _
        exact Or.inl (by simpa only [refusedRow, phase] using stays.symm.trans rewound)
      · intro armed
        by_cases finite : sent.timers.persist ≠ seq.FAR
        · have clear := And.intro rewound (And.intro stays finite)
          have check : refusalClearsPersist sent = true := by
            unfold refusalClearsPersist
            rw [phase]
            exact decide_eq_true clear
          exact (armed (by simp only [refusedRow, check, ↓reduceIte])).elim
        · have clear : ¬ (sent.send.next = sent.send.una ∧
            sent.send.next ≠ sent.send.max ∧ sent.timers.persist ≠ seq.FAR) := fun h => finite h.2.2
          exact (finite (by simpa only [refusedRow, refusalClearsPersist, phase, clear,
            decide_false, Bool.false_eq_true, ↓reduceIte] using armed)).elim
    · intro armed
      have clear : ¬ (sent.send.next = sent.send.una ∧
          sent.send.next ≠ sent.send.max ∧ sent.timers.persist ≠ seq.FAR) := fun h => rewound h.1
      have finite : sent.timers.persist ≠ seq.FAR := by
        simpa only [refusedRow, refusalClearsPersist, phase, clear, decide_false,
          Bool.false_eq_true, ↓reduceIte] using armed
      exact Or.inr ⟨(wake finite).resolve_left rewound |>.1,
        by simpa only [refusedRow, refusalClearsPersist, phase, clear, decide_false,
          Bool.false_eq_true, ↓reduceIte] using ((wake finite).resolve_left rewound).2⟩

theorem refusedRow_finite_persist {B E : Type} {sent : conn.Conn B E}
    (finite : (refusedRow sent).timers.persist ≠ seq.FAR) :
    (refusedRow sent).timers.persist = sent.timers.persist := by
  by_cases clears : refusalClearsPersist sent = true
  · exact (finite (by simp [refusedRow, clears])).elim
  · simp [refusedRow, clears]

theorem refusedRow_timersWake {B E : Type} {sent : conn.Conn B E}
    (wake : sent.timers.wake.val = min sent.timers.retransmit.val
      (min sent.timers.ack.val (min sent.timers.time_wait.val
        (min sent.timers.persist.val sent.timers.idle.val)))) :
    let t := (refusedRow sent).timers
    t.wake.val = min t.retransmit.val (min t.ack.val
      (min t.time_wait.val (min t.persist.val t.idle.val))) := by
  dsimp only [refusedRow]
  by_cases clears : refusalClearsPersist sent = true
  · simp only [clears, ↓reduceIte, refusalWake, minDeadline_val]
    change min (min (min sent.timers.retransmit.val seq.FAR.val)
      (min sent.timers.time_wait.val sent.timers.ack.val)) sent.timers.idle.val =
        min sent.timers.retransmit.val (min sent.timers.ack.val
          (min sent.timers.time_wait.val (min seq.FAR.val sent.timers.idle.val)))
    omega
  · simpa only [clears, Bool.false_eq_true, ↓reduceIte] using wake

private theorem rowBurstLt_refusedRow {B E : Type} {clk : U64} {old sent : conn.Conn B E}
    (bound : sent.send.next.val ≤ sent.send.max.val)
    (less : rowBurstLt clk old sent) :
    rowBurstLt clk old (refusedRow sent) := by
  cases phase : sent.incarnation.congestion.recovery <;>
    simp only [refusedRow, phase]
  case None => exact less
  case Fast => exact less
  case Timeout =>
    have distance : seq.LIMIT.val - min sent.incarnation.send.max.val seq.LIMIT.val ≤
        seq.LIMIT.val - min sent.incarnation.send.next.val seq.LIMIT.val :=
      Nat.sub_le_sub_left (min_le_min bound (Nat.le_refl _)) _
    have rank := Nat.mul_le_mul_right (4 * (seq.LIMIT.val + 4)) distance
    rcases less with probe | ⟨probe, timers | ⟨timers, reset | ⟨reset, sends⟩⟩⟩
    · exact Or.inl probe
    · exact Or.inr ⟨probe, Or.inl timers⟩
    · exact Or.inr ⟨probe, Or.inr ⟨timers, Or.inl reset⟩⟩
    · refine Or.inr ⟨probe, Or.inr ⟨timers, Or.inr ⟨reset, ?_⟩⟩⟩
      simp only [rowSendProgress, synUnsentBit, resendRank] at sends ⊢
      omega

theorem unsentAfterSent_persist {B E : Type} {occ : Bool} {sent : conn.Conn B E}
    (bound : sent.send.next.val ≤ sent.send.max.val) :
    let row := unsentAfterSent occ sent
    row.timers.persist = sent.timers.persist ∨
      (row.timers.persist = seq.FAR ∧ row.send.una.val < row.send.next.val) := by
  cases occ
  · exact Or.inl rfl
  · exact refusedRow_persist bound

theorem unsentAfterSent_persistWake {B E : Type} {occ : Bool} {sent : conn.Conn B E} {clock : U64}
    (wake : PersistWake clock sent) : PersistWake clock (unsentAfterSent occ sent) := by
  cases occ
  · exact wake
  · exact refusedRow_persistWake wake

theorem unsentAfterSent_finite_persist {B E : Type} {occ : Bool} {sent : conn.Conn B E}
    (finite : (unsentAfterSent occ sent).timers.persist ≠ seq.FAR) :
    (unsentAfterSent occ sent).timers.persist = sent.timers.persist := by
  cases occ
  · rfl
  · exact refusedRow_finite_persist finite

theorem unsentAfterSent_timersWake {B E : Type} {occ : Bool} {sent : conn.Conn B E}
    (wake : sent.timers.wake.val = min sent.timers.retransmit.val
      (min sent.timers.ack.val (min sent.timers.time_wait.val
        (min sent.timers.persist.val sent.timers.idle.val)))) :
    let t := (unsentAfterSent occ sent).timers
    t.wake.val = min t.retransmit.val (min t.ack.val
      (min t.time_wait.val (min t.persist.val t.idle.val))) := by
  cases occ
  · exact wake
  · exact refusedRow_timersWake wake

private theorem rowBurstLt_unsentAfterSent {B E : Type} {clk : U64} {occ : Bool}
    {old sent : conn.Conn B E}
    (bound : sent.send.next.val ≤ sent.send.max.val)
    (less : rowBurstLt clk old sent) :
    rowBurstLt clk old (unsentAfterSent occ sent) := by
  cases occ
  · exact less
  · exact rowBurstLt_refusedRow bound less

/-- The selected row's clock immediately before the sender update. -/
def rowAtClock {B E : Type} (clock : U64) (row : conn.Conn B E) : conn.Conn B E :=
  { row with now := if clock > row.now then clock else row.now }

theorem rowAtClock_result {B E : Type} (clock : U64) (row : conn.Conn B E) :
    (if clock > row.now then ok clock else ok row.now) = ok (rowAtClock clock row).now := by
  unfold rowAtClock
  split <;> rfl

theorem rowAtClock_now {B E : Type} {clock : U64} {row : conn.Conn B E}
    (bound : row.now.val ≤ clock.val) : (rowAtClock clock row).now = clock := by
  unfold rowAtClock
  dsimp only
  split
  · rfl
  · rename_i unchanged
    have upper : ¬ row.now.val < clock.val := unchanged
    exact UScalar.eq_of_val_eq (by omega)

theorem rowAtClock_same {B E : Type} {clock : U64} {row : conn.Conn B E}
    (same : row.now = clock) : rowAtClock clock row = row := by
  have bound : row.now.val ≤ clock.val := by rw [same]
  change { row with now := (rowAtClock clock row).now } = row
  rw [rowAtClock_now bound, ← same]

theorem rowAtClock_result_same {B E : Type} {clock : U64} {row : conn.Conn B E}
    (same : row.now = clock) :
    (if clock > row.now then ok clock else ok row.now) = ok row.now := by
  rw [rowAtClock_result, rowAtClock_same same]

theorem rowAtClock_mono {B E : Type} (clock : U64) (row : conn.Conn B E) :
    row.now.val ≤ (rowAtClock clock row).now.val := by
  unfold rowAtClock
  dsimp only
  split
  · rename_i advances
    exact Nat.le_of_lt (show row.now.val < clock.val from advances)
  · exact Nat.le_refl _

/-- Refusal updates the selected row through the engine loss bookkeeping
and restores the timer-resend frontier before writing the row back. -/
theorem unsent_chosen_row_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (at_ : Usize) (c : conn.Conn Bf Rn)
    (hp : s.prepared = Prepared.Row at_)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some c))
    (h : Tcp.unsent_chosen mem s now = ok s'') :
    ∃ (back : Option (conn.Conn Bf Rn) → Rw) (after : conn.Conn Bf Rn),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some c, back) ∧
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) c) s.built (effNow s now) = ok after ∧
      s''.clock = effNow s now ∧
      s''.rows = back (some (unsentAfterSent (planOccupies s.built.plan) after)) ∧
      s''.owed_len = s.owed_len ∧ s''.deferred_mask = s.deferred_mask ∧
      s''.deferred_at = s.deferred_at := by
  unfold Tcp.unsent_chosen at h
  rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
  have hp' : (stepped s now).prepared = Prepared.Row at_ := by unfold stepped; split <;> exact hp
  have hrs : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
  have hbt : (stepped s now).built = s.built := by unfold stepped; split <;> rfl
  simp only [hp', hrs] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := (ok_inj hrow0).symm
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  obtain ⟨t_out, ht_body, h⟩ := bind_ok_inv h
  rw [hbt, rowAtClock_result, bind_ok] at ht_body
  obtain ⟨c1, hc1, ht_body⟩ := bind_ok_inv ht_body
  rw [refused_after_sent_eq, bind_ok] at ht_body
  obtain rfl := ok_inj ht_body
  let restored := unsentAfterSent (planOccupies s.built.plan) c1
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  have hs''_fields : s''.clock = effNow s now ∧ s''.rows = back0 (some restored) ∧
      s''.owed_len = s.owed_len ∧ s''.deferred_mask = s.deferred_mask ∧
      s''.deferred_at = s.deferred_at := by
    have hclk_st : (stepped s now).clock = effNow s now := stepped_clock s now
    have how_st : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    have hdm_st : (stepped s now).deferred_mask = s.deferred_mask := by unfold stepped; split <;> rfl
    have hda_st : (stepped s now).deferred_at = s.deferred_at := by unfold stepped; split <;> rfl
    split at h <;> (obtain rfl := ok_inj h; exact ⟨hclk_st, rfl, how_st, hdm_st, hda_st⟩)
  exact ⟨back0, c1, hmut0, hc1, hs''_fields⟩

theorem unsent_chosen_row_burst_lt
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (at_ n : Usize) (c : conn.Conn Bf Rn)
    (hp : s.prepared = Prepared.Row at_)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some c))
    (hsent : ∀ c1, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) c) s.built (effNow s now) = ok c1 →
      rowBurstLt (effNow s now) c c1 ∧ c1.send.next.val ≤ c1.send.max.val)
    (h : Tcp.unsent_chosen mem s now = ok s'') :
    burst mem s'' < burst mem s := by
  obtain ⟨back0, c1, hmut0, hc1, hs''_fields⟩ :=
    unsent_chosen_row_spec mem hRows s s'' now at_ c hp hrow h
  let restored := unsentAfterSent (planOccupies s.built.plan) c1
  by_cases hgt : s.clock.val < Machines.callTime now
  · exact burst_lt_of_clock_gt mem (by rw [hs''_fields.1, effNow_val]; omega)
  · have heff : effNow s now = s.clock := by
      unfold effNow
      have hng : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
        have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
        rwa [TcpLayerStepClock.clockAt_val] at hv)
      simp [hng]
    have hclk_eq : s''.clock = s.clock := hs''_fields.1.trans heff
    obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ c back0 hmut0 restored
    have hrow_lt : rowBurstLt (effNow s now) c restored := by
      exact rowBurstLt_unsentAfterSent (hsent c1 hc1).2 (hsent c1 hc1).1
    rw [heff] at hrow_lt
    apply burst_lt_of_row_update mem hclk_eq
      (by unfold L5; rw [hs''_fields.2.2.2.1, hs''_fields.2.2.2.2, hclk_eq])
      (by rw [hs''_fields.2.2.1]) hcnt (by rw [hs''_fields.2.1]; exact hcnt1.trans hcnt)
      hat hrow (by rw [hs''_fields.2.1, hread1 at_]; simp)
      (fun j hj => by rw [hs''_fields.2.1, hread1 j]; simp [hj]) hrow_lt

/-- The prepared row's successful write produces the output bytes, runs
the translated sender update, and writes the returned row back. -/
theorem write_chosen_row_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8) (at_ : Usize)
    (c : conn.Conn Bf Rn)
    (prepared : s.prepared = Prepared.Row at_)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some c))
    (hwrite_ok : ∀ b out2, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.built out = ok (b, out2) → b = true)
    (h : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ (back : Option (conn.Conn Bf Rn) → Rw) (after : conn.Conn Bf Rn),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some c, back) ∧
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c s.built out = ok (true, out') ∧
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) c) s.built (effNow s now) = ok after ∧
      s'.clock = effNow s now ∧ s'.rows = back (some after) ∧
      s'.owed_len = s.owed_len ∧ s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at := by
  unfold Tcp.write_chosen at h
  rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
  have hp' : (stepped s now).prepared = Prepared.Row at_ := by unfold stepped; split <;> exact prepared
  have hrs : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
  have hbt : (stepped s now).built = s.built := by unfold stepped; split <;> rfl
  simp only [hp', hrs] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := (ok_inj hrow0).symm
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨t_out, out1⟩, hbody, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  rw [hbt] at hbody
  obtain ⟨⟨bw, out2⟩, hwr, hbody⟩ := bind_ok_inv hbody; simp only [uncurry_apply_pair] at hbody
  have hbw : bw = true := hwrite_ok bw out2 hwr
  subst hbw
  simp only [↓reduceIte] at hbody
  rw [rowAtClock_result, bind_ok] at hbody
  obtain ⟨c1, hc1, hbody⟩ := bind_ok_inv hbody
  obtain ⟨ht_eq, hout⟩ := Prod.mk.inj (ok_inj hbody)
  subst ht_eq
  subst out1
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  have result : out' = out2 ∧ s'.clock = effNow s now ∧ s'.rows = back0 (some c1) ∧
      s'.owed_len = s.owed_len ∧ s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at := by
    have hclk_st : (stepped s now).clock = effNow s now := stepped_clock s now
    have how_st : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    have hdm_st : (stepped s now).deferred_mask = s.deferred_mask := by unfold stepped; split <;> rfl
    have hda_st : (stepped s now).deferred_at = s.deferred_at := by unfold stepped; split <;> rfl
    split at h <;>
      (rcases Prod.mk.inj (ok_inj h) with ⟨hs', outputEq⟩
       subst hs'
       exact ⟨outputEq.symm, hclk_st, rfl, how_st, hdm_st, hda_st⟩)
  obtain ⟨rfl, fields⟩ := result
  exact ⟨back0, c1, hmut0, hwr, hc1, fields⟩

theorem write_chosen_row_burst_lt
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8) (at_ n : Usize) (c : conn.Conn Bf Rn)
    (hp : s.prepared = Prepared.Row at_)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some c))
    (hwrite_ok : ∀ b out2, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c s.built out = ok (b, out2) → b = true)
    (hsent : ∀ c1, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) c) s.built (effNow s now) = ok c1 →
      rowBurstLt (effNow s now) c c1)
    (h : Tcp.write_chosen mem s now out = ok (s'', out')) :
    burst mem s'' < burst mem s := by
  obtain ⟨back0, c1, hmut0, _, hc1, hs''_fields⟩ :=
    write_chosen_row_spec mem hRows s s'' now out out' at_ c hp hrow hwrite_ok h
  by_cases hgt : s.clock.val < Machines.callTime now
  · exact burst_lt_of_clock_gt mem (by rw [hs''_fields.1, effNow_val]; omega)
  · have heff : effNow s now = s.clock := by
      unfold effNow
      have hng : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
        have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
        rwa [TcpLayerStepClock.clockAt_val] at hv)
      simp [hng]
    have hclk_eq : s''.clock = s.clock := hs''_fields.1.trans heff
    obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ c back0 hmut0 c1
    have hrow_lt := hsent c1 hc1
    rw [heff] at hrow_lt
    apply burst_lt_of_row_update mem hclk_eq
      (by unfold L5; rw [hs''_fields.2.2.2.1, hs''_fields.2.2.2.2, hclk_eq])
      (by rw [hs''_fields.2.2.1]) hcnt (by rw [hs''_fields.2.1]; exact hcnt1.trans hcnt)
      hat hrow (by rw [hs''_fields.2.1, hread1 at_]; simp)
      (fun j hj => by rw [hs''_fields.2.1, hread1 j]; simp [hj]) hrow_lt

#print axioms clear_deferred_burst_lt
#print axioms take_owed_burst_lt
#print axioms offer_reset_burst_le
#print axioms write_chosen_reset_burst_lt
#print axioms unsent_chosen_reset_burst_lt
#print axioms unsent_chosen_row_spec
#print axioms unsent_chosen_row_burst_lt
#print axioms write_chosen_row_spec
#print axioms write_chosen_row_burst_lt

end BurstDef

end TcpLayerTopTimersBurst

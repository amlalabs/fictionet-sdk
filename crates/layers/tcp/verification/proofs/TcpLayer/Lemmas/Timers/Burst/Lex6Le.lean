import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.ProbeWork
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.WriteChosen

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurst

/-! # Phase 4: `burst` metric and Clauses 5–6 foundations

Defines the 6-level lexicographic `burst : Tcp M Bf Rn Rw Ow → Nat` metric via
parametric `lex6` (completely symbolic bases so kernel checks run in milliseconds):
1. `L6`: `seq.FAR.val - s.clock.val` (strictly drops whenever `s.clock` advances)
2. `L5`: `if s.deferred_mask ≠ 0 ∧ s.deferred_at < s.clock then 1 else 0`
3. `L4`: `sumRows probeAnsBit` (strictly drops if ZWP clears `probe_answered`)
4. `L3`: `sumRows (tickingCount s.clock)` (strictly drops whenever `tick` fires
   any of `time_wait`, `idle`, `retransmit`, `ack` at `s.clock`, or a probe comes due)
5. `L2`: `s.owed_len + sumRows resetBit` (strictly drops on every `Prepared.Reset`
   via `take_owed`, and never increases on `offer_reset`)
6. `L1`: `sumRows rowSendProgress` (`synUnsentBit`, `LIMIT - send.next`,
   `resendRank`, `probe_owed`, `keep_alive_owed`, `ack_owed`)
-/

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

section RowSums

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## Finite sums over row tables (`sumRows`) -/

theorem usize_le_max (u : Usize) : u.val ≤ Usize.max := by
  scalar_tac

/-- Row count of table `t`, or `0` if reading fails. -/
noncomputable def rowsCount (t : Rw) : Nat := by
  classical
  exact if h : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n then
    (Classical.choose h).val
  else 0

theorem rowsCount_le_max (t : Rw) : rowsCount mem t ≤ Usize.max := by
  unfold rowsCount
  split
  · exact usize_le_max _
  · exact Nat.zero_le _

theorem rowsCount_of_eq (t : Rw) (n : Usize)
    (h : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n) :
    rowsCount mem t = n.val := by
  unfold rowsCount
  have hex : ∃ m, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok m := ⟨n, h⟩
  simp only [hex, ↓reduceDIte]
  have hm := Classical.choose_spec hex
  exact congrArg UScalar.val (ok_inj (hm.symm.trans h))

/-- Value of `f` on row `k` of table `t` (or `0` if empty/out of bounds). -/
noncomputable def rowVal (t : Rw) (f : conn.Conn Bf Rn → Nat) (k : Nat) : Nat := by
  classical
  exact if h : ∃ (u : Usize) (r : conn.Conn Bf Rn), u.val = k ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t u = ok (some r) then
    f (Classical.choose (Classical.choose_spec h))
  else 0

theorem rowVal_le (t : Rw) (f : conn.Conn Bf Rn → Nat) (B : Nat) (k : Nat)
    (hf : ∀ r, f r ≤ B) : rowVal mem t f k ≤ B := by
  unfold rowVal
  split
  · exact hf _
  · exact Nat.zero_le _

theorem rowVal_of_eq (t : Rw) (f : conn.Conn Bf Rn → Nat) (u : Usize) (r : conn.Conn Bf Rn)
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t u = ok (some r)) :
    rowVal mem t f u.val = f r := by
  unfold rowVal
  have hex : ∃ (u' : Usize) (r' : conn.Conn Bf Rn), u'.val = u.val ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t u' = ok (some r') := ⟨u, r, rfl, hr⟩
  simp only [hex, ↓reduceDIte]
  have hsp := Classical.choose_spec (Classical.choose_spec hex)
  have hu : Classical.choose hex = u := UScalar.eq_of_val_eq hsp.1
  have hr'' : ok (some (Classical.choose (Classical.choose_spec hex))) = ok (some r) :=
    hsp.2.symm.trans ((congrArg (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t) hu).trans hr)
  exact congrArg f (Option.some.inj (ok_inj hr''))

theorem rowVal_congr_at (t1 t2 : Rw) (f : conn.Conn Bf Rn → Nat) (k : Nat)
    (hrow : ∀ u : Usize, u.val = k →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 u =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 u) :
    rowVal mem t1 f k = rowVal mem t2 f k := by
  by_cases h1 : ∃ (u : Usize) (r : conn.Conn Bf Rn), u.val = k ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 u = ok (some r)
  · obtain ⟨u, r, hu, hr1⟩ := h1
    have hr2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 u = ok (some r) := by
      rw [← hrow u hu]; exact hr1
    rw [← hu, rowVal_of_eq mem t1 f u r hr1, rowVal_of_eq mem t2 f u r hr2]
  · have h2 : ¬ ∃ (u : Usize) (r : conn.Conn Bf Rn), u.val = k ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 u = ok (some r) := by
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

theorem list_range_sum_congr (n : Nat) (g1 g2 : Nat → Nat)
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

theorem sumRows_update (t1 t2 : Rw) (f : conn.Conn Bf Rn → Nat)
    (n at_ : Usize) (r1 r2 : conn.Conn Bf Rn)
    (hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t1 = ok n)
    (hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t2 = ok n)
    (hlt : at_.val < n.val)
    (hr1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 at_ = ok (some r1))
    (hr2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 at_ = ok (some r2))
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j) :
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

/-- What a live row counts for beside its timers: one, and in SYN-RECEIVED
what the resend of its SYN,ACK can still do. The retransmission timeout
(`retransmit`, 1 when reached) sends SND.NXT back to SND.UNA; from there the
SYN,ACK sent again, or put off by the layer below, can make the user timeout
due (`TcpEffect.resendLeft`), which counts `resend`. -/
def liveCount {Bf Rn : Type} (retransmit resend : Nat) (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.state with
  | .Closed => 0
  | .SynReceived => 1 + retransmit +
      if row.incarnation.send.una.val < row.incarnation.send.next.val then 0 else resend
  | .Listen | .SynSent | .Established | .FinWait1 | .FinWait2 | .CloseWait | .Closing | .LastAck | .TimeWait => 1

section LiveCount

variable {Bf Rn : Type} {row row' : conn.Conn Bf Rn}

theorem liveCount_closed (r b : Nat) (closed : row.incarnation.state = .Closed) : liveCount r b row = 0 := by
  unfold liveCount; rw [closed]

theorem liveCount_syn (r b : Nat) (syn : row.incarnation.state = .SynReceived) :
    liveCount r b row = 1 + r +
      if row.incarnation.send.una.val < row.incarnation.send.next.val then 0 else b := by
  unfold liveCount; rw [syn]

theorem liveCount_else (r b : Nat) (closed : row.incarnation.state ≠ .Closed)
    (syn : row.incarnation.state ≠ .SynReceived) : liveCount r b row = 1 := by
  unfold liveCount
  cases st : row.incarnation.state <;> first | rfl | exact absurd st closed | exact absurd st syn

theorem liveCount_pos (r b : Nat) (closed : row.incarnation.state ≠ .Closed) : 1 ≤ liveCount r b row := by
  by_cases syn : row.incarnation.state = .SynReceived
  · rw [liveCount_syn r b syn]; omega
  · rw [liveCount_else r b closed syn]

theorem liveCount_le (r b : Nat) (row : conn.Conn Bf Rn) : liveCount r b row ≤ 1 + r + b := by
  by_cases closed : row.incarnation.state = .Closed
  · rw [liveCount_closed r b closed]; exact Nat.zero_le _
  by_cases syn : row.incarnation.state = .SynReceived
  · rw [liveCount_syn r b syn]; split <;> omega
  · rw [liveCount_else r b closed syn]; omega

/-- The count reads the state and whether anything was sent after SND.UNA. -/
theorem liveCount_congr (r b : Nat) (state : row'.incarnation.state = row.incarnation.state)
    (una : row'.incarnation.send.una = row.incarnation.send.una)
    (next : row'.incarnation.send.next = row.incarnation.send.next) :
    liveCount r b row' = liveCount r b row := by
  unfold liveCount; rw [state, una, next]

theorem liveCount_mono {r r' b b' : Nat} (state : row'.incarnation.state = row.incarnation.state)
    (sent : row.incarnation.send.una.val < row.incarnation.send.next.val →
      row'.incarnation.send.una.val < row'.incarnation.send.next.val)
    (retransmit : r' ≤ r) (resend : b' ≤ b) : liveCount r' b' row' ≤ liveCount r b row := by
  by_cases closed : row.incarnation.state = .Closed
  · rw [liveCount_closed r' b' (state.trans closed)]; exact Nat.zero_le _
  by_cases syn : row.incarnation.state = .SynReceived
  · rw [liveCount_syn r b syn, liveCount_syn r' b' (state.trans syn)]
    split_ifs <;> omega
  · rw [liveCount_else r b closed syn, liveCount_else r' b' (state ▸ closed) (state ▸ syn)]

/-- With the resend counted only while the idle timer is not reached, the idle
timer and the count together do not rise when neither does what they read. -/
theorem liveCount_idle_mono {r r' i i' : Nat} (state : row'.incarnation.state = row.incarnation.state)
    (sent : row.incarnation.send.una.val < row.incarnation.send.next.val →
      row'.incarnation.send.una.val < row'.incarnation.send.next.val)
    (retransmit : r' ≤ r) (idle : i' ≤ i) :
    i' + liveCount r' (1 - i') row' ≤ i + liveCount r (1 - i) row := by
  by_cases closed : row.incarnation.state = .Closed
  · rw [liveCount_closed _ _ (state.trans closed), liveCount_closed _ _ closed]; exact idle
  by_cases syn : row.incarnation.state = .SynReceived
  · rw [liveCount_syn _ _ syn, liveCount_syn _ _ (state.trans syn)]
    split_ifs <;> omega
  · rw [liveCount_else _ _ closed syn, liveCount_else _ _ (state ▸ closed) (state ▸ syn)]
    omega

/-- The retransmission timeout lowers the timers and the count by one at
least, SND.NXT sent back or not. -/
theorem liveCount_timeout {i i' : Nat} (state : row'.incarnation.state = row.incarnation.state)
    (idle : i' ≤ i) (one : i ≤ 1) :
    i' + liveCount 0 (1 - i') row' + 1 ≤ i + 1 + liveCount 1 (1 - i) row := by
  by_cases closed : row.incarnation.state = .Closed
  · rw [liveCount_closed _ _ (state.trans closed), liveCount_closed _ _ closed]; omega
  by_cases syn : row.incarnation.state = .SynReceived
  · rw [liveCount_syn _ _ syn, liveCount_syn _ _ (state.trans syn)]
    split_ifs <;> omega
  · rw [liveCount_else _ _ closed syn, liveCount_else _ _ (state ▸ closed) (state ▸ syn)]
    omega

/-- A half-open row not marked deferred whose SYN,ACK goes again after its
retransmission timeout sent SND.NXT back. -/
def ResentHalfOpen (row row' : conn.Conn Bf Rn) : Prop :=
  row.incarnation.state = .SynReceived ∧ (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
    row.incarnation.send.next.val ≤ row.incarnation.send.una.val ∧
    row'.incarnation.send.una.val < row'.incarnation.send.next.val

/-- A segment sent raises the idle timer and the count together by at most
`k`, when it brings the idle timer forward by at most that, or when it is the
resend the count holds a place for (`ResentHalfOpen`). -/
theorem liveCount_sent {r r' i i' b b' k : Nat}
    (state : row'.incarnation.state = row.incarnation.state ∨
      (row.incarnation.state = .SynReceived ∧ row'.incarnation.state = .FinWait1) ∨
      (row.incarnation.state = .Established ∧ row'.incarnation.state = .FinWait1) ∨
      (row.incarnation.state = .CloseWait ∧ row'.incarnation.state = .LastAck))
    (sent : row.incarnation.send.una.val < row.incarnation.send.next.val →
      row'.incarnation.send.una.val < row'.incarnation.send.next.val)
    (retransmit : r' ≤ r) (idle : i' ≤ i + k ∧ i' + b' ≤ i + b + k ∨ ResentHalfOpen row row')
    (one : i' ≤ i + b) : i' + liveCount r' b' row' ≤ i + liveCount r b row + k := by
  by_cases syn : row.incarnation.state = .SynReceived
  · rw [liveCount_syn r b syn]
    rcases state with same | ⟨_, fin⟩ | ⟨other, _⟩ | ⟨other, _⟩
    · rw [liveCount_syn r' b' (same.trans syn)]
      rcases idle with ⟨timer, both⟩ | ⟨_, _, back, again⟩
      · split_ifs <;> omega
      · rw [ite_eq_left again, ite_eq_right (Nat.not_lt.mpr back)]; omega
    · rw [liveCount_else r' b' (by rw [fin]; exact conn.State.noConfusion)
        (by rw [fin]; exact conn.State.noConfusion)]
      rcases idle with ⟨timer, _⟩ | ⟨_, _, back, _⟩
      · split_ifs <;> omega
      · rw [ite_eq_right (Nat.not_lt.mpr back)]; omega
    · cases other.symm.trans syn
    · cases other.symm.trans syn
  · obtain ⟨timer, _⟩ := idle.resolve_right fun h => syn h.1
    by_cases closed : row.incarnation.state = .Closed
    · have same : row'.incarnation.state = .Closed := by
        rcases state with same | ⟨other, _⟩ | ⟨other, _⟩ | ⟨other, _⟩
        · exact same.trans closed
        all_goals cases other.symm.trans closed
      rw [liveCount_closed _ _ same, liveCount_closed _ _ closed]; omega
    · rw [liveCount_else _ _ closed syn, liveCount_else r' b' ?_ ?_]
      · omega
      all_goals
        rcases state with same | ⟨_, fin⟩ | ⟨_, fin⟩ | ⟨_, fin⟩
        · rw [same]; assumption
        all_goals rw [fin]; exact conn.State.noConfusion

end LiveCount

/-- What a tick at `clk` can still do to a row: its timers reached, the probes
still to come (`probeWork`), and what it counts for beside them (`liveCount`). A row marked deferred is ticked only
at its user timeout (`TcpEffect.TickRuns`), which closes it (`tick_timed_out`): it counts once, with its idle timer
reached. A probe that is due goes from a marked row too, so its work counts. -/
noncomputable def tickingCount {Bf Rn : Type} (clk : U64) (row : conn.Conn Bf Rn) : Nat :=
  if (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 then
    timerReached row.incarnation.timers.idle clk + probeWork clk row
  else
    timerReached row.incarnation.timers.time_wait clk +
    (match row.incarnation.state with
      | conn.State.TimeWait =>
        if row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = true ∧ clk = seq.FAR then 1 else 0
      | _ => 0) +
    timerReached row.incarnation.timers.idle clk +
    timerReached row.incarnation.timers.retransmit clk +
    timerReached row.incarnation.timers.ack clk +
    probeWork clk row +
    liveCount (timerReached row.incarnation.timers.retransmit clk) 1 row

/-- Two rows not marked, of one state and one TIME-WAIT timer, count that
timer the same. -/
theorem tickingCount_parts {Bf Rn : Type} (clk : U64) {row row' : conn.Conn Bf Rn}
    (clear : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (clear' : (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (state : row'.incarnation.state = row.incarnation.state)
    (far : row'.incarnation.tw_at_far = row.incarnation.tw_at_far)
    (time_wait : row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait) :
    ∃ rest,
      tickingCount clk row = rest + timerReached row.incarnation.timers.idle clk +
        timerReached row.incarnation.timers.retransmit clk + timerReached row.incarnation.timers.ack clk +
        probeWork clk row +
        liveCount (timerReached row.incarnation.timers.retransmit clk) 1 row ∧
      tickingCount clk row' = rest + timerReached row'.incarnation.timers.idle clk +
        timerReached row'.incarnation.timers.retransmit clk + timerReached row'.incarnation.timers.ack clk +
        probeWork clk row' +
        liveCount (timerReached row'.incarnation.timers.retransmit clk) 1 row' := by
  unfold tickingCount
  rw [ite_eq_right (not_not_intro clear), ite_eq_right (not_not_intro clear'), state, far, time_wait]
  exact ⟨_, rfl, rfl⟩

/-- The count reads the mark, the state, four timers, the probe work and whether
anything was sent after SND.UNA. -/
theorem tickingCount_congr {Bf Rn : Type} (clk : U64) {row row' : conn.Conn Bf Rn}
    (mask : row'.incarnation.cold_mask = row.incarnation.cold_mask)
    (state : row'.incarnation.state = row.incarnation.state)
    (far : row'.incarnation.tw_at_far = row.incarnation.tw_at_far)
    (time_wait : row'.incarnation.timers.time_wait = row.incarnation.timers.time_wait)
    (idle : row'.incarnation.timers.idle = row.incarnation.timers.idle)
    (retransmit : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit)
    (ack : row'.incarnation.timers.ack = row.incarnation.timers.ack)
    (probes : probeWork clk row' = probeWork clk row)
    (una : row'.incarnation.send.una = row.incarnation.send.una)
    (next : row'.incarnation.send.next = row.incarnation.send.next) :
    tickingCount clk row' = tickingCount clk row := by
  unfold tickingCount
  rw [mask, state, far, time_wait, idle, retransmit, ack, probes, liveCount_congr _ _ state una next]

theorem tickingCount_le {Bf Rn : Type} (clk : U64) (row : conn.Conn Bf Rn) :
    tickingCount clk row ≤ 9 := by
  unfold tickingCount
  split
  · have := timerReached_le row.incarnation.timers.idle clk
    have := probeWork_le_two clk row
    omega
  · have h1 := timerReached_le row.incarnation.timers.time_wait clk
    have h2 := timerReached_le row.incarnation.timers.idle clk
    have h3 := timerReached_le row.incarnation.timers.retransmit clk
    have h4 := timerReached_le row.incarnation.timers.ack clk
    have h5 := probeWork_le_two clk row
    by_cases tw : row.incarnation.state = .TimeWait
    · have live := liveCount_else (row := row) (timerReached row.incarnation.timers.retransmit clk) 1
        (by rw [tw]; exact conn.State.noConfusion) (by rw [tw]; exact conn.State.noConfusion)
      rw [live, tw]
      simp only []
      split_ifs <;> omega
    · have live := liveCount_le (timerReached row.incarnation.timers.retransmit clk) 1 row
      have far : (match row.incarnation.state with
          | conn.State.TimeWait =>
            if row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = true ∧ clk = seq.FAR
            then 1 else 0
          | _ => 0) = 0 := by
        cases st : row.incarnation.state <;> first | rfl | exact absurd st tw
      omega

/-- Two rows that agree on every field `tickingCount` reads but SND.NXT and those of the probe work: `a` ticks no
more than `b` when it has no more probe work, and something sent after SND.UNA if `b` has. -/
theorem tickingCount_le_of_probes {Bf Rn : Type} (clk : U64) (a b : conn.Conn Bf Rn)
    (cold : a.incarnation.cold_mask = b.incarnation.cold_mask)
    (state : a.incarnation.state = b.incarnation.state)
    (sent : b.incarnation.send.una.val < b.incarnation.send.next.val →
      a.incarnation.send.una.val < a.incarnation.send.next.val)
    (twFar : a.incarnation.tw_at_far = b.incarnation.tw_at_far)
    (tw : a.incarnation.timers.time_wait = b.incarnation.timers.time_wait)
    (idle : a.incarnation.timers.idle = b.incarnation.timers.idle)
    (rxt : a.incarnation.timers.retransmit = b.incarnation.timers.retransmit)
    (ack : a.incarnation.timers.ack = b.incarnation.timers.ack)
    (probes : probeWork clk a ≤ probeWork clk b) : tickingCount clk a ≤ tickingCount clk b := by
  have live := liveCount_mono (r := timerReached b.incarnation.timers.retransmit clk) (b := 1) state sent
    le_rfl le_rfl
  unfold tickingCount
  rw [cold, state, twFar, tw, idle, rxt, ack]
  split
  · omega
  · omega

def B_ROW : Nat := 2 * ((seq.LIMIT.val + 1) * (8 * (seq.LIMIT.val + 4)))

theorem B_ROW_pos : 0 < B_ROW := by
  unfold B_ROW
  exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) (Nat.succ_pos _)))

/-- The retry budget counts each active row's outbound MSS. -/
def rowMssBudget {B E : Type} (row : conn.Conn B E) : Nat :=
  match row.incarnation.state with
  | .Closed | .Listen => 0
  | _ => row.incarnation.agreed.send_mss.val

theorem rowMssBudget_le {B E : Type} (row : conn.Conn B E) :
    rowMssBudget row ≤ 2 * U64.max := by
  have live : row.incarnation.agreed.send_mss.val ≤ U64.max := by scalar_tac
  cases state : row.incarnation.state <;> simp only [rowMssBudget, state] <;> omega

theorem rowMssBudget_eq {B E : Type} {before after : conn.Conn B E}
    (state : after.incarnation.state = before.incarnation.state)
    (mss : after.incarnation.agreed.send_mss = before.incarnation.agreed.send_mss) :
    rowMssBudget after = rowMssBudget before := by
  unfold rowMssBudget
  rw [state, mss]

theorem rowMssBudget_live_lt {B E : Type} {before after : conn.Conn B E}
    (tuple : HasFourTuple before.incarnation.state)
    (state : after.incarnation.state = before.incarnation.state)
    (mss : after.incarnation.agreed.send_mss.val < before.incarnation.agreed.send_mss.val) :
    rowMssBudget after < rowMssBudget before := by
  unfold rowMssBudget
  rw [state]
  cases live : before.incarnation.state <;>
    first | exact mss | simp [HasFourTuple, live] at tuple

section BurstDef

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## Host-level `burst` definition and tier bounds -/

def B1 : Nat := (Usize.max + 1) * B_ROW
def B2 : Nat := 2 * (Usize.max + 1)
def B3 : Nat := 9 * (Usize.max + 1) + 1
def B4 : Nat := 3 * (Usize.max + 1)
def B5 : Nat := 2

noncomputable def L3 (s : Tcp M Bf Rn Rw Ow) : Nat := sumRows mem s.rows (tickingCount s.clock)
noncomputable def L4 (s : Tcp M Bf Rn Rw Ow) : Nat := sumRows mem s.rows probeAnsBit
def L5 (s : Tcp M Bf Rn Rw Ow) : Nat :=
  if s.deferred_mask ≠ 0#u8 ∧ s.deferred_at.val < s.clock.val then 1 else 0
def L6 (s : Tcp M Bf Rn Rw Ow) : Nat := seq.FAR.val - s.clock.val

def B_MSS : Nat := Usize.max * (2 * U64.max) + 1

noncomputable def mssBudget (s : Tcp M Bf Rn Rw Ow) : Nat :=
  sumRows mem s.rows rowMssBudget

theorem mssBudget_lt (s : Tcp M Bf Rn Rw Ow) : mssBudget mem s < B_MSS :=
  Nat.lt_succ_of_le (sumRows_le_mul mem s.rows rowMssBudget _ rowMssBudget_le)

theorem mssBudget_update {s s' : Tcp M Bf Rn Rw Ow} {n i : Usize}
    {before after : conn.Conn Bf Rn}
    (oldCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (newCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n)
    (bound : i.val < n.val)
    (oldRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some before))
    (newRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i = ok (some after))
    (other : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) :
    mssBudget mem s' + rowMssBudget before = mssBudget mem s + rowMssBudget after :=
  sumRows_update mem s.rows s'.rows rowMssBudget n i before after
    oldCount newCount bound oldRead newRead other

theorem L3_lt (s : Tcp M Bf Rn Rw Ow) : L3 mem s < B3 := by
  unfold L3 B3
  have h := sumRows_le_mul mem s.rows (tickingCount s.clock) 9 (tickingCount_le s.clock)
  omega

theorem L4_lt (s : Tcp M Bf Rn Rw Ow) : L4 mem s < B4 := by
  unfold L4 B4
  have h := sumRows_le_mul mem s.rows probeAnsBit 3 probeAnsBit_le
  omega

theorem L5_lt (s : Tcp M Bf Rn Rw Ow) : L5 s < B5 := by
  unfold L5 B5; split <;> decide

theorem owe_with_burst_fields
    (s s1 : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (rep : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (h : Tcp.owe_with_ts mem s ends rep tos hop ts_p ts_v ts_e = ok s1) :
    s1.rows = s.rows ∧ s1.clock = s.clock ∧
    s1.deferred_mask = s.deferred_mask ∧ s1.deferred_at = s.deferred_at ∧
    s1.owed_len.val ≤ s.owed_len.val + 1 := by
  rcases (TcpEffect.owe_with_ts_effect mem s ends rep tos hop ts_p ts_v ts_e s1).mp h with
    _ | _ | ⟨_, q⟩ | ⟨_, q⟩
  · exact ⟨rfl, rfl, rfl, rfl, Nat.le_succ _⟩
  · exact ⟨rfl, rfl, rfl, rfl, Nat.le_succ _⟩
  all_goals
    cases q with
    | full => exact ⟨rfl, rfl, rfl, rfl, Nat.le_succ _⟩
    | queued _ _ _ _ _ grow => exact ⟨rfl, rfl, rfl, rfl, le_of_eq (add_ok _ 1#usize _ grow)⟩

/-- The wake time a refusal leaves: `settle` with the persist timer cleared. -/
def refusalWake (t : conn.Timers) : U64 := TcpEffect.wakeOf { t with persist := seq.FAR }

theorem refusalWake_settle (t : conn.Timers) :
    conn.Timers.settle { t with persist := seq.FAR } =
      ok { t with persist := seq.FAR, wake := refusalWake t } := by
  rw [TcpEffect.settle_eq]
  rfl

/-- Whether a planned segment occupies sequence space: text, a SYN or a FIN. -/
def planOccupies (p : output.Plan) : Bool :=
  p.text > 0#u64 || (p.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8

/-- The recovery phase a refusal acts on: the row's own when the refused segment
occupied sequence space, none when it was an acknowledgment alone. -/
def refusalPhase {B E : Type} (occ : Bool) (sent : conn.Conn B E) : congestion.Recovery :=
  if occ then sent.incarnation.congestion.recovery else .None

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

/-- The prepared row's successful write produces the output bytes, runs
the translated sender update, and writes the returned row back. -/
theorem write_chosen_row_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8) (at_ : Usize)
    (c : conn.Conn Bf Rn)
    (prepared : s.prepared = Prepared.Row at_)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
    (hwrite_ok : ∀ b out2, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c s.built out = ok (b, out2) → b = true)
    (h : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ (back : Option (conn.Conn Bf Rn) → Rw) (after : conn.Conn Bf Rn),
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some c, back) ∧
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c s.built out = ok (true, out') ∧
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) c) s.built (effNow s now) = ok after ∧
      s'.clock = effNow s now ∧ s'.rows = back (some after) ∧
      s'.owed_len = s.owed_len ∧ s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at := by
  simp only [TcpEffect.Tcp.write_chosen_eq] at h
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

#print axioms write_chosen_row_spec
end BurstDef
end TcpLayerTopTimersBurst

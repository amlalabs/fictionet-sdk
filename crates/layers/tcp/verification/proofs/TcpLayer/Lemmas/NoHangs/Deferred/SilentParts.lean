import TcpLayer.Lemmas.NoHangs.Deferred.MarkedProbes
import TcpLayer.Lemmas.NoHangs.Prepare.Weight
import TcpLayer.Lemmas.NoHangs.Deferred.PlanRowColdOwes
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Conn.Constants

/-! # The parts of `nhSilent` a deferral moves

* `sumRows_le_of_le`: a row sum is monotone in what it sums.
* `rowSilent_marked_le`: reading a row's deferral mark as holding does not
  raise what it can still do silently.
* `rowSilent_deferRow_lt`: a row the deferral marks (`deferRow` of the row
  `arm_deferred_first` left) can do one silent move less than before, when
  it owed or was not marked: its deferral bit falls, and the mark leaves
  its idle timer alone and drops its due timeout.
* The mask bits the deferral sets. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst
open TcpLayerTopTimersChosen (deferRow)
open TcpLayerStepClock (effNow effNow_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type}

private theorem range_sum_le_of_le (n : Nat) (g1 g2 : Nat → Nat) (h : ∀ k, k < n → g1 k ≤ g2 k) :
    ((List.range n).map g1).sum ≤ ((List.range n).map g2).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (Nat.lt_succ_self n)
    omega

/-- A row sum is monotone in what it sums. -/
theorem sumRows_le_of_le (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw)
    (f g : conn.Conn Bf Rn → Nat) (h : ∀ r, f r ≤ g r) : sumRows mem t f ≤ sumRows mem t g := by
  unfold sumRows
  apply range_sum_le_of_le
  intro k _
  unfold rowVal
  split
  · exact h _
  · exact le_refl _

theorem flightPart_marked_le {B E : Type} (e : Nat) (row : conn.Conn B E) :
    flightPart e true row ≤ flightPart e false row := by
  unfold flightPart
  split <;> (try simp only [↓reduceIte, Bool.false_eq_true]) <;> omega

/-- Reading a row's mark as holding does not raise what it can still do silently. -/
theorem rowSilent_marked_le {B E : Type} (e : Nat) (b : Bool) (row : conn.Conn B E) :
    rowSilent e true row ≤ rowSilent e b row := by
  cases b
  · unfold rowSilent
    have hc0 : coldAt false row = false := by simp [coldAt]
    rw [hc0]
    cases hc : coldAt true row
    · exact le_refl _
    · have h1 := flightPart_marked_le e row
      have h2 : (if row.owes = true ∨ true = false then 1 else 0) ≤
          (if row.owes = true ∨ false = false then 1 else 0) := by
        by_cases ho : row.owes = true <;> simp [ho]
      have h3 := tickingAt_marked_le e false row
      omega
  · exact le_refl _

/-- The deferral bit `deferred_chosen` ORs into a row's mask is set. -/
theorem cold_bit_or (m : U8) : ((m ||| conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  have hdef : conn.COLD_DEFERRED.val = 4 := conn.COLD_DEFERRED_val
  rw [UScalar.val_or, hdef]
  intro h0
  have hb : ((m.val ||| 4) &&& 4).testBit 2 = (0 : Nat).testBit 2 := congrArg (·.testBit 2) h0
  rw [Nat.testBit_and, Nat.testBit_or, show (4 : Nat).testBit 2 = true from rfl,
    Bool.or_true, Bool.true_and] at hb
  cases hb

/-- The marked row: one silent move less than the row it marks, when that
row owed or was not marked (`deferRow_idle`: what the mark does to its idle timer). -/
theorem rowSilent_deferRow_lt {B E : Type} {now : U64} (e : Nat) (c armed : conn.Conn B E)
    (armFields : ArmedOf now c armed)
    (idle : (c.incarnation.state = .SynReceived ∧ coldBit c = 0 ∧
        c.incarnation.send.next.val ≤ c.incarnation.send.una.val) ∨
      c.incarnation.timers.idle.val ≤ (deferRow armed).incarnation.timers.idle.val ∨
      e < (deferRow armed).incarnation.timers.idle.val)
    (owing : c.owes = true ∨ coldBit c = 0) :
    rowSilent e true (deferRow armed) < rowSilent e true c := by
  have hsame : probeAnsBit (deferRow armed) = probeAnsBit c ∧
      resetBit (deferRow armed) = resetBit c ∧
      flightPart e true (deferRow armed) ≤ flightPart e true c ∧
      (deferRow armed).owes = false ∧
      (deferRow armed).incarnation.cold_mask = c.incarnation.cold_mask ||| conn.COLD_DEFERRED := by
    have ask := deferRow_ask_le (e := e) armFields
    rcases Or.imp_left Eq.symm armFields with rfl | ⟨_, _, rfl⟩ <;>
    · refine ⟨rfl, rfl, ?_, rfl, rfl⟩
      rw [flightPart_eq, flightPart_eq]
      change (if sends c then _ else 0) ≤ _
      split
      · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ask) _) _) _
      · exact le_rfl
  obtain ⟨hp, hr, hf, howes, hmask⟩ := hsame
  have hcold : coldAt true (deferRow armed) = true := by
    simp only [coldAt, Bool.true_and, decide_eq_true_eq]
    rw [hmask]
    exact cold_bit_or _
  have hmarked : rowSilent e true (deferRow armed) =
      8 * reachedAt (deferRow armed).incarnation.timers.idle e + 8 * probeAnsBit c + 4 * resetBit c +
        flightPart e true (deferRow armed) := by
    unfold rowSilent
    rw [hcold, howes, hp, hr]
    simp [tickingAt]
  rw [hmarked]
  unfold rowSilent
  have h1 : 1 ≤ (if c.owes = true ∨ coldAt true c = false then 1 else 0) := by
    rcases owing with ho | hz
    · simp [ho]
    · have : coldAt true c = false := by
        simp only [coldAt, Bool.true_and, decide_eq_false_iff_not, not_not]
        exact hz
      simp [this]
  have h2 : flightPart e true c ≤ flightPart e (coldAt true c) c := by
    cases coldAt true c
    · exact flightPart_marked_le e c
    · exact le_refl _
  have h3 : 8 * reachedAt (deferRow armed).incarnation.timers.idle e ≤ 8 * tickingAt e (coldAt true c) c := by
    apply Nat.mul_le_mul_left
    rcases idle with ⟨syn, clear, _⟩ | later | future
    · have open_ : coldAt true c = false := by
        simp only [coldAt, Bool.true_and, decide_eq_false_iff_not, not_not]
        exact clear
      have h4 := reachedAt_le (deferRow armed).incarnation.timers.idle e
      rw [open_]
      have live := liveCount_pos (reachedAt c.incarnation.timers.retransmit e)
        (1 - reachedAt c.incarnation.timers.idle e) (row := c) (by rw [syn]; exact conn.State.noConfusion)
      unfold tickingAt
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · refine le_trans ?_ (tickingAt_marked_le e (coldAt true c) c)
      unfold tickingAt reachedAt
      simp only [↓reduceIte]
      split_ifs <;> omega
    · have hzero : reachedAt (deferRow armed).incarnation.timers.idle e = 0 := by
        unfold reachedAt
        split <;> omega
      rw [hzero]
      exact Nat.zero_le _
  omega

/-! ## `nhSilent` falls -/

/-- `nhSilent` falls when the queue's part does not rise and the rows' part falls. -/
theorem nhSilent_lt_of_rows (mem : memory.Memory M Bf Rn Rw Ow) (now : U64)
    {t t₁ : Tcp M Bf Rn Rw Ow} (replies : replyPart (effAt now t) t ≤ replyPart (effAt now t₁) t₁)
    (rows : sumRows mem t.rows (rowSilent (effAt now t) (marksAt (effAt now t) t)) <
      sumRows mem t₁.rows (rowSilent (effAt now t₁) (marksAt (effAt now t₁) t₁))) :
    nhSilent mem now t < nhSilent mem now t₁ := Nat.add_lt_add_of_le_of_lt replies rows

/-- `nhSilent` falls when the queue's part falls and the rows' part does not rise. -/
theorem nhSilent_lt_of_replies (mem : memory.Memory M Bf Rn Rw Ow) (now : U64)
    {t t₁ : Tcp M Bf Rn Rw Ow} (replies : replyPart (effAt now t) t < replyPart (effAt now t₁) t₁)
    (rows : sumRows mem t.rows (rowSilent (effAt now t) (marksAt (effAt now t) t)) ≤
      sumRows mem t₁.rows (rowSilent (effAt now t₁) (marksAt (effAt now t₁) t₁))) :
    nhSilent mem now t < nhSilent mem now t₁ := Nat.add_lt_add_of_lt_of_le replies rows

end TcpLayerNoHangs

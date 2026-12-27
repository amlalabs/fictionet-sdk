import FictionetLayerTcp
import Library
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Conn.EndLimitedCredit
import TcpLayer.Effect.Arrive.AllowLimitedTransmit

/-! # `Conn::count_sack_ack`, the one place proofs read it

Outside fast recovery, on a synchronized connection with data in flight, an ACK with a new
SACK block is counted (up to `3`), and Limited Transmit follows the count.
`count_sack_ack_iff` states a run as `EnterSackDupStep`. This is the only file that unfolds
`arrive.Conn.count_sack_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (ok_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The count of ACKs with a new SACK block after one more: it stops at `3`. -/
def enterSackDups (dups : U8) : U8 :=
  if dups < 3#u8 then core.num.U8.saturating_add dups 1#u8 else dups

theorem enterSackDups_val (dups : U8) :
    (enterSackDups dups).val = if dups.val < 3 then dups.val + 1 else dups.val := by
  have three : dups < 3#u8 ↔ dups.val < 3 := Iff.rfl
  simp only [enterSackDups, three]
  split
  · rename_i few
    rw [core.num.U8.saturating_add_val_eq, UScalar.max_def]
    exact Nat.min_eq_right (Nat.le_trans (Nat.succ_le_of_lt few) (by decide))
  · rfl

theorem enterSackDups_le (dups : U8) : (enterSackDups dups).val ≤ dups.val + 1 := by
  rw [enterSackDups_val]
  split <;> omega

/-- The row before `refresh_cold_mask` when an ACK with a new SACK block is counted: the first
two allow one more segment each (RFC 6675 section 5 step 3), and the third ends the credit. So
does an ACK while SND.UNA is below the blocks the scoreboard dropped, since the count may then
be too low. -/
def enterSackDupRow (self : conn.Conn B E) (eceBlock : Bool) : conn.Conn B E :=
  let counted := { self with incarnation := { self.incarnation with
    send_cold := { self.incarnation.send_cold with
      sack_dups := enterSackDups self.incarnation.send_cold.sack_dups } } }
  if enterSackDups self.incarnation.send_cold.sack_dups < 3#u8 ∧
      self.sacked.dropped ≤ self.incarnation.send.una then
    allowLimited counted eceBlock
  else { counted with incarnation := { counted.incarnation with
    send_cold := { counted.incarnation.send_cold with limited_credit := 0#u8 } } }

/-- What a run of `count_sack_ack` does: an ACK with a new SACK block is counted. One with none
ends the credit while SND.UNA is below the blocks the scoreboard dropped, since it may have had
a new block the scoreboard cannot tell. -/
inductive EnterSackDupStep (self : conn.Conn B E) (eceBlock newSack : Bool) :
    conn.Conn B E → Prop
  | counted {self1 : conn.Conn B E}
      (notFast : self.incarnation.congestion.recovery ≠ congestion.Recovery.Fast)
      (synchronized : self.incarnation.send.iss < self.incarnation.send.una)
      (inFlight : self.incarnation.send.una < self.incarnation.send.max)
      (hasNewSack : newSack = true)
      (refreshOk : conn.Conn.refresh_cold_mask iR iM eR eM (enterSackDupRow self eceBlock) =
        ok self1) :
      EnterSackDupStep self eceBlock newSack self1
  | unseen
      (notFast : self.incarnation.congestion.recovery ≠ congestion.Recovery.Fast)
      (synchronized : self.incarnation.send.iss < self.incarnation.send.una)
      (inFlight : self.incarnation.send.una < self.incarnation.send.max)
      (noNewSack : newSack = false)
      (unsure : self.incarnation.send.una < self.sacked.dropped) :
      EnterSackDupStep self eceBlock newSack { self with incarnation := { self.incarnation with
        send_cold := { self.incarnation.send_cold with limited_credit := 0#u8 } } }
  | keep
      (no_bump : self.incarnation.congestion.recovery = congestion.Recovery.Fast ∨
        self.incarnation.send.una ≤ self.incarnation.send.iss ∨
        self.incarnation.send.max ≤ self.incarnation.send.una ∨
        newSack = false ∧ self.sacked.dropped ≤ self.incarnation.send.una) :
      EnterSackDupStep self eceBlock newSack self

/-- `enterSackDupRow` counts the ACK and changes the cold mask and the credit. -/
theorem enterSackDupRow_writes (self : conn.Conn B E) (eceBlock : Bool) :
    ∃ (mask credit : U8), enterSackDupRow self eceBlock = { self with
      incarnation := { self.incarnation with
        cold_mask := mask,
        send_cold := { self.incarnation.send_cold with
          sack_dups := enterSackDups self.incarnation.send_cold.sack_dups,
          limited_credit := credit } } } := by
  unfold enterSackDupRow
  dsimp only
  split
  · exact allowLimited_writes _ eceBlock
  · exact ⟨_, _, rfl⟩

/-- Every other mark of the cold mask stays. -/
theorem enterSackDupRow_mask (self : conn.Conn B E) (eceBlock : Bool) {bits : Nat}
    (apart : conn.COLD_LIMITED.val &&& bits = 0) :
    (enterSackDupRow self eceBlock).incarnation.cold_mask.val &&& bits =
      self.incarnation.cold_mask.val &&& bits := by
  unfold enterSackDupRow
  dsimp only
  split
  · exact allowLimited_mask _ eceBlock apart
  · rfl

/-- `EnterSackDupStep` changes only `sack_dups`, `limited_credit` and `cold_mask`, and adds at
most one to the count. -/
theorem EnterSackDupStep.exists_shape {self self1 : conn.Conn B E} {eceBlock newSack : Bool}
    (h : EnterSackDupStep iR iM eR eM self eceBlock newSack self1) :
    ∃ (dups credit mask : U8),
      self1 = { self with
        incarnation := { self.incarnation with
          cold_mask := mask,
          send_cold := { self.incarnation.send_cold with
            sack_dups := dups, limited_credit := credit } } } ∧
      dups.val ≤ self.incarnation.send_cold.sack_dups.val + 1 := by
  cases h with
  | counted _ _ _ _ refreshOk =>
    obtain ⟨mask, refreshed⟩ :=
      TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM (enterSackDupRow self eceBlock)
    obtain ⟨_, credit, row⟩ := enterSackDupRow_writes self eceBlock
    cases ok_inj (refreshOk.symm.trans refreshed)
    rw [row]
    exact ⟨_, credit, mask, rfl, enterSackDups_le _⟩
  | unseen => exact ⟨_, _, _, rfl, Nat.le_succ _⟩
  | keep _ => exact ⟨_, _, _, rfl, Nat.le_succ _⟩

/-- In fast recovery, before our SYN is acknowledged and with nothing in flight the row stays. -/
theorem EnterSackDupStep.kept {self self1 : conn.Conn B E} {eceBlock newSack : Bool}
    (h : EnterSackDupStep iR iM eR eM self eceBlock newSack self1)
    (still : self.incarnation.congestion.recovery = congestion.Recovery.Fast ∨
      self.incarnation.send.una ≤ self.incarnation.send.iss ∨
      self.incarnation.send.max ≤ self.incarnation.send.una) : self1 = self := by
  cases h with
  | counted notFast synchronized inFlight | unseen notFast synchronized inFlight =>
    rcases still with fast | early | idle
    · exact absurd fast notFast
    · exact absurd synchronized (Nat.not_lt_of_le early)
    · exact absurd inFlight (Nat.not_lt_of_le idle)
  | keep _ => rfl

/-- The count stays, or the ACK has a new SACK block and is counted. -/
theorem EnterSackDupStep.dups {self self1 : conn.Conn B E} {eceBlock newSack : Bool}
    (h : EnterSackDupStep iR iM eR eM self eceBlock newSack self1) :
    self1.incarnation.send_cold.sack_dups = self.incarnation.send_cold.sack_dups ∨
      (newSack = true ∧ self1.incarnation.send_cold.sack_dups =
        enterSackDups self.incarnation.send_cold.sack_dups) := by
  cases h with
  | counted _ _ _ news refreshOk =>
    obtain ⟨_, refreshed⟩ :=
      TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM (enterSackDupRow self eceBlock)
    obtain ⟨_, _, row⟩ := enterSackDupRow_writes self eceBlock
    cases ok_inj (refreshOk.symm.trans refreshed)
    exact .inr ⟨news, by rw [row]⟩
  | unseen | keep => exact .inl rfl

/-- The effect lemma of `Conn::count_sack_ack`: a run is an `EnterSackDupStep`. -/
theorem count_sack_ack_iff {self self1 : conn.Conn B E} {eceBlock newSack : Bool} :
    arrive.Conn.count_sack_ack iR iM eR eM self eceBlock newSack = ok self1 ↔
      EnterSackDupStep iR iM eR eM self eceBlock newSack self1 := by
  have count : (if self.incarnation.send_cold.sack_dups < 3#u8
      then self.incarnation.send_cold.sack_dups + 1#u8
      else ok self.incarnation.send_cold.sack_dups) =
      ok (enterSackDups self.incarnation.send_cold.sack_dups) := by
    have value := enterSackDups_val self.incarnation.send_cold.sack_dups
    split
    · rename_i few
      rw [Library.add_iff]
      exact value.trans (ite_eq_left few)
    · rename_i enough
      rw [enterSackDups, ite_eq_right enough]
  by_cases now : self.incarnation.congestion.recovery ≠ congestion.Recovery.Fast ∧
      self.incarnation.send.iss < self.incarnation.send.una ∧
      self.incarnation.send.una < self.incarnation.send.max
  · obtain ⟨notFast, synchronized, inFlight⟩ := now
    unfold arrive.Conn.count_sack_ack
    cases other : self.incarnation.congestion.recovery with
    | Fast => exact absurd other notFast
    | None | Timeout =>
      simp only [count, bind_ok, uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true,
        decide_true, Bool.true_and, gt_iff_lt, synchronized, inFlight, ↓reduceIte]
      rw [← other]
      have moves : ¬ (self.incarnation.congestion.recovery = congestion.Recovery.Fast ∨
          self.incarnation.send.una ≤ self.incarnation.send.iss ∨
          self.incarnation.send.max ≤ self.incarnation.send.una) := by
        simp only [not_or, not_le]
        exact ⟨notFast, synchronized, inFlight⟩
      cases newSack with
      | true =>
        simp only [↓reduceIte, allow_limited_transmit_eq, conn.Conn.end_limited_credit_eq,
          Bool.and_eq_true, decide_eq_true_eq]
        rw [← apply_ite ok (_ < 3#u8 ∧ _), bind_ok]
        refine ⟨fun run => .counted notFast synchronized inFlight rfl run, fun step => ?_⟩
        cases step with
        | counted _ _ _ _ refreshOk => exact refreshOk
        | unseen _ _ _ none => cases none
        | keep no_bump =>
          exact (moves (no_bump.imp_right (Or.imp_right (·.resolve_right (nomatch ·.1))))).elim
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, conn.Conn.end_limited_credit_eq]
        by_cases unsure : self.sacked.dropped > self.incarnation.send.una
        · rw [ite_eq_left unsure]
          refine ⟨fun run => ?_, fun step => ?_⟩
          · cases ok_inj run
            exact .unseen notFast synchronized inFlight rfl unsure
          · cases step with
            | counted _ _ _ news => cases news
            | unseen => rfl
            | keep no_bump =>
              exact (moves (no_bump.imp_right (Or.imp_right
                (·.resolve_right fun sure => Nat.not_lt_of_le sure.2 unsure)))).elim
        · rw [ite_eq_right unsure]
          refine ⟨fun run => ?_, fun step => ?_⟩
          · cases ok_inj run
            exact .keep (.inr (.inr (.inr ⟨rfl, Nat.le_of_not_lt unsure⟩)))
          · cases step with
            | counted _ _ _ news => cases news
            | unseen _ _ _ _ other => exact absurd other unsure
            | keep _ => rfl
  · have still : self.incarnation.congestion.recovery = congestion.Recovery.Fast ∨
        self.incarnation.send.una ≤ self.incarnation.send.iss ∨
        self.incarnation.send.max ≤ self.incarnation.send.una := by
      simpa only [not_and_or, not_not, not_lt] using now
    have kept : arrive.Conn.count_sack_ack iR iM eR eM self eceBlock newSack = ok self := by
      unfold arrive.Conn.count_sack_ack
      cases rec : self.incarnation.congestion.recovery with
      | Fast =>
        simp only [bind_ok, uncurry_apply_pair, not_true_eq_false, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        rw [← rec]
      | None | Timeout =>
        have shut : ¬ (self.incarnation.send.iss < self.incarnation.send.una ∧
            self.incarnation.send.una < self.incarnation.send.max) :=
          fun both => now ⟨by rw [rec]; nofun, both⟩
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true,
          true_and, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, shut, ↓reduceIte]
        rw [← rec]
    rw [kept]
    refine ⟨fun run => ?_, fun step => congrArg ok (step.kept iR iM eR eM still).symm⟩
    cases ok_inj run
    exact .keep (still.imp_right (Or.imp_right Or.inl))

end TcpEffect

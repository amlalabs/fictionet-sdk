import TcpLayer.Lemmas.Flight.FinHistory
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
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Output.RefusedAfterSent

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv

open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersProgress (offer_reset_facts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurst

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

section BurstDef

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

noncomputable def L1 (s : Tcp M Bf Rn Rw Ow) : Nat := sumRows mem s.rows rowSendProgress
noncomputable def L2 (s : Tcp M Bf Rn Rw Ow) : Nat := s.owed_len.val + sumRows mem s.rows resetBit
/-- 6-level lexicographic `burst` measure for Clauses 5 & 6 of `MeetsRfc.progress`. -/
noncomputable def burst (s : Tcp M Bf Rn Rw Ow) : Nat :=
  lex6 B1 B2 B3 B4 B5 (L6 s) (L5 s) (L4 mem s) (L3 mem s) (L2 mem s) (L1 mem s)

/-- Outstanding path repair work over all allocated rows. -/
noncomputable def repairBudget (s : Tcp M Bf Rn Rw Ow) : Nat :=
  sumRows mem s.rows (fun row => TcpLayerFlight.flightRetryWork row.flight)

def B_REPAIR : Nat := (Usize.max + 1) * (2 * (U64.max + 1))

theorem repairBudget_lt (s : Tcp M Bf Rn Rw Ow) : repairBudget mem s < B_REPAIR := by
  let rowBound := 2 * (U64.max + 1)
  have rows := sumRows_le_mul mem s.rows (fun row => TcpLayerFlight.flightRetryWork row.flight)
    rowBound (fun row => (TcpLayerFlight.flightRetryWork_lt row.flight).le)
  have positive : 0 < rowBound := by dsimp [rowBound]; omega
  have bound : Usize.max * rowBound < (Usize.max + 1) * rowBound := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact rows.trans_lt bound

/-- The timer loop counts ordinary progress, path MSS, and pending repair work. -/
noncomputable def retryBurst (s : Tcp M Bf Rn Rw Ow) : Nat :=
  (burst mem s * B_MSS + mssBudget mem s) * B_REPAIR + repairBudget mem s

theorem retryBurst_le {s s' : Tcp M Bf Rn Rw Ow}
    (previous : burst mem s' ≤ burst mem s) (mss : mssBudget mem s' ≤ mssBudget mem s)
    (repair : repairBudget mem s' ≤ repairBudget mem s) : retryBurst mem s' ≤ retryBurst mem s :=
  lex2_le (lex2_le previous mss) repair

theorem retryBurst_lt_of_burst {s s' : Tcp M Bf Rn Rw Ow}
    (previous : burst mem s' < burst mem s) : retryBurst mem s' < retryBurst mem s :=
  lex2_lt_left (lex2_lt_left previous (mssBudget_lt mem s')) (repairBudget_lt mem s')

theorem burst_le_of_retryBurst_le {s s' : Tcp M Bf Rn Rw Ow}
    (bound : retryBurst mem s' ≤ retryBurst mem s) : burst mem s' ≤ burst mem s := by
  by_contra larger
  exact (not_lt_of_ge bound) (retryBurst_lt_of_burst mem (Nat.lt_of_not_ge larger))

theorem retryBurst_lt_of_mss {s s' : Tcp M Bf Rn Rw Ow}
    (previous : burst mem s' = burst mem s) (mss : mssBudget mem s' < mssBudget mem s) :
    retryBurst mem s' < retryBurst mem s := by
  unfold retryBurst
  apply lex2_lt_left _ (repairBudget_lt mem s')
  rw [previous]
  exact Nat.add_lt_add_left mss _

theorem retryBurst_lt_of_repair {s s' : Tcp M Bf Rn Rw Ow}
    (previous : burst mem s' ≤ burst mem s) (mss : mssBudget mem s' ≤ mssBudget mem s)
    (repair : repairBudget mem s' < repairBudget mem s) : retryBurst mem s' < retryBurst mem s :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right B_REPAIR (lex2_le previous mss)) repair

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

theorem burst_lt_of_clock_gt {s s' : Tcp M Bf Rn Rw Ow}
    (hlt : s.clock.val < s'.clock.val) : burst mem s' < burst mem s := by
  have hfar : s'.clock.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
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
    (hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n)
    (hlt : at_.val < n.val)
    (hr1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some r1))
    (hr2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some r2))
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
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
    (hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n)
    (hlt : at_.val < n.val)
    (hr1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some r1))
    (hr2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some r2))
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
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

/-- A terminal row write either advances the ordinary timer order or consumes repair work. -/
inductive RowRetryProgress (clk : U64) (before after : conn.Conn Bf Rn) : Prop where
  | ordinary (less : rowBurstLt clk before after)
  | repair (otherWork : rowBurstLe clk before after)
      (mss : rowMssBudget after ≤ rowMssBudget before)
      (work : TcpLayerFlight.flightRetryWork after.flight < TcpLayerFlight.flightRetryWork before.flight)

theorem retryBurst_lt_of_row_update {s s' : Tcp M Bf Rn Rw Ow} {n at_ : Usize}
    {before after : conn.Conn Bf Rn}
    (clock : s'.clock = s.clock)
    (deferred : L5 s' ≤ L5 s)
    (owed : s'.owed_len.val ≤ s.owed_len.val)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (newCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n)
    (bound : at_.val < n.val)
    (oldRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some before))
    (newRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some after))
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (progress : RowRetryProgress s.clock before after) :
    retryBurst mem s' < retryBurst mem s := by
  cases progress with
  | ordinary less =>
    exact retryBurst_lt_of_burst mem
      (burst_lt_of_row_update mem clock deferred owed counted newCount bound oldRead newRead other less)
  | repair otherWork mss work =>
    apply retryBurst_lt_of_repair mem
    · exact burst_le_of_row_update mem clock deferred owed counted newCount bound oldRead newRead other otherWork
    · have sum := mssBudget_update mem counted newCount bound oldRead newRead other
      omega
    · have sum := sumRows_update mem s.rows s'.rows (fun row => TcpLayerFlight.flightRetryWork row.flight)
        n at_ before after counted newCount bound oldRead newRead other
      unfold repairBudget
      omega

theorem take_owed_burst_lt (s s1 : Tcp M Bf Rn Rw Ow) (owed : Owed)
    (h : Tcp.take_owed mem s = ok (owed, s1)) :
    burst mem s1 < burst mem s := by
  simp only [TcpEffect.Tcp.take_owed_eq] at h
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

theorem offer_reset_burst_and_retry_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (o : Option Usize) (n : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (h : Tcp.offer_reset mem s at_ now = ok (o, s1)) :
    burst mem s1 ≤ burst mem s ∧ retryBurst mem s1 ≤ retryBurst mem s := by
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  obtain ⟨places, _, h⟩ := bind_ok_inv h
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
          have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = ok (some row) := by
            rw [hread1 at_]; simp
          have other j (hj : j ≠ at_) :
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
            rw [hread1 j]; simp [hj]
          have previous := burst_le_of_row_update mem (s := s) (s' := { s with rows := back0 (some row) })
            rfl (le_refl _) (le_refl _) hcnt (hc1.trans hcnt) hat hrow0 selected other (rowBurstLe_refl s.clock row)
          have mss := mssBudget_update mem (s := s) (s' := { s with rows := back0 (some row) })
            hcnt (hc1.trans hcnt) hat hrow0 selected other
          have work := sumRows_update mem s.rows (back0 (some row))
            (fun row => TcpLayerFlight.flightRetryWork row.flight) n at_ row row
            hcnt (hc1.trans hcnt) hat hrow0 selected other
          exact ⟨previous, retryBurst_le mem previous (by omega) (by unfold repairBudget; dsimp; omega)⟩
        | Owed ends sq tos hop ts_p ts_v ts_e =>
          simp only [hr] at h
          obtain ⟨⟨st', b⟩, hst', h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨b1, _, h⟩ := bind_ok_inv h
          obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨o1, _, h⟩ := bind_ok_inv h
          have hs1_eq : s1 = { s2 with prepared := Prepared.Reset } := by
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
          have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok n := by
            rw [hrows2]; exact hc1.trans hcnt
          have hhr2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some r2) := by
            rw [hrows2, hread1 at_]; simp
          have hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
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
          have work := sumRows_update mem s.rows s2.rows (fun row => TcpLayerFlight.flightRetryWork row.flight)
            n at_ row r2 hcnt hcnt2 hat hrow0 hhr2 hother
          have sameWork : TcpLayerFlight.flightRetryWork r2.flight = TcpLayerFlight.flightRetryWork row.flight := rfl
          exact ⟨previous, retryBurst_le mem previous (by omega) (by unfold repairBudget; dsimp; omega)⟩

private def refusalClearsPersist {B E : Type} (sent : conn.Conn B E) : Bool :=
  match sent.incarnation.congestion.recovery with
  | .Timeout => decide (sent.send.next = sent.send.una ∧
      sent.send.next ≠ sent.send.max ∧ sent.timers.persist ≠ seq.FAR)
  | _ => false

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

theorem refused_after_sent_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (sent : conn.Conn B E) (plan : output.Plan) :
    output.Conn.refused_after_sent iR iM eR eM sent plan =
      ok (unsentAfterSent (planOccupies plan) sent) := by
  cases occ : planOccupies plan
  · rw [unsentAfterSent_false]
    have hadv : TcpEffect.refusedAdvances sent plan = false := by
      unfold TcpEffect.refusedAdvances planOccupies at *
      simp only [occ, Bool.false_and]
    exact (TcpEffect.refused_after_sent_effect iR iM eR eM sent plan sent).mpr (.unchanged hadv)
  · rw [unsentAfterSent_true]
    have hocc : (decide (plan.text > 0#u64) ||
        ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true := occ
    cases phase : sent.incarnation.congestion.recovery
    · have hadv : TcpEffect.refusedAdvances sent plan = false := by
        simp only [TcpEffect.refusedAdvances, phase, Bool.and_false]
      have href : refusedRow sent = sent := by
        unfold refusedRow refusalClearsPersist
        simp only [phase, Bool.false_eq_true, ↓reduceIte]
      rw [href]
      exact (TcpEffect.refused_after_sent_effect iR iM eR eM sent plan sent).mpr (.unchanged hadv)
    · have hadv : TcpEffect.refusedAdvances sent plan = false := by
        simp only [TcpEffect.refusedAdvances, phase, Bool.and_false]
      have href : refusedRow sent = sent := by
        unfold refusedRow refusalClearsPersist
        simp only [phase, Bool.false_eq_true, ↓reduceIte]
      rw [href]
      exact (TcpEffect.refused_after_sent_effect iR iM eR eM sent plan sent).mpr (.unchanged hadv)
    · have hadv : TcpEffect.refusedAdvances sent plan = true := by
        simp only [TcpEffect.refusedAdvances, hocc, phase, Bool.and_true]
      by_cases rewound : sent.incarnation.send.next = sent.incarnation.send.una <;>
        by_cases moves : sent.incarnation.send.next ≠ sent.incarnation.send.max <;>
        by_cases finite : sent.incarnation.timers.persist ≠ seq.FAR
      · have hclear : TcpEffect.refusedClearsPersist sent = true := by
          simp only [TcpEffect.refusedClearsPersist, Bool.and_eq_true, decide_eq_true_eq,
            bne_iff_ne, ne_eq]
          exact ⟨⟨rewound, moves⟩, finite⟩
        have hrcp : refusalClearsPersist sent = true := by
          unfold refusalClearsPersist
          rw [phase]
          simp only [decide_eq_true_eq]
          exact ⟨rewound, moves, finite⟩
        have hsett := refusalWake_settle sent.incarnation.timers
        have href : refusedRow sent = TcpEffect.refusedNextTimers sent
            { sent.incarnation.timers with
              persist := seq.FAR, wake := refusalWake sent.incarnation.timers } := by
          unfold refusedRow
          rw [phase, hrcp]
          simp only [↓reduceIte]
        rw [href]
        exact (TcpEffect.refused_after_sent_effect iR iM eR eM sent plan _).mpr
          (.advance_clear_persist hadv hclear hsett)
      all_goals
        have hclear : TcpEffect.refusedClearsPersist sent = false := by
          refine Bool.eq_false_iff.mpr fun h => ?_
          simp only [TcpEffect.refusedClearsPersist, Bool.and_eq_true, decide_eq_true_eq,
            bne_iff_ne, ne_eq] at h
          tauto
        have hrcp : refusalClearsPersist sent = false := by
          refine Bool.eq_false_iff.mpr fun h => ?_
          unfold refusalClearsPersist at h
          rw [phase] at h
          simp only [decide_eq_true_eq] at h
          exact absurd h (fun ⟨a, b, c⟩ => by
            dsimp only [conn.Conn.send, conn.Conn.timers] at a b c
            tauto)
        have href : refusedRow sent = TcpEffect.refusedNextOnly sent := by
          unfold refusedRow
          rw [phase, hrcp]
          simp only [Bool.false_eq_true, ↓reduceIte]
        rw [href]
        exact (TcpEffect.refused_after_sent_effect iR iM eR eM sent plan _).mpr
          (.advance_only hadv hclear)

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
  · simp only [clears, ↓reduceIte, refusalWake, TcpEffect.wakeOf, TcpEffect.lesser_val]
    change min (min (min sent.timers.retransmit.val seq.FAR.val)
      (min sent.timers.time_wait.val sent.timers.ack.val)) sent.timers.idle.val =
        min sent.timers.retransmit.val (min sent.timers.ack.val
          (min sent.timers.time_wait.val (min seq.FAR.val sent.timers.idle.val)))
    omega
  · simpa only [clears, Bool.false_eq_true, ↓reduceIte] using wake

private theorem refusedRow_burst_frame {B E : Type} (clk : U64) (sent : conn.Conn B E)
    (bound : sent.send.next.val ≤ sent.send.max.val) :
    probeAnsBit (refusedRow sent) = probeAnsBit sent ∧
      tickingCount clk (refusedRow sent) ≤ tickingCount clk sent ∧
      resetBit (refusedRow sent) = resetBit sent ∧
      rowSendProgress (refusedRow sent) ≤ rowSendProgress sent := by
  cases phase : sent.incarnation.congestion.recovery <;> simp only [refusedRow, phase]
  case None => exact ⟨rfl, le_refl _, rfl, le_refl _⟩
  case Fast => exact ⟨rfl, le_refl _, rfl, le_refl _⟩
  case Timeout =>
    refine ⟨rfl, ?_, rfl, ?_⟩
    · unfold tickingCount
      have branch : ∀ {p : Prop} [Decidable p] {a b b' : Nat}, b' ≤ b →
          (if p then a else b') ≤ (if p then a else b) := fun h => by split <;> first | exact Nat.le_refl _ | exact h
      exact branch (Nat.add_le_add_left
        (liveCount_mono (r := timerReached sent.incarnation.timers.retransmit clk)
          (r' := timerReached sent.incarnation.timers.retransmit clk) (b := 1) (b' := 1)
          (row := sent) (row' := { sent with incarnation.send.next := sent.incarnation.send.max })
          rfl (fun before => before.trans_le bound) (Nat.le_refl _) (Nat.le_refl _)) _)
    have distance : seq.LIMIT.val - min sent.incarnation.send.max.val seq.LIMIT.val ≤
        seq.LIMIT.val - min sent.incarnation.send.next.val seq.LIMIT.val :=
      Nat.sub_le_sub_left (min_le_min bound (Nat.le_refl _)) _
    have rank := Nat.mul_le_mul_right (4 * (seq.LIMIT.val + 4)) distance
    simp only [rowSendProgress, synUnsentBit, resendRank]
    omega

private theorem rowBurstLt_refusedRow {B E : Type} {clk : U64} {old sent : conn.Conn B E}
    (bound : sent.send.next.val ≤ sent.send.max.val)
    (less : rowBurstLt clk old sent) :
    rowBurstLt clk old (refusedRow sent) := by
  obtain ⟨probe, timers, reset, progress⟩ := refusedRow_burst_frame clk sent bound
  unfold rowBurstLt at less ⊢
  rw [probe, reset]
  rcases less with probeLt | ⟨probeEq, timersLt | ⟨timersEq, resetLt | ⟨resetEq, sendLt⟩⟩⟩
  · exact Or.inl probeLt
  · exact Or.inr ⟨probeEq, Or.inl (timers.trans_lt timersLt)⟩
  · exact Or.inr ⟨probeEq, (Nat.lt_or_eq_of_le (timers.trans (le_of_eq timersEq))).imp id
      fun same => ⟨same, Or.inl resetLt⟩⟩
  · exact Or.inr ⟨probeEq, (Nat.lt_or_eq_of_le (timers.trans (le_of_eq timersEq))).imp id
      fun same => ⟨same, Or.inr ⟨resetEq, progress.trans_lt sendLt⟩⟩⟩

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

theorem rowRetryProgress_unsentAfterSent {B E : Type} {clk : U64} {occ : Bool}
    {old sent : conn.Conn B E}
    (bound : sent.send.next.val ≤ sent.send.max.val)
    (progress : RowRetryProgress clk old sent) :
    RowRetryProgress clk old (unsentAfterSent occ sent) := by
  cases occ
  · exact progress
  · cases progress with
    | ordinary less => exact .ordinary (rowBurstLt_refusedRow bound less)
    | repair otherWork mss work =>
      obtain ⟨probe, timers, reset, send⟩ := refusedRow_burst_frame clk sent bound
      have refusal : rowBurstLe clk sent (refusedRow sent) :=
        Or.inr ⟨probe, (Nat.lt_or_eq_of_le timers).imp id fun same => ⟨same, Or.inr ⟨reset, send⟩⟩⟩
      have fields : rowMssBudget (refusedRow sent) = rowMssBudget sent ∧
          (refusedRow sent).flight = sent.flight := by
        cases phase : sent.incarnation.congestion.recovery <;>
          simp only [refusedRow, phase] <;> exact ⟨rfl, trivial⟩
      obtain ⟨mssSame, flightSame⟩ := fields
      exact .repair (rowBurstLe_trans otherWork refusal) (mssSame ▸ mss) (flightSame ▸ work)

theorem rowBurstLt_unsentAfterSent {B E : Type} {clk : U64} {occ : Bool}
    {old sent : conn.Conn B E}
    (bound : sent.send.next.val ≤ sent.send.max.val)
    (less : rowBurstLt clk old sent) :
    rowBurstLt clk old (unsentAfterSent occ sent) := by
  cases occ
  · exact less
  · exact rowBurstLt_refusedRow bound less

/-- Refusal updates the selected row through the engine loss bookkeeping
and restores the timer-resend frontier before writing the row back. -/
theorem unsent_chosen_row_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s'' : Tcp M Bf Rn Rw Ow) (now : U64) (at_ : Usize) (c : conn.Conn Bf Rn)
    (hp : s.prepared = Prepared.Row at_)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
    (h : Tcp.unsent_chosen mem s now = ok s'') :
    ∃ (back : Option (conn.Conn Bf Rn) → Rw) (after : conn.Conn Bf Rn),
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some c, back) ∧
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (rowAtClock (effNow s now) { c with incarnation := { c.incarnation with wait_v6 := 0#u64 } })
        s.built (effNow s now) = ok after ∧
      s''.clock = effNow s now ∧
      s''.rows = back (some (unsentAfterSent (planOccupies s.built.plan) after)) ∧
      s''.owed_len = s.owed_len ∧ s''.deferred_mask = s.deferred_mask ∧
      s''.deferred_at = s.deferred_at := by
  simp only [TcpEffect.Tcp.unsent_chosen_eq] at h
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

#print axioms take_owed_burst_lt
#print axioms unsent_chosen_row_spec
end BurstDef
end TcpLayerTopTimersBurst

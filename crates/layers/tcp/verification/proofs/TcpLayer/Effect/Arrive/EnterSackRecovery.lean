import FictionetLayerTcp
import Library
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Congestion.CutOnce

/-! # `Conn::enter_sack_recovery`, the one place proofs read it

`enter_sack_recovery` counts SACK duplicate acknowledgments (up to `3`) when
the connection is synchronized, in flight, not already in recovery, and the
incoming segment learned new SACK information, then enters SACK fast recovery
when `send.una - 1` has reached `recover`, data is in flight
(`send.una < send.max`), and either `sack_dups ≥ 3` or `Runs::lost_edge` finds
lost data past `send.una`.

`enter_sack_recovery_effect` states a run as `EnterSackRecoveryRun`. This is
the only file that unfolds `arrive.Conn.enter_sack_recovery`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv bind_pair_ok_inv ok_inj ok_pair_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row after updating `send_cold.sack_dups` prior to `refresh_cold_mask`. -/
def enterSackDupRow (self : conn.Conn B E) (dups : U8) : conn.Conn B E :=
  { self with
    incarnation := { self.incarnation with
      send_cold := { self.incarnation.send_cold with sack_dups := dups } } }

/-- Optional saturating increment of `send_cold.sack_dups` (up to `3`) and
cold-mask refresh at the start of `enter_sack_recovery`. -/
inductive EnterSackDupStep (self : conn.Conn B E) (newSack : Bool) : conn.Conn B E → Prop
  | bump_inc {nextDups : U8} {self1 : conn.Conn B E}
      (recNone : self.incarnation.congestion.recovery = congestion.Recovery.None)
      (synchronized : self.incarnation.send.iss < self.incarnation.send.una)
      (inFlight : self.incarnation.send.una < self.incarnation.send.max)
      (hasNewSack : newSack = true)
      (lt3 : self.incarnation.send_cold.sack_dups < 3#u8)
      (addOk : self.incarnation.send_cold.sack_dups + 1#u8 = ok nextDups)
      (refreshOk : conn.Conn.refresh_cold_mask iR iM eR eM (enterSackDupRow self nextDups) = ok self1) :
      EnterSackDupStep self newSack self1
  | bump_cap {self1 : conn.Conn B E}
      (recNone : self.incarnation.congestion.recovery = congestion.Recovery.None)
      (synchronized : self.incarnation.send.iss < self.incarnation.send.una)
      (inFlight : self.incarnation.send.una < self.incarnation.send.max)
      (hasNewSack : newSack = true)
      (ge3 : 3#u8 ≤ self.incarnation.send_cold.sack_dups)
      (refreshOk : conn.Conn.refresh_cold_mask iR iM eR eM
        (enterSackDupRow self self.incarnation.send_cold.sack_dups) = ok self1) :
      EnterSackDupStep self newSack self1
  | keep
      (no_bump : self.incarnation.congestion.recovery ≠ congestion.Recovery.None ∨
        self.incarnation.send.una ≤ self.incarnation.send.iss ∨
        self.incarnation.send.max ≤ self.incarnation.send.una ∨
        newSack = false) :
      EnterSackDupStep self newSack self

/-- `EnterSackDupStep` changes only `send_cold.sack_dups` and `cold_mask`. -/
theorem EnterSackDupStep.exists_shape {self self1 : conn.Conn B E} {newSack : Bool}
    (h : EnterSackDupStep iR iM eR eM self newSack self1) :
    ∃ (dups mask : U8),
      self1 = { self with
        incarnation := { self.incarnation with
          cold_mask := mask,
          send_cold := { self.incarnation.send_cold with sack_dups := dups } } } := by
  cases h with
  | @bump_inc nextDups _ _ _ _ _ _ _ refreshOk =>
    obtain ⟨mask, hmask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM (enterSackDupRow self nextDups)
    cases ok_inj (refreshOk.symm.trans hmask)
    exact ⟨nextDups, mask, rfl⟩
  | @bump_cap _ _ _ _ _ _ refreshOk =>
    obtain ⟨mask, hmask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
      (enterSackDupRow self self.incarnation.send_cold.sack_dups)
    cases ok_inj (refreshOk.symm.trans hmask)
    exact ⟨self.incarnation.send_cold.sack_dups, mask, rfl⟩
  | keep _ =>
    exact ⟨self.incarnation.send_cold.sack_dups, self.incarnation.cold_mask, rfl⟩

/-- The saved recovery-exit state when `advancingAck` is set, else the
existing `recovery_exit`. -/
def enterSackExit (self : conn.Conn B E) (advancingAck : Bool) : Option conn.RecoveryExit :=
  if advancingAck then
    some { cwnd := self.incarnation.congestion.cwnd,
           ssthresh := self.incarnation.congestion.ssthresh,
           mss := self.incarnation.congestion.mss }
  else self.recovery_exit

/-- The congestion state after optional ECE capping of `ssthresh`. -/
def enterSackCapSsthresh (self : conn.Conn B E) (eceBlock : Bool) (c : congestion.Congestion) :
    congestion.Congestion :=
  if eceBlock then { c with ssthresh := lesser c.ssthresh self.incarnation.congestion.ssthresh }
  else c

/-- The connection passed to `cap_successive_loss`: congestion state with
`cwnd` set to the new `ssthresh`, updated `cc`, and `recovery_exit`. -/
def enterSackPreCap (self : conn.Conn B E) (eceBlock advancingAck : Bool)
    (c : congestion.Congestion) (cc : conn.Cc) : conn.Conn B E :=
  let c2 := enterSackCapSsthresh self eceBlock c
  { self with
    incarnation := { self.incarnation with
      congestion := { c2 with cwnd := c2.ssthresh },
      cc := cc },
    recovery_exit := enterSackExit self advancingAck }

/-- The connection after optional ECE capping of `cwnd` to the pre-recovery
`cwnd`. -/
def enterSackCapCwnd (self self1 : conn.Conn B E) (eceBlock : Bool) : conn.Conn B E :=
  if eceBlock then
    { self1 with
      incarnation := { self1.incarnation with
        congestion := { self1.incarnation.congestion with
          cwnd := lesser self1.incarnation.congestion.cwnd self.incarnation.congestion.cwnd } } }
  else self1

/-- The connection passed to `init_recovery_budget`: Fast recovery,
`recover := maxPrev`, `loss_flight := flight`, `sack_resent := 0`, and
`sack_dups := 0`. -/
def enterSackPreBudget (self3 : conn.Conn B E) (flight maxPrev : U64) : conn.Conn B E :=
  { self3 with
    incarnation := { self3.incarnation with
      congestion := { self3.incarnation.congestion with
        recovery := congestion.Recovery.Fast,
        recover := maxPrev },
      send_cold := { self3.incarnation.send_cold with
        loss_flight := flight,
        sack_resent := 0#u64,
        sack_dups := 0#u8 } } }

/-- The ECN state before refreshing the cold mask: `cwr_owed` and
`reduced_until := send.max` when ECN is agreed. -/
def enterSackEcnState (self self4 : conn.Conn B E) : conn.EcnState :=
  match self4.incarnation.agreed.ecn with
  | .Off => self4.incarnation.ecn
  | .On => { self4.incarnation.ecn with
      cwr_owed := true,
      reduced_until := self.incarnation.send.max }

/-- The hold of an ECN-Echo stays. -/
theorem enterSackEcnState_hold (self self4 : conn.Conn B E) :
    (enterSackEcnState self self4).timer_hold = self4.incarnation.ecn.timer_hold := by
  unfold enterSackEcnState
  split <;> rfl

/-- The connection passed to `refresh_cold_mask`: `resend := First`, updated
ECN state, and `rxt := send.una`. -/
def enterSackPreRefresh (self self4 : conn.Conn B E) : conn.Conn B E :=
  { self4 with
    incarnation := { self4.incarnation with
      resend := conn.Resend.First,
      ecn := enterSackEcnState self self4,
      send_cold := { self4.incarnation.send_cold with
        rxt := self.incarnation.send.una } } }

/-- The congestion-control loss step on `dataFlight`: Reno lowers `ssthresh`
with `loss_threshold`, while Cubic updates congestion and `cc.cubic` with
`cubic_on_loss`, `W_max` and `cwnd_prior` once in a window of data
(`cutOnce`). -/
inductive EnterSackRecoveryCc (self : conn.Conn B E) (dataFlight : U64) :
    congestion.Congestion → conn.Cc → Prop
  | reno {thresh : U64}
      (alg : self.settings.algorithm = congestion.Algorithm.Reno)
      (threshOk : congestion.loss_threshold dataFlight self.incarnation.congestion.mss = ok thresh) :
      EnterSackRecoveryCc self dataFlight
        { self.incarnation.congestion with ssthresh := thresh } self.incarnation.cc
  | cubic {c : congestion.Congestion} {cb : congestion.Cubic}
      (alg : self.settings.algorithm = congestion.Algorithm.Cubic)
      (lossOk : congestion.cubic_on_loss self.incarnation.congestion
        self.incarnation.cc.cubic dataFlight = ok (c, cb)) :
      EnterSackRecoveryCc self dataFlight c
        { cubic := Congestion.cutOnce self.incarnation.cc.cubic cb self.incarnation.congestion.cwnd
            (decide (self.incarnation.send.una < self.incarnation.ecn.reduced_until)) }

/-- What a run of `arrive.Conn.enter_sack_recovery` produces. -/
inductive EnterSackRecoveryRun (self : conn.Conn B E) (eceBlock advancingAck newSack : Bool) :
    conn.Conn B E → Prop
  /-- Already in Fast or Timeout recovery: kept. -/
  | inRecovery
      (notNone : self.incarnation.congestion.recovery ≠ congestion.Recovery.None) :
      EnterSackRecoveryRun self eceBlock advancingAck newSack self
  /-- `una - 1` is still below `recover`: returns `self1` after optional `sack_dups` update. -/
  | beforeRecover {unaPrev : U64} {self1 : conn.Conn B E}
      (recNone : self.incarnation.congestion.recovery = congestion.Recovery.None)
      (dupStep : EnterSackDupStep iR iM eR eM self newSack self1)
      (unaPrevOk : seq.sub0 self.incarnation.send.una 1#u64 = ok unaPrev)
      (below : unaPrev < self.incarnation.congestion.recover) :
      EnterSackRecoveryRun self eceBlock advancingAck newSack self1
  /-- Nothing is in flight (`send.max ≤ send.una`): kept. -/
  | noFlight {unaPrev : U64}
      (recNone : self.incarnation.congestion.recovery = congestion.Recovery.None)
      (unaPrevOk : seq.sub0 self.incarnation.send.una 1#u64 = ok unaPrev)
      (pastRecover : self.incarnation.congestion.recover ≤ unaPrev)
      (emptyFlight : self.incarnation.send.max ≤ self.incarnation.send.una) :
      EnterSackRecoveryRun self eceBlock advancingAck newSack self
  /-- Fewer than three SACK dup ACKs and SACK lost edge does not pass `send.una`: returns `self1`. -/
  | noLostEdge {unaPrev edge : U64} {self1 : conn.Conn B E}
      (recNone : self.incarnation.congestion.recovery = congestion.Recovery.None)
      (dupStep : EnterSackDupStep iR iM eR eM self newSack self1)
      (unaPrevOk : seq.sub0 self.incarnation.send.una 1#u64 = ok unaPrev)
      (pastRecover : self.incarnation.congestion.recover ≤ unaPrev)
      (inFlight : self.incarnation.send.una < self.incarnation.send.max)
      (edgeOk : assemble.Runs.lost_edge eR eM self1.sacked self.incarnation.congestion.mss = ok edge)
      (lt3 : self1.incarnation.send_cold.sack_dups < 3#u8)
      (noLost : edge ≤ self.incarnation.send.una) :
      EnterSackRecoveryRun self eceBlock advancingAck newSack self1
  /-- Entered Fast SACK recovery. -/
  | entered {unaPrev edge flight dataFlight maxPrev : U64}
      {c : congestion.Congestion} {cc : conn.Cc}
      {self1 self2 self4 self5 out : conn.Conn B E}
      (recNone : self.incarnation.congestion.recovery = congestion.Recovery.None)
      (dupStep : EnterSackDupStep iR iM eR eM self newSack self1)
      (unaPrevOk : seq.sub0 self.incarnation.send.una 1#u64 = ok unaPrev)
      (pastRecover : self.incarnation.congestion.recover ≤ unaPrev)
      (inFlight : self.incarnation.send.una < self.incarnation.send.max)
      (edgeOk : assemble.Runs.lost_edge eR eM self1.sacked self.incarnation.congestion.mss = ok edge)
      (triggered : 3#u8 ≤ self1.incarnation.send_cold.sack_dups ∨ self.incarnation.send.una < edge)
      (flightOk : congestion.flight self.incarnation.send.una self.incarnation.send.max = ok flight)
      (dataFlightOk : seq.sub0 flight self1.incarnation.send_cold.limited_sent = ok dataFlight)
      (ccStep : EnterSackRecoveryCc self1 dataFlight c cc)
      (capOk : arrive.Conn.cap_successive_loss iR iM eR eM
        (enterSackPreCap self1 eceBlock advancingAck c cc)
        self.incarnation.send.una self.incarnation.congestion.cwnd
        self.incarnation.congestion.ssthresh = ok self2)
      (clearOk : conn.Conn.clear_limited_transmit iR iM eR eM
        (enterSackCapCwnd self1 self2 eceBlock) = ok self4)
      (maxPrevOk : seq.sub0 self.incarnation.send.max 1#u64 = ok maxPrev)
      (budgetOk : arrive.Conn.init_recovery_budget iR iM eR eM
        (enterSackPreBudget self4 flight maxPrev)
        flight self.incarnation.send.una self.incarnation.send.max = ok self5)
      (refreshOk : conn.Conn.refresh_cold_mask iR iM eR eM
        (enterSackPreRefresh self self5) = ok out) :
      EnterSackRecoveryRun self eceBlock advancingAck newSack out

private theorem enterSackExit_step (self : conn.Conn B E) (advancingAck : Bool) :
    (if advancingAck then
      ok (some ({ cwnd := self.incarnation.congestion.cwnd,
                   ssthresh := self.incarnation.congestion.ssthresh,
                   mss := self.incarnation.congestion.mss } : conn.RecoveryExit))
    else ok self.recovery_exit) = ok (enterSackExit self advancingAck) := by
  unfold enterSackExit
  split <;> rfl

private theorem enterSackCapSsthresh_step (self : conn.Conn B E) (eceBlock : Bool)
    (c : congestion.Congestion) :
    (if eceBlock then
      (do
        let i2 ← seq.min64 c.ssthresh self.incarnation.congestion.ssthresh
        ok { c with ssthresh := i2 })
    else ok c) = ok (enterSackCapSsthresh self eceBlock c) := by
  unfold enterSackCapSsthresh
  cases eceBlock <;> simp only [min64_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem enterSackCapCwnd_step (self self1 : conn.Conn B E) (eceBlock : Bool) :
    (if eceBlock then
      (do
        let i2 ← seq.min64 self1.incarnation.congestion.cwnd self.incarnation.congestion.cwnd
        ok { self1 with incarnation := { self1.incarnation with
          congestion := { self1.incarnation.congestion with cwnd := i2 } } })
    else ok self1) = ok (enterSackCapCwnd self self1 eceBlock) := by
  unfold enterSackCapCwnd
  cases eceBlock <;> simp only [min64_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem enterSackEcn_step (self self4 : conn.Conn B E) :
    (do
      let (e, b1) ←
        match self4.incarnation.agreed.ecn with
        | conn.Ecn.Off => ok (conn.Ecn.Off, false)
        | conn.Ecn.On => ok (conn.Ecn.On, true)
      let es ←
        if b1 then
          ok { self4.incarnation.ecn with
            cwr_owed := true, reduced_until := self.incarnation.send.max }
        else ok self4.incarnation.ecn
      conn.Conn.refresh_cold_mask iR iM eR eM
        { self4 with incarnation := { self4.incarnation with
          resend := conn.Resend.First,
          agreed := { self4.incarnation.agreed with ecn := e },
          ecn := es,
          send_cold := { self4.incarnation.send_cold with
            rxt := self.incarnation.send.una } } }) =
    conn.Conn.refresh_cold_mask iR iM eR eM (enterSackPreRefresh self self4) := by
  unfold enterSackPreRefresh enterSackEcnState
  cases he : self4.incarnation.agreed.ecn with
  | Off =>
    have ha : { self4.incarnation.agreed with ecn := conn.Ecn.Off } =
        self4.incarnation.agreed := by
      rw [← he]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ha]
  | On =>
    have ha : { self4.incarnation.agreed with ecn := conn.Ecn.On } =
        self4.incarnation.agreed := by
      rw [← he]
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, ha]

private theorem dupStep_iff {self self1 : conn.Conn B E} {newSack : Bool}
    (hrec : self.incarnation.congestion.recovery = congestion.Recovery.None) :
    (if ((true && (self.incarnation.send.una > self.incarnation.send.iss)) &&
        (self.incarnation.send.una < self.incarnation.send.max)) && newSack
      then do
        let i ←
          if self.incarnation.send_cold.sack_dups < 3#u8
          then self.incarnation.send_cold.sack_dups + 1#u8
          else ok self.incarnation.send_cold.sack_dups
        conn.Conn.refresh_cold_mask iR iM eR eM (enterSackDupRow self i)
      else ok self) = ok self1 ↔
      EnterSackDupStep iR iM eR eM self newSack self1 := by
  constructor
  · intro h
    by_cases hcond : (((true && (self.incarnation.send.una > self.incarnation.send.iss)) &&
        (self.incarnation.send.una < self.incarnation.send.max)) && newSack) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] at hcond
      obtain ⟨⟨hsyn, hflt⟩, hns⟩ := hcond
      by_cases hlt3 : self.incarnation.send_cold.sack_dups < 3#u8
      · simp only [hlt3, ↓reduceIte] at h
        obtain ⟨nextDups, hadd, href⟩ := bind_ok_inv h
        exact .bump_inc hrec hsyn hflt hns hlt3 hadd href
      · simp only [hlt3, ↓reduceIte, bind_ok] at h
        exact .bump_cap hrec hsyn hflt hns (Nat.le_of_not_lt hlt3) h
    · have hcondF : (((true && (self.incarnation.send.una > self.incarnation.send.iss)) &&
          (self.incarnation.send.una < self.incarnation.send.max)) && newSack) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      have hno : self.incarnation.congestion.recovery ≠ congestion.Recovery.None ∨
          self.incarnation.send.una ≤ self.incarnation.send.iss ∨
          self.incarnation.send.max ≤ self.incarnation.send.una ∨
          newSack = false := by
        cases newSack
        · exact Or.inr (Or.inr (Or.inr rfl))
        · by_cases hsyn : self.incarnation.send.iss < self.incarnation.send.una
          · by_cases hflt : self.incarnation.send.una < self.incarnation.send.max
            · exfalso
              apply hcond
              simp only [Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
              exact ⟨hsyn, hflt⟩
            · exact Or.inr (Or.inr (Or.inl (Nat.le_of_not_lt hflt)))
          · exact Or.inr (Or.inl (Nat.le_of_not_lt hsyn))
      exact .keep hno
  · intro h
    cases h with
    | bump_inc _ hsyn hflt hns hlt3 hadd href =>
      have hcond : (((true && (self.incarnation.send.una > self.incarnation.send.iss)) &&
          (self.incarnation.send.una < self.incarnation.send.max)) && newSack) = true := by
        simp only [hns, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact ⟨hsyn, hflt⟩
      simp only [hcond, ↓reduceIte, hlt3, hadd, bind_ok, href]
    | bump_cap _ hsyn hflt hns hge3 href =>
      have hcond : (((true && (self.incarnation.send.una > self.incarnation.send.iss)) &&
          (self.incarnation.send.una < self.incarnation.send.max)) && newSack) = true := by
        simp only [hns, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact ⟨hsyn, hflt⟩
      have hnotlt : ¬ (self.incarnation.send_cold.sack_dups < 3#u8) := Nat.not_lt_of_le hge3
      simp only [hcond, ↓reduceIte, hnotlt, bind_ok, href]
    | keep hno =>
      have hcondF : (((true && (self.incarnation.send.una > self.incarnation.send.iss)) &&
          (self.incarnation.send.una < self.incarnation.send.max)) && newSack) = false := by
        rcases hno with hne | hle1 | hle2 | hns
        · exact absurd hrec hne
        · simp [Nat.not_lt_of_le hle1]
        · simp [Nat.not_lt_of_le hle2]
        · simp [hns]
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte]

theorem enter_sack_recovery_to_run {self out : conn.Conn B E}
    {eceBlock advancingAck newSack : Bool}
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM self eceBlock advancingAck newSack = ok out) :
    EnterSackRecoveryRun iR iM eR eM self eceBlock advancingAck newSack out := by
  unfold arrive.Conn.enter_sack_recovery at h
  cases hrec : self.incarnation.congestion.recovery with
  | Fast =>
    simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h
    exact .inRecovery (by simp [hrec])
  | Timeout =>
    simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h
    exact .inRecovery (by simp [hrec])
  | None =>
    simp only [hrec, bind_ok, uncurry_apply_pair] at h
    obtain ⟨self1, hdup, h⟩ := bind_ok_inv h
    have dupStep : EnterSackDupStep iR iM eR eM self newSack self1 :=
      (dupStep_iff iR iM eR eM hrec).mp hdup
    obtain ⟨dups, mask, hshape⟩ := dupStep.exists_shape
    have hcong1 : self1.incarnation.congestion = self.incarnation.congestion := by rw [hshape]
    have hsend1 : self1.incarnation.send = self.incarnation.send := by rw [hshape]
    simp only [↓reduceIte] at h
    obtain ⟨unaPrev, unaPrevOk, h⟩ := bind_ok_inv h
    by_cases hbelow : unaPrev < self.incarnation.congestion.recover
    · simp only [hbelow, ↓reduceIte] at h
      cases ok_inj h
      exact .beforeRecover hrec dupStep unaPrevOk hbelow
    · simp only [hbelow, ↓reduceIte] at h
      have hpast : self.incarnation.congestion.recover ≤ unaPrev := Nat.le_of_not_lt hbelow
      by_cases hempty : self.incarnation.send.una >= self.incarnation.send.max
      · simp only [hempty, ↓reduceIte] at h
        have hself1 : self1 = self := by
          cases dupStep with
          | bump_inc _ _ hflt _ _ _ _ => exact absurd hempty (Nat.not_le_of_gt hflt)
          | bump_cap _ _ hflt _ _ _ => exact absurd hempty (Nat.not_le_of_gt hflt)
          | keep _ => rfl
        rw [hself1] at h
        cases ok_inj h
        exact .noFlight hrec unaPrevOk hpast hempty
      · simp only [hempty, ↓reduceIte] at h
        have hinFlight : self.incarnation.send.una < self.incarnation.send.max :=
          Nat.lt_of_not_le hempty
        obtain ⟨edge, edgeOk, h⟩ := bind_ok_inv h
        by_cases hnoTrig : ((self1.incarnation.send_cold.sack_dups < 3#u8) &&
            (edge <= self.incarnation.send.una)) = true
        · simp only [hnoTrig, ↓reduceIte] at h
          cases ok_inj h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hnoTrig
          exact .noLostEdge hrec dupStep unaPrevOk hpast hinFlight edgeOk hnoTrig.1 hnoTrig.2
        · have hnoTrigF : ((self1.incarnation.send_cold.sack_dups < 3#u8) &&
              (edge <= self.incarnation.send.una)) = false := Bool.eq_false_iff.mpr hnoTrig
          simp only [hnoTrigF, Bool.false_eq_true, ↓reduceIte] at h
          have htrig : 3#u8 ≤ self1.incarnation.send_cold.sack_dups ∨
              self.incarnation.send.una < edge := by
            by_cases hlt3 : self1.incarnation.send_cold.sack_dups < 3#u8
            · right
              by_contra hle
              apply hnoTrig
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hlt3, Nat.le_of_not_lt hle⟩
            · exact Or.inl (Nat.le_of_not_lt hlt3)
          have hexit :
              (if advancingAck then
                ok (some ({ cwnd := self.incarnation.congestion.cwnd,
                             ssthresh := self.incarnation.congestion.ssthresh,
                             mss := self.incarnation.congestion.mss } : conn.RecoveryExit))
              else ok self1.recovery_exit) = ok (enterSackExit self1 advancingAck) := by
            rw [← hcong1]
            exact enterSackExit_step self1 advancingAck
          rw [hexit, bind_ok] at h
          obtain ⟨flight, flightOk, h⟩ := bind_ok_inv h
          obtain ⟨dataFlight, dataFlightOk, h⟩ := bind_ok_inv h
          obtain ⟨c, cc, hcc, h⟩ := bind_pair_ok_inv h
          have ccStep : EnterSackRecoveryCc self1 dataFlight c cc := by
            cases halg : self1.settings.algorithm with
            | Reno =>
              simp only [halg] at hcc
              obtain ⟨thresh, threshOk, hcc⟩ := bind_ok_inv hcc
              obtain ⟨rfl, rfl⟩ := ok_pair_inj hcc
              rw [← hcong1] at threshOk
              exact .reno halg threshOk
            | Cubic =>
              have hcong :
                  { self.incarnation.congestion with recovery := congestion.Recovery.None } =
                    self1.incarnation.congestion := by
                rw [hcong1, ← hrec]
              simp only [halg, hcong] at hcc
              obtain ⟨c', cb, lossOk, hcc⟩ := bind_pair_ok_inv hcc
              rw [Congestion.cut_once_eq, bind_ok, ← hcong1, ← hsend1] at hcc
              obtain ⟨rfl, rfl⟩ := ok_pair_inj hcc
              exact .cubic halg lossOk
          have hcapSs :
              (if eceBlock then
                (do
                  let i2 ← seq.min64 c.ssthresh self.incarnation.congestion.ssthresh
                  ok { c with ssthresh := i2 })
              else ok c) = ok (enterSackCapSsthresh self1 eceBlock c) := by
            rw [← hcong1]
            exact enterSackCapSsthresh_step self1 eceBlock c
          rw [hcapSs, bind_ok] at h
          obtain ⟨self2, capOk, h⟩ := bind_ok_inv h
          have hcapCwnd :
              (if eceBlock then
                (do
                  let i2 ← seq.min64 self2.incarnation.congestion.cwnd self.incarnation.congestion.cwnd
                  ok { self2 with incarnation := { self2.incarnation with
                    congestion := { self2.incarnation.congestion with cwnd := i2 } } })
              else ok self2) = ok (enterSackCapCwnd self1 self2 eceBlock) := by
            rw [← hcong1]
            exact enterSackCapCwnd_step self1 self2 eceBlock
          rw [hcapCwnd, bind_ok] at h
          obtain ⟨self4, clearOk, h⟩ := bind_ok_inv h
          obtain ⟨maxPrev, maxPrevOk, h⟩ := bind_ok_inv h
          obtain ⟨self5, budgetOk, h⟩ := bind_ok_inv h
          have refreshOk := (enterSackEcn_step iR iM eR eM self self5).symm.trans h
          exact .entered hrec dupStep unaPrevOk hpast hinFlight edgeOk htrig flightOk dataFlightOk
            ccStep capOk clearOk maxPrevOk budgetOk refreshOk

theorem enter_sack_recovery_of_run {self res : conn.Conn B E}
    {eceBlock advancingAck newSack : Bool}
    (h : EnterSackRecoveryRun iR iM eR eM self eceBlock advancingAck newSack res) :
    arrive.Conn.enter_sack_recovery iR iM eR eM self eceBlock advancingAck newSack = ok res := by
  unfold arrive.Conn.enter_sack_recovery
  match h with
  | .inRecovery (notNone := notNone) =>
    cases hrec : self.incarnation.congestion.recovery with
    | None => exact absurd hrec notNone
    | Fast => simp
    | Timeout => simp
  | .beforeRecover (unaPrev := unaPrev) (self1 := self1) (recNone := recNone)
      (dupStep := dupStep) (unaPrevOk := unaPrevOk) (below := below) =>
    have hdup := (dupStep_iff iR iM eR eM recNone).mpr dupStep
    dsimp only [enterSackDupRow] at hdup
    simp only [recNone, bind_ok, uncurry_apply_pair]
    rw [hdup, bind_ok]
    simp only [bind_ok, ↓reduceIte, unaPrevOk, below]
  | .noFlight (unaPrev := unaPrev) (recNone := recNone) (unaPrevOk := unaPrevOk)
      (pastRecover := pastRecover) (emptyFlight := emptyFlight) =>
    have notBelow : ¬ unaPrev < self.incarnation.congestion.recover :=
      Nat.not_lt_of_le pastRecover
    have geUna : self.incarnation.send.una >= self.incarnation.send.max := emptyFlight
    have hdup := (dupStep_iff iR iM eR eM (newSack := newSack) recNone).mpr
      (EnterSackDupStep.keep (iR := iR) (iM := iM) (eR := eR) (eM := eM) (newSack := newSack)
        (Or.inr (Or.inr (Or.inl emptyFlight))))
    dsimp only [enterSackDupRow] at hdup
    simp only [recNone, bind_ok, uncurry_apply_pair]
    rw [hdup, bind_ok]
    simp only [bind_ok, ↓reduceIte, unaPrevOk, notBelow, geUna]
  | .noLostEdge (unaPrev := unaPrev) (edge := edge) (self1 := self1) (recNone := recNone)
      (dupStep := dupStep) (unaPrevOk := unaPrevOk) (pastRecover := pastRecover)
      (inFlight := inFlight) (edgeOk := edgeOk) (lt3 := lt3) (noLost := noLost) =>
    have notBelow : ¬ unaPrev < self.incarnation.congestion.recover :=
      Nat.not_lt_of_le pastRecover
    have notEmpty : ¬ self.incarnation.send.una >= self.incarnation.send.max :=
      Nat.not_le_of_gt inFlight
    have hdup := (dupStep_iff iR iM eR eM recNone).mpr dupStep
    dsimp only [enterSackDupRow] at hdup
    have hnoTrig : ((self1.incarnation.send_cold.sack_dups < 3#u8) &&
        (edge <= self.incarnation.send.una)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨lt3, noLost⟩
    simp only [recNone, bind_ok, uncurry_apply_pair]
    rw [hdup, bind_ok]
    simp only [bind_ok, ↓reduceIte, unaPrevOk, notBelow, notEmpty, edgeOk, hnoTrig]
  | .entered (unaPrev := unaPrev) (edge := edge) (flight := flight)
      (maxPrev := maxPrev) (c := c) (cc := cc) (self1 := self1) (self2 := self2)
      (self4 := self4) (self5 := self5) (recNone := recNone) (dupStep := dupStep)
      (unaPrevOk := unaPrevOk) (pastRecover := pastRecover) (inFlight := inFlight)
      (edgeOk := edgeOk) (triggered := triggered) (flightOk := flightOk)
      (dataFlightOk := dataFlightOk) (ccStep := ccStep) (capOk := capOk) (clearOk := clearOk)
      (maxPrevOk := maxPrevOk) (budgetOk := budgetOk) (refreshOk := refreshOk) =>
    obtain ⟨dups, mask, hshape⟩ := dupStep.exists_shape
    have hcong1 : self1.incarnation.congestion = self.incarnation.congestion := by rw [hshape]
    have hsend1 : self1.incarnation.send = self.incarnation.send := by rw [hshape]
    have notBelow : ¬ unaPrev < self.incarnation.congestion.recover :=
      Nat.not_lt_of_le pastRecover
    have notEmpty : ¬ self.incarnation.send.una >= self.incarnation.send.max :=
      Nat.not_le_of_gt inFlight
    have hnoTrigF : ((self1.incarnation.send_cold.sack_dups < 3#u8) &&
        (edge <= self.incarnation.send.una)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      rcases triggered with hge3 | hgt
      · exact Or.inl (Nat.not_lt_of_le hge3)
      · exact Or.inr (Nat.not_le_of_gt hgt)
    have hdup := (dupStep_iff iR iM eR eM recNone).mpr dupStep
    have hexit :
        (if advancingAck then
          ok (some ({ cwnd := self.incarnation.congestion.cwnd,
                       ssthresh := self.incarnation.congestion.ssthresh,
                       mss := self.incarnation.congestion.mss } : conn.RecoveryExit))
        else ok self1.recovery_exit) = ok (enterSackExit self1 advancingAck) := by
      rw [← hcong1]
      exact enterSackExit_step self1 advancingAck
    have capOk' :
        arrive.Conn.cap_successive_loss iR iM eR eM
          { self1 with
            incarnation :=
              { self1.incarnation with
                congestion :=
                  { enterSackCapSsthresh self1 eceBlock c with
                    cwnd := (enterSackCapSsthresh self1 eceBlock c).ssthresh },
                cc := cc },
            recovery_exit := enterSackExit self1 advancingAck }
          self.incarnation.send.una self.incarnation.congestion.cwnd
          self.incarnation.congestion.ssthresh = ok self2 := capOk
    have budgetOk' :
        arrive.Conn.init_recovery_budget iR iM eR eM
          { self4 with
            incarnation :=
              { self4.incarnation with
                congestion :=
                  { self4.incarnation.congestion with
                    recovery := congestion.Recovery.Fast,
                    recover := maxPrev },
                send_cold :=
                  { self4.incarnation.send_cold with
                    loss_flight := flight, sack_resent := 0#u64, sack_dups := 0#u8 } } }
          flight self.incarnation.send.una self.incarnation.send.max = ok self5 := budgetOk
    have hcapCwnd :
        (if eceBlock then
          (do
            let i2 ← seq.min64 self2.incarnation.congestion.cwnd self.incarnation.congestion.cwnd
            ok { self2 with incarnation := { self2.incarnation with
              congestion := { self2.incarnation.congestion with cwnd := i2 } } })
        else ok self2) = ok (enterSackCapCwnd self1 self2 eceBlock) := by
      rw [← hcong1]
      exact enterSackCapCwnd_step self1 self2 eceBlock
    dsimp only [enterSackDupRow] at hdup
    simp only [recNone, bind_ok, uncurry_apply_pair]
    rw [hdup, bind_ok]
    simp only [bind_ok, ↓reduceIte, unaPrevOk, notBelow, notEmpty, edgeOk, hnoTrigF,
      Bool.false_eq_true, hexit, flightOk, dataFlightOk]
    cases ccStep with
    | @reno thresh alg threshOk =>
      rw [hcong1] at threshOk
      simp only [alg, threshOk, bind_ok, uncurry_apply_pair]
      have hcapSs :
          (if eceBlock then
            (do
              let i2 ← seq.min64 thresh self.incarnation.congestion.ssthresh
              ok { self1.incarnation.congestion with ssthresh := i2 })
          else ok { self1.incarnation.congestion with ssthresh := thresh }) =
          ok (enterSackCapSsthresh self1 eceBlock { self1.incarnation.congestion with ssthresh := thresh }) := by
        rw [← hcong1]
        exact enterSackCapSsthresh_step self1 eceBlock { self1.incarnation.congestion with ssthresh := thresh }
      rw [hcapSs, bind_ok, capOk', bind_ok, hcapCwnd, bind_ok, clearOk, bind_ok, maxPrevOk, bind_ok,
        budgetOk', bind_ok]
      exact (enterSackEcn_step iR iM eR eM self self5).trans refreshOk
    | @cubic _ cb alg lossOk =>
      have hcong : { self.incarnation.congestion with recovery := congestion.Recovery.None } =
          self1.incarnation.congestion := by
        rw [hcong1, ← recNone]
      have cutRun : congestion.cut_once self1.incarnation.cc.cubic cb
          self.incarnation.congestion.cwnd
          (self.incarnation.send.una < self1.incarnation.ecn.reduced_until) =
          ok (Congestion.cutOnce self1.incarnation.cc.cubic cb self1.incarnation.congestion.cwnd
            (decide (self1.incarnation.send.una < self1.incarnation.ecn.reduced_until))) := by
        rw [Congestion.cut_once_eq, hcong1, hsend1]
      simp only [alg, hcong, lossOk, cutRun, bind_ok, uncurry_apply_pair]
      have hcapSs :
          (if eceBlock then
            (do
              let i2 ← seq.min64 c.ssthresh self.incarnation.congestion.ssthresh
              ok { c with ssthresh := i2 })
          else ok c) = ok (enterSackCapSsthresh self1 eceBlock c) := by
        rw [← hcong1]
        exact enterSackCapSsthresh_step self1 eceBlock c
      rw [hcapSs, bind_ok, capOk', bind_ok, hcapCwnd, bind_ok, clearOk, bind_ok, maxPrevOk, bind_ok,
        budgetOk', bind_ok]
      exact (enterSackEcn_step iR iM eR eM self self5).trans refreshOk

/-- The effect lemma of `Conn::enter_sack_recovery`. -/
theorem enter_sack_recovery_effect (self : conn.Conn B E) (eceBlock advancingAck newSack : Bool)
    (out : conn.Conn B E) :
    arrive.Conn.enter_sack_recovery iR iM eR eM self eceBlock advancingAck newSack = ok out ↔
      EnterSackRecoveryRun iR iM eR eM self eceBlock advancingAck newSack out :=
  ⟨enter_sack_recovery_to_run iR iM eR eM, enter_sack_recovery_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.enter_sack_recovery` produces the same connection. -/
theorem EnterSackRecoveryRun.det {self : conn.Conn B E} {eceBlock advancingAck newSack : Bool}
    {r1 r2 : conn.Conn B E}
    (h1 : EnterSackRecoveryRun iR iM eR eM self eceBlock advancingAck newSack r1)
    (h2 : EnterSackRecoveryRun iR iM eR eM self eceBlock advancingAck newSack r2) : r1 = r2 :=
  ok_inj ((enter_sack_recovery_of_run iR iM eR eM h1).symm.trans
    (enter_sack_recovery_of_run iR iM eR eM h2))

end TcpEffect

import FictionetLayerTcp
import Library
import TcpLayer.Effect.Seq.Min64

/-! # `Conn::enter_sack_recovery`, the one place proofs read it

`enter_sack_recovery` enters SACK fast recovery when the connection is not
already in recovery, `send.una - 1` has reached `recover`, data is in flight
(`send.una < send.max`), and `Runs::lost_edge` finds lost data past
`send.una`:

- `inRecovery`: already in Fast or Timeout recovery -> `self`.
- `beforeRecover`: `sub0 send.una 1 < recover` -> `self`.
- `noFlight`: `send.max ≤ send.una` -> `self`.
- `noLostEdge`: `lost_edge ≤ send.una` -> `self`.
- `entered`: saves `recovery_exit` when `advancingAck` is set, computes
  `flight` and `data_flight`, runs the Reno or Cubic loss update, optionally
  caps `ssthresh` (and later `cwnd`) for an ECE-only reduction, calls
  `cap_successive_loss`, `clear_limited_transmit`, `init_recovery_budget`,
  records ECN CWR when ECN is agreed, sets `resend := First` and
  `rxt := send.una`, and refreshes the cold mask.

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
`recover := maxPrev`, `loss_flight := flight`, and `sack_resent := 0`. -/
def enterSackPreBudget (self3 : conn.Conn B E) (flight maxPrev : U64) : conn.Conn B E :=
  { self3 with
    incarnation := { self3.incarnation with
      congestion := { self3.incarnation.congestion with
        recovery := congestion.Recovery.Fast,
        recover := maxPrev },
      send_cold := { self3.incarnation.send_cold with
        loss_flight := flight,
        sack_resent := 0#u64 } } }

/-- The ECN state before refreshing the cold mask: `cwr_owed` and
`reduced_until := send.max` when ECN is agreed. -/
def enterSackEcnState (self self4 : conn.Conn B E) : conn.EcnState :=
  match self4.incarnation.agreed.ecn with
  | .Off => self4.incarnation.ecn
  | .On => { self4.incarnation.ecn with
      cwr_owed := true,
      reduced_until := self.incarnation.send.max }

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
`cubic_on_loss`. -/
inductive EnterSackRecoveryCc (self : conn.Conn B E) (dataFlight : U64) :
    congestion.Congestion → conn.Cc → Prop
  /-- Reno: `ssthresh` becomes `loss_threshold dataFlight mss`. -/
  | reno {thresh : U64}
      (alg : self.settings.algorithm = congestion.Algorithm.Reno)
      (threshOk : congestion.loss_threshold dataFlight self.incarnation.congestion.mss = ok thresh) :
      EnterSackRecoveryCc self dataFlight
        { self.incarnation.congestion with ssthresh := thresh } self.incarnation.cc
  /-- Cubic: `cubic_on_loss` updates congestion and `cc.cubic`. -/
  | cubic {c : congestion.Congestion} {cb : congestion.Cubic}
      (alg : self.settings.algorithm = congestion.Algorithm.Cubic)
      (lossOk : congestion.cubic_on_loss self.incarnation.congestion
        self.incarnation.cc.cubic dataFlight = ok (c, cb)) :
      EnterSackRecoveryCc self dataFlight c { cubic := cb }

/-- Every run of the congestion-control loss step yields the same state. -/
theorem EnterSackRecoveryCc.det {self : conn.Conn B E} {dataFlight : U64}
    {c1 c2 : congestion.Congestion} {cc1 cc2 : conn.Cc}
    (h1 : EnterSackRecoveryCc self dataFlight c1 cc1)
    (h2 : EnterSackRecoveryCc self dataFlight c2 cc2) :
    c1 = c2 ∧ cc1 = cc2 := by
  match h1, h2 with
  | .reno (threshOk := ht1) .., .reno (threshOk := ht2) .. =>
    cases ok_inj (ht1.symm.trans ht2)
    exact ⟨rfl, rfl⟩
  | .reno (alg := ha1) .., .cubic (alg := ha2) .. =>
    cases (ha1.symm.trans ha2)
  | .cubic (alg := ha1) .., .reno (alg := ha2) .. =>
    cases (ha1.symm.trans ha2)
  | .cubic (lossOk := hl1) .., .cubic (lossOk := hl2) .. =>
    obtain ⟨rfl, rfl⟩ := ok_pair_inj (hl1.symm.trans hl2)
    exact ⟨rfl, rfl⟩

/-- What a run of `arrive.Conn.enter_sack_recovery` produces. -/
inductive EnterSackRecoveryRun (self : conn.Conn B E) (eceBlock advancingAck : Bool) :
    conn.Conn B E → Prop
  /-- Already in Fast or Timeout recovery: kept. -/
  | inRecovery (notNone : self.incarnation.congestion.recovery ≠ congestion.Recovery.None) :
      EnterSackRecoveryRun self eceBlock advancingAck self
  /-- `una - 1` is still below `recover`: kept. -/
  | beforeRecover {unaPrev : U64}
      (recNone : self.incarnation.congestion.recovery = congestion.Recovery.None)
      (unaPrevOk : seq.sub0 self.incarnation.send.una 1#u64 = ok unaPrev)
      (below : unaPrev < self.incarnation.congestion.recover) :
      EnterSackRecoveryRun self eceBlock advancingAck self
  /-- Nothing is in flight (`send.max ≤ send.una`): kept. -/
  | noFlight {unaPrev : U64}
      (recNone : self.incarnation.congestion.recovery = congestion.Recovery.None)
      (unaPrevOk : seq.sub0 self.incarnation.send.una 1#u64 = ok unaPrev)
      (pastRecover : self.incarnation.congestion.recover ≤ unaPrev)
      (emptyFlight : self.incarnation.send.max ≤ self.incarnation.send.una) :
      EnterSackRecoveryRun self eceBlock advancingAck self
  /-- The SACK lost edge does not pass `send.una`: kept. -/
  | noLostEdge {unaPrev edge : U64}
      (recNone : self.incarnation.congestion.recovery = congestion.Recovery.None)
      (unaPrevOk : seq.sub0 self.incarnation.send.una 1#u64 = ok unaPrev)
      (pastRecover : self.incarnation.congestion.recover ≤ unaPrev)
      (inFlight : self.incarnation.send.una < self.incarnation.send.max)
      (edgeOk : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss = ok edge)
      (noLost : edge ≤ self.incarnation.send.una) :
      EnterSackRecoveryRun self eceBlock advancingAck self
  /-- Entered Fast SACK recovery. -/
  | entered {unaPrev edge flight dataFlight maxPrev : U64}
      {c : congestion.Congestion} {cc : conn.Cc} {self1 self3 self4 out : conn.Conn B E}
      (recNone : self.incarnation.congestion.recovery = congestion.Recovery.None)
      (unaPrevOk : seq.sub0 self.incarnation.send.una 1#u64 = ok unaPrev)
      (pastRecover : self.incarnation.congestion.recover ≤ unaPrev)
      (inFlight : self.incarnation.send.una < self.incarnation.send.max)
      (edgeOk : assemble.Runs.lost_edge eR eM self.sacked self.incarnation.congestion.mss = ok edge)
      (hasLost : self.incarnation.send.una < edge)
      (flightOk : congestion.flight self.incarnation.send.una self.incarnation.send.max = ok flight)
      (dataFlightOk : seq.sub0 flight self.incarnation.send_cold.limited_sent = ok dataFlight)
      (ccStep : EnterSackRecoveryCc self dataFlight c cc)
      (capOk : arrive.Conn.cap_successive_loss iR iM eR eM
        (enterSackPreCap self eceBlock advancingAck c cc)
        self.incarnation.send.una self.incarnation.congestion.cwnd
        self.incarnation.congestion.ssthresh = ok self1)
      (clearOk : conn.Conn.clear_limited_transmit iR iM eR eM
        (enterSackCapCwnd self self1 eceBlock) = ok self3)
      (maxPrevOk : seq.sub0 self.incarnation.send.max 1#u64 = ok maxPrev)
      (budgetOk : arrive.Conn.init_recovery_budget iR iM eR eM
        (enterSackPreBudget self3 flight maxPrev)
        flight self.incarnation.send.una self.incarnation.send.max = ok self4)
      (refreshOk : conn.Conn.refresh_cold_mask iR iM eR eM
        (enterSackPreRefresh self self4) = ok out) :
      EnterSackRecoveryRun self eceBlock advancingAck out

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

theorem enter_sack_recovery_to_run {self out : conn.Conn B E}
    {eceBlock advancingAck : Bool}
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM self eceBlock advancingAck = ok out) :
    EnterSackRecoveryRun iR iM eR eM self eceBlock advancingAck out := by
  unfold arrive.Conn.enter_sack_recovery at h
  cases hrec : self.incarnation.congestion.recovery with
  | Fast =>
    simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h
    exact .inRecovery (by simp [hrec])
  | Timeout =>
    simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    cases ok_inj h
    exact .inRecovery (by simp [hrec])
  | None =>
    simp only [hrec, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨unaPrev, unaPrevOk, h⟩ := bind_ok_inv h
    by_cases hbelow : unaPrev < self.incarnation.congestion.recover
    · simp only [hbelow, ↓reduceIte] at h
      cases ok_inj h
      exact .beforeRecover hrec unaPrevOk hbelow
    · simp only [hbelow, ↓reduceIte] at h
      have hpast : self.incarnation.congestion.recover ≤ unaPrev := Nat.le_of_not_lt hbelow
      by_cases hempty : self.incarnation.send.una >= self.incarnation.send.max
      · simp only [hempty, ↓reduceIte] at h
        cases ok_inj h
        exact .noFlight hrec unaPrevOk hpast hempty
      · simp only [hempty, ↓reduceIte] at h
        have hinFlight : self.incarnation.send.una < self.incarnation.send.max :=
          Nat.lt_of_not_le hempty
        obtain ⟨edge, edgeOk, h⟩ := bind_ok_inv h
        by_cases hnoLost : edge ≤ self.incarnation.send.una
        · simp only [hnoLost, ↓reduceIte] at h
          cases ok_inj h
          exact .noLostEdge hrec unaPrevOk hpast hinFlight edgeOk hnoLost
        · simp only [hnoLost, ↓reduceIte] at h
          have hhasLost : self.incarnation.send.una < edge := Nat.lt_of_not_le hnoLost
          rw [enterSackExit_step self advancingAck, bind_ok] at h
          obtain ⟨flight, flightOk, h⟩ := bind_ok_inv h
          obtain ⟨dataFlight, dataFlightOk, h⟩ := bind_ok_inv h
          obtain ⟨c, cc, hcc, h⟩ := bind_pair_ok_inv h
          have ccStep : EnterSackRecoveryCc self dataFlight c cc := by
            cases halg : self.settings.algorithm with
            | Reno =>
              simp only [halg] at hcc
              obtain ⟨thresh, threshOk, hcc⟩ := bind_ok_inv hcc
              obtain ⟨rfl, rfl⟩ := ok_pair_inj hcc
              rw [← hrec]
              exact .reno halg threshOk
            | Cubic =>
              have hcong :
                  { self.incarnation.congestion with recovery := congestion.Recovery.None } =
                    self.incarnation.congestion := by
                rw [← hrec]
              simp only [halg, hcong] at hcc
              obtain ⟨c', cb, lossOk, hcc⟩ := bind_pair_ok_inv hcc
              obtain ⟨rfl, rfl⟩ := ok_pair_inj hcc
              exact .cubic halg lossOk
          rw [enterSackCapSsthresh_step self eceBlock c, bind_ok] at h
          obtain ⟨self1, capOk, h⟩ := bind_ok_inv h
          rw [enterSackCapCwnd_step self self1 eceBlock, bind_ok] at h
          obtain ⟨self3, clearOk, h⟩ := bind_ok_inv h
          obtain ⟨maxPrev, maxPrevOk, h⟩ := bind_ok_inv h
          obtain ⟨self4, budgetOk, h⟩ := bind_ok_inv h
          have refreshOk := (enterSackEcn_step iR iM eR eM self self4).symm.trans h
          exact .entered hrec unaPrevOk hpast hinFlight edgeOk hhasLost flightOk dataFlightOk
            ccStep capOk clearOk maxPrevOk budgetOk refreshOk

theorem enter_sack_recovery_of_run {self res : conn.Conn B E}
    {eceBlock advancingAck : Bool}
    (run : EnterSackRecoveryRun iR iM eR eM self eceBlock advancingAck res) :
    arrive.Conn.enter_sack_recovery iR iM eR eM self eceBlock advancingAck = ok res := by
  unfold arrive.Conn.enter_sack_recovery
  match run with
  | .inRecovery (notNone := notNone) =>
    cases hrec : self.incarnation.congestion.recovery with
    | None => exact absurd hrec notNone
    | Fast => simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | Timeout => simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | .beforeRecover (recNone := recNone) (unaPrevOk := unaPrevOk) (below := below) .. =>
    simp only [recNone, bind_ok, uncurry_apply_pair, ↓reduceIte, unaPrevOk, below]
  | .noFlight (unaPrev := unaPrev) (recNone := recNone) (unaPrevOk := unaPrevOk)
      (pastRecover := pastRecover) (emptyFlight := emptyFlight) =>
    have notBelow : ¬ unaPrev < self.incarnation.congestion.recover :=
      Nat.not_lt_of_le pastRecover
    have geUna : self.incarnation.send.una >= self.incarnation.send.max := emptyFlight
    simp only [recNone, bind_ok, uncurry_apply_pair, ↓reduceIte, unaPrevOk, notBelow, geUna]
  | .noLostEdge (unaPrev := unaPrev) (recNone := recNone) (unaPrevOk := unaPrevOk)
      (pastRecover := pastRecover) (inFlight := inFlight) (edgeOk := edgeOk)
      (noLost := noLost) .. =>
    have notBelow : ¬ unaPrev < self.incarnation.congestion.recover :=
      Nat.not_lt_of_le pastRecover
    have notEmpty : ¬ self.incarnation.send.una >= self.incarnation.send.max :=
      Nat.not_le_of_gt inFlight
    simp only [recNone, bind_ok, uncurry_apply_pair, ↓reduceIte, unaPrevOk, notBelow, notEmpty,
      edgeOk, noLost]
  | .entered (unaPrev := unaPrev) (edge := edge) (flight := flight)
      (maxPrev := maxPrev) (c := c) (cc := cc) (self1 := self1) (self3 := self3)
      (self4 := self4) (recNone := recNone) (unaPrevOk := unaPrevOk) (pastRecover := pastRecover)
      (inFlight := inFlight) (edgeOk := edgeOk) (hasLost := hasLost) (flightOk := flightOk)
      (dataFlightOk := dataFlightOk) (ccStep := ccStep) (capOk := capOk) (clearOk := clearOk)
      (maxPrevOk := maxPrevOk) (budgetOk := budgetOk) (refreshOk := refreshOk) .. =>
    have notBelow : ¬ unaPrev < self.incarnation.congestion.recover :=
      Nat.not_lt_of_le pastRecover
    have notEmpty : ¬ self.incarnation.send.una >= self.incarnation.send.max :=
      Nat.not_le_of_gt inFlight
    have notNoLost : ¬ edge ≤ self.incarnation.send.una :=
      Nat.not_le_of_gt hasLost
    have capOk' :
        arrive.Conn.cap_successive_loss iR iM eR eM
          { self with
            incarnation :=
              { self.incarnation with
                congestion :=
                  { enterSackCapSsthresh self eceBlock c with
                    cwnd := (enterSackCapSsthresh self eceBlock c).ssthresh },
                cc := cc },
            recovery_exit := enterSackExit self advancingAck }
          self.incarnation.send.una self.incarnation.congestion.cwnd
          self.incarnation.congestion.ssthresh = ok self1 := capOk
    have budgetOk' :
        arrive.Conn.init_recovery_budget iR iM eR eM
          { self3 with
            incarnation :=
              { self3.incarnation with
                congestion :=
                  { self3.incarnation.congestion with
                    recovery := congestion.Recovery.Fast,
                    recover := maxPrev },
                send_cold :=
                  { self3.incarnation.send_cold with
                    loss_flight := flight, sack_resent := 0#u64 } } }
          flight self.incarnation.send.una self.incarnation.send.max = ok self4 := budgetOk
    simp only [recNone, bind_ok, uncurry_apply_pair, ↓reduceIte, unaPrevOk, notBelow,
      notEmpty, edgeOk, notNoLost, enterSackExit_step, flightOk, dataFlightOk]
    cases ccStep with
    | @reno thresh alg threshOk =>
      rw [← recNone]
      simp only [alg, threshOk, bind_ok, uncurry_apply_pair]
      rw [enterSackCapSsthresh_step self eceBlock
          { self.incarnation.congestion with ssthresh := thresh }, bind_ok, capOk', bind_ok,
        enterSackCapCwnd_step self self1 eceBlock, bind_ok, clearOk, bind_ok, maxPrevOk, bind_ok,
        budgetOk', bind_ok]
      exact (enterSackEcn_step iR iM eR eM self self4).trans refreshOk
    | cubic alg lossOk =>
      have hcong : { self.incarnation.congestion with recovery := congestion.Recovery.None } =
          self.incarnation.congestion := by
        rw [← recNone]
      simp only [alg, hcong, lossOk, bind_ok, uncurry_apply_pair]
      rw [enterSackCapSsthresh_step, bind_ok, capOk', bind_ok,
        enterSackCapCwnd_step self self1 eceBlock, bind_ok, clearOk, bind_ok, maxPrevOk, bind_ok,
        budgetOk', bind_ok]
      exact (enterSackEcn_step iR iM eR eM self self4).trans refreshOk

/-- The effect lemma of `Conn::enter_sack_recovery`. -/
theorem enter_sack_recovery_effect (self : conn.Conn B E) (eceBlock advancingAck : Bool)
    (out : conn.Conn B E) :
    arrive.Conn.enter_sack_recovery iR iM eR eM self eceBlock advancingAck = ok out ↔
      EnterSackRecoveryRun iR iM eR eM self eceBlock advancingAck out :=
  ⟨enter_sack_recovery_to_run iR iM eR eM, enter_sack_recovery_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.enter_sack_recovery` produces the same connection. -/
theorem EnterSackRecoveryRun.det {self : conn.Conn B E} {eceBlock advancingAck : Bool}
    {r1 r2 : conn.Conn B E}
    (h1 : EnterSackRecoveryRun iR iM eR eM self eceBlock advancingAck r1)
    (h2 : EnterSackRecoveryRun iR iM eR eM self eceBlock advancingAck r2) : r1 = r2 :=
  ok_inj ((enter_sack_recovery_of_run iR iM eR eM h1).symm.trans
    (enter_sack_recovery_of_run iR iM eR eM h2))

end TcpEffect

import TcpLayer.Effect.Alive.IdleOn
import FictionetLayerTcp.Groups.output_Conn_backoff_waiting_first
import TcpLayer.Effect.Alive.PutOff
import Library

/-! # `Conn::backoff_waiting_first`, the one place proofs read it

`backoff_waiting_first` backs off the RTT estimator after a timeout on a
deferred first transmission, updates `recover := send.una` and
`ecn.reduced_until`, computes the next retransmit deadline from `rto_ms`,
clears `keep_alive_owed`, and when `idle_on` holds arms idle (firing
`owe_keep_alive` and re-arming idle if `keep_alive_at` is reached).

`backoff_waiting_first_effect` states all three idle-tail outcomes as
`BackoffWaitingFirstRun`. This is the only file that unfolds
`output.Conn.backoff_waiting_first`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A waiting retry covers the transmitted end or the pending SYN. -/
def waitingFirstReducedUntil (send : conn.Sending) (syn : Bool) : U64 :=
  if syn then
    if send.max = send.iss then core.num.U64.saturating_add send.iss 1#u64 else send.max
  else send.max

theorem waiting_first_ecn_read (send : conn.Sending) (syn : Bool) :
    (if syn then
      if send.max = send.iss then ok (core.num.U64.saturating_add send.iss 1#u64)
      else ok send.max
    else ok send.max) = ok (waitingFirstReducedUntil send syn) := by
  cases syn <;> by_cases unsent : send.max = send.iss <;> simp [waitingFirstReducedUntil, unsent]

abbrev backoffReducedUntil (self : conn.Conn B E) (syn : Bool) : U64 :=
  waitingFirstReducedUntil self.incarnation.send syn

/-- The cold mask after a backoff: a half-open row that keeps its idle state
is resent next, so its deferral mark is off. -/
def backoffColdMask (self : conn.Conn B E) : U8 :=
  if rearms self then self.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED
  else self.incarnation.cold_mask

/-- Row passed to `rto_ms` inside `backoff_waiting_first`. -/
abbrev backoffPreRto (self : conn.Conn B E) (syn : Bool) (t : fictionet_core.rtt.Tcp) :
    conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      congestion := { self.incarnation.congestion with recover := self.incarnation.send.una },
      rtt := t,
      ecn := { self.incarnation.ecn with reduced_until := backoffReducedUntil self syn },
      send_cold := { self.incarnation.send_cold with sack_dups := 0#u8 } } }

/-- The row whose idle timer is armed: no keep-alive is owed, `retransmit` is
`now.saturating_add rto` and the deferral mark is `backoffColdMask`. -/
abbrev backoffArmed (self : conn.Conn B E) (now : U64) (syn : Bool)
    (t : fictionet_core.rtt.Tcp) (rto : U64) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      keep_alive_owed := .No,
      cold_mask := backoffColdMask self,
      timers := { self.incarnation.timers with retransmit := core.num.U64.saturating_add now rto },
      congestion := { self.incarnation.congestion with recover := self.incarnation.send.una },
      rtt := t,
      ecn := { self.incarnation.ecn with reduced_until := backoffReducedUntil self syn },
      send_cold := { self.incarnation.send_cold with sack_dups := 0#u8 } } }

/-- What a run of `backoff_waiting_first` answers. -/
inductive BackoffWaitingFirstRun (self : conn.Conn B E) (now : U64) (syn : Bool) :
    conn.Conn B E → Prop
  | idle_off {t : fictionet_core.rtt.Tcp} {rto : U64}
      (expire_ok : fictionet_core.rtt.Tcp.expire self.incarnation.rtt_config
        self.incarnation.rtt syn = ok t)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (backoffPreRto self syn t) = ok rto)
      (idle_false : alive.Conn.idle_on iR iM eR eM (backoffArmed self now syn t rto) = ok false) :
      BackoffWaitingFirstRun self now syn (backoffArmed self now syn t rto)
  | idle_quiet {t : fictionet_core.rtt.Tcp} {rto : U64} {self1 : conn.Conn B E}
      (expire_ok : fictionet_core.rtt.Tcp.expire self.incarnation.rtt_config
        self.incarnation.rtt syn = ok t)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (backoffPreRto self syn t) = ok rto)
      (idle_true : alive.Conn.idle_on iR iM eR eM (backoffArmed self now syn t rto) = ok true)
      (arm1_ok : alive.Conn.arm_idle iR iM eR eM (backoffArmed self now syn t rto) = ok self1)
      (ka_not_due : seq.reached self1.incarnation.keep_alive_at now = ok false) :
      BackoffWaitingFirstRun self now syn self1
  | idle_keep_alive {t : fictionet_core.rtt.Tcp} {rto : U64} {self1 self2 out : conn.Conn B E}
      (expire_ok : fictionet_core.rtt.Tcp.expire self.incarnation.rtt_config
        self.incarnation.rtt syn = ok t)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (backoffPreRto self syn t) = ok rto)
      (idle_true : alive.Conn.idle_on iR iM eR eM (backoffArmed self now syn t rto) = ok true)
      (arm1_ok : alive.Conn.arm_idle iR iM eR eM (backoffArmed self now syn t rto) = ok self1)
      (ka_due : seq.reached self1.incarnation.keep_alive_at now = ok true)
      (ka_ok : alive.Conn.owe_keep_alive iR iM eR eM self1 now = ok self2)
      (arm2_ok : alive.Conn.arm_idle iR iM eR eM self2 = ok out) :
      BackoffWaitingFirstRun self now syn out

/-- `BackoffWaitingFirstRun` is deterministic. -/
theorem BackoffWaitingFirstRun.det {self : conn.Conn B E} {now : U64} {syn : Bool}
    {r1 r2 : conn.Conn B E}
    (h1 : BackoffWaitingFirstRun iR iM eR eM self now syn r1)
    (h2 : BackoffWaitingFirstRun iR iM eR eM self now syn r2) : r1 = r2 := by
  cases h1 with
  | idle_off he1 hr1 hi1 =>
    cases h2 with
    | idle_off he2 hr2 hi2 =>
      rw [he1, Result.ok.injEq] at he2; subst he2
      rw [hr1, Result.ok.injEq] at hr2; subst hr2
      rfl
    | idle_quiet he2 hr2 hi2 _ _ =>
      rw [he1, Result.ok.injEq] at he2; subst he2
      rw [hr1, Result.ok.injEq] at hr2; subst hr2
      rw [hi1, Result.ok.injEq] at hi2; cases hi2
    | idle_keep_alive he2 hr2 hi2 _ _ _ _ =>
      rw [he1, Result.ok.injEq] at he2; subst he2
      rw [hr1, Result.ok.injEq] at hr2; subst hr2
      rw [hi1, Result.ok.injEq] at hi2; cases hi2
  | idle_quiet he1 hr1 hi1 ha1 hk1 =>
    cases h2 with
    | idle_off he2 hr2 hi2 =>
      rw [he1, Result.ok.injEq] at he2; subst he2
      rw [hr1, Result.ok.injEq] at hr2; subst hr2
      rw [hi1, Result.ok.injEq] at hi2; cases hi2
    | idle_quiet he2 hr2 hi2 ha2 _ =>
      rw [he1, Result.ok.injEq] at he2; subst he2
      rw [hr1, Result.ok.injEq] at hr2; subst hr2
      rw [ha1, Result.ok.injEq] at ha2; exact ha2
    | idle_keep_alive he2 hr2 hi2 ha2 hk2 _ _ =>
      rw [he1, Result.ok.injEq] at he2; subst he2
      rw [hr1, Result.ok.injEq] at hr2; subst hr2
      rw [ha1, Result.ok.injEq] at ha2; subst ha2
      rw [hk1, Result.ok.injEq] at hk2; cases hk2
  | idle_keep_alive he1 hr1 hi1 ha1 hk1 hka1 ha2_1 =>
    cases h2 with
    | idle_off he2 hr2 hi2 =>
      rw [he1, Result.ok.injEq] at he2; subst he2
      rw [hr1, Result.ok.injEq] at hr2; subst hr2
      rw [hi1, Result.ok.injEq] at hi2; cases hi2
    | idle_quiet he2 hr2 hi2 ha2 hk2 =>
      rw [he1, Result.ok.injEq] at he2; subst he2
      rw [hr1, Result.ok.injEq] at hr2; subst hr2
      rw [ha1, Result.ok.injEq] at ha2; subst ha2
      rw [hk1, Result.ok.injEq] at hk2; cases hk2
    | idle_keep_alive he2 hr2 hi2 ha2 hk2 hka2 ha2_2 =>
      rw [he1, Result.ok.injEq] at he2; subst he2
      rw [hr1, Result.ok.injEq] at hr2; subst hr2
      rw [ha1, Result.ok.injEq] at ha2; subst ha2
      rw [hka1, Result.ok.injEq] at hka2; subst hka2
      rw [ha2_1, Result.ok.injEq] at ha2_2; exact ha2_2

/-- A half-open row that keeps idle state loses the deferral mark. -/
theorem backoffColdMask_clear {self : conn.Conn B E} (half : halfOpenPassive self = true)
    (on : self.incarnation.idle = .On) : (backoffColdMask self).val &&& conn.COLD_DEFERRED.val = 0 := by
  have again : rearms self = true := by simp [rearms, half, TcpLayerIdleOn.idleOn, on]
  rw [backoffColdMask, again, ite_eq_left rfl]
  exact cold_clear _

/-- A backoff leaves the other bits of the cold mask. -/
theorem backoffColdMask_and (self : conn.Conn B E) (k : U8) (apart : conn.COLD_DEFERRED.bv &&& k.bv = 0#8) :
    (backoffColdMask self).val &&& k.val = self.incarnation.cold_mask.val &&& k.val := by
  unfold backoffColdMask
  split
  · exact cold_clear_and _ k apart
  · rfl

/-- A row that keeps no idle state keeps its cold mask. -/
theorem backoffColdMask_idle_off {self : conn.Conn B E} (off : TcpLayerIdleOn.idleOn self = false) :
    backoffColdMask self = self.incarnation.cold_mask := by
  simp [backoffColdMask, rearms, off]

theorem backoff_cold_mask_read {self : conn.Conn B E} (on : TcpLayerIdleOn.idleOn self = true) :
    (if halfOpenPassive self then do
        let clear ← lift (~~~conn.COLD_DEFERRED)
        ok (self.incarnation.cold_mask &&& clear)
      else ok self.incarnation.cold_mask) = ok (backoffColdMask self) := by
  cases half : halfOpenPassive self <;> simp [backoffColdMask, rearms, half, on, lift]

/-- `backoff_waiting_first` with its reads done. -/
theorem backoff_waiting_first_eq (self : conn.Conn B E) (now : U64) (syn : Bool) :
    output.Conn.backoff_waiting_first iR iM eR eM self now syn = (do
      let t ← fictionet_core.rtt.Tcp.expire self.incarnation.rtt_config self.incarnation.rtt syn
      let rto ← conn.Conn.rto_ms iR iM eR eM (backoffPreRto self syn t)
      let on ← alive.Conn.idle_on iR iM eR eM (backoffArmed self now syn t rto)
      if on then do
        let self1 ← alive.Conn.arm_idle iR iM eR eM (backoffArmed self now syn t rto)
        let due ← seq.reached self1.incarnation.keep_alive_at now
        if due then do
          let self2 ← alive.Conn.owe_keep_alive iR iM eR eM self1 now
          alive.Conn.arm_idle iR iM eR eM self2
        else ok self1
      else ok (backoffArmed self now syn t rto)) := by
  unfold output.Conn.backoff_waiting_first
  rw [waiting_first_ecn_read self.incarnation.send syn, bind_ok]
  congr 1; funext t
  congr 1; funext rto
  simp only [lift, bind_ok, TcpLayerIdleOn.idle_on_eq, half_open_passive_eq]
  change (if TcpLayerIdleOn.idleOn self = true then _ else _) =
    if TcpLayerIdleOn.idleOn self = true then _ else _
  cases on : TcpLayerIdleOn.idleOn self with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, backoffArmed, backoffColdMask_idle_off on]
  | true =>
    have read := backoff_cold_mask_read on
    simp only [lift, bind_ok] at read
    simp only [↓reduceIte]
    change Std.bind (if halfOpenPassive self = true then _ else _) _ = _
    rw [read, bind_ok]

theorem backoff_waiting_first_to_run {self : conn.Conn B E} {now : U64} {syn : Bool}
    {out : conn.Conn B E}
    (h : output.Conn.backoff_waiting_first iR iM eR eM self now syn = ok out) :
    BackoffWaitingFirstRun iR iM eR eM self now syn out := by
  rw [backoff_waiting_first_eq] at h
  obtain ⟨t, ht, h⟩ := Library.bind_ok_inv h
  obtain ⟨rto, hrto, h⟩ := Library.bind_ok_inv h
  obtain ⟨on, hon, h⟩ := Library.bind_ok_inv h
  cases on with
  | false =>
    obtain rfl := Library.ok_inj h
    exact .idle_off ht hrto hon
  | true =>
    obtain ⟨self1, arm, h⟩ := Library.bind_ok_inv h
    obtain ⟨due, hdue, h⟩ := Library.bind_ok_inv h
    cases due with
    | false =>
      obtain rfl := Library.ok_inj h
      exact .idle_quiet ht hrto hon arm hdue
    | true =>
      obtain ⟨self2, owe, again⟩ := Library.bind_ok_inv h
      exact .idle_keep_alive ht hrto hon arm hdue owe again

theorem backoff_waiting_first_of_run {self : conn.Conn B E} {now : U64} {syn : Bool}
    {out : conn.Conn B E}
    (run : BackoffWaitingFirstRun iR iM eR eM self now syn out) :
    output.Conn.backoff_waiting_first iR iM eR eM self now syn = ok out := by
  rw [backoff_waiting_first_eq]
  cases run with
  | idle_off ht hrto hon => simp only [ht, hrto, hon, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | idle_quiet ht hrto hon arm due =>
    simp only [ht, hrto, hon, arm, due, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | idle_keep_alive ht hrto hon arm due owe again =>
    simp only [ht, hrto, hon, arm, due, owe, again, bind_ok, ↓reduceIte]

/-- The effect lemma of `backoff_waiting_first`, the only proof that unfolds it. -/
theorem backoff_waiting_first_effect (self : conn.Conn B E) (now : U64) (syn : Bool)
    (out : conn.Conn B E) :
    output.Conn.backoff_waiting_first iR iM eR eM self now syn = ok out ↔
      BackoffWaitingFirstRun iR iM eR eM self now syn out :=
  ⟨backoff_waiting_first_to_run iR iM eR eM, backoff_waiting_first_of_run iR iM eR eM⟩

/-- A run of `backoff_waiting_first`: over the row with the timer set, nothing more with the idle
timers off (`idle_on`), else their rearming, with a keep-alive owed when one is due. -/
theorem backoff_waiting_first_tail {self out : conn.Conn B E} {now : U64} {syn : Bool}
    (run : output.Conn.backoff_waiting_first iR iM eR eM self now syn = ok out) :
    ∃ t rto, fictionet_core.rtt.Tcp.expire self.incarnation.rtt_config
        self.incarnation.rtt syn = ok t ∧
      ((self.incarnation.idle = .Off ∧ out = backoffArmed self now syn t rto) ∨
      (self.incarnation.idle = .On ∧ (do
        let row ← alive.Conn.arm_idle iR iM eR eM (backoffArmed self now syn t rto)
        let due ← seq.reached row.incarnation.keep_alive_at now
        if due then do
          let owed ← alive.Conn.owe_keep_alive iR iM eR eM row now
          alive.Conn.arm_idle iR iM eR eM owed
        else ok row) = ok out)) := by
  cases backoff_waiting_first_to_run iR iM eR eM run with
  | idle_off expired _ off =>
    exact ⟨_, _, expired, .inl ⟨TcpLayerIdleOn.off_of_idle_on iR iM eR eM off, rfl⟩⟩
  | @idle_quiet t rto _ expired _ active armed early =>
    refine ⟨t, rto, expired, .inr ⟨TcpLayerIdleOn.on_of_idle_on iR iM eR eM active, ?_⟩⟩
    rw [armed, bind_ok, early, bind_ok]
    rfl
  | @idle_keep_alive t rto _ _ _ expired _ active armed due owed again =>
    refine ⟨t, rto, expired, .inr ⟨TcpLayerIdleOn.on_of_idle_on iR iM eR eM active, ?_⟩⟩
    rw [armed, bind_ok, due, bind_ok]
    simp only [↓reduceIte]
    rw [owed, bind_ok]
    exact again

end TcpEffect

import TcpLayerArrive
import StorageLaws

/-! # Per-function `*_spec` lemmas for the close paths (Phase 3)

Thin, invariant-independent specifications of the translated functions that
CLOSE, ABORT and the upward reports run, one lemma per function, so the
Phase 3 proofs of `TcpLayerTopAssembly.Phase3Close` use these and never
unfold the generated bodies:

* `close_row_spec`: `Conn::close_row` (CLOSED, timers stopped, FIN cleared).
* `close_spec`: `Conn::close` (RFC 9293 section 3.10.4) in every state.
* `abort_spec`: `Conn::abort` (RFC 9293 section 3.10.5) in every state.
* `refresh_has_report_spec`, `take_report_spec`: the row's pending reports.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseSpec

section conn
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether a row's pending reset is owed to the host (`Reset::Owed`). -/
def resetOwes : conn.Reset → Bool
  | .None => false
  | .Owed .. => true

/-- Pure `conn.TimeWaitSaved` value of `conn.TimeWaitSaved.NONE`. -/
def timeWaitSavedNoneVal : conn.TimeWaitSaved :=
  { active := false, tw_at_far := false, time_wait_at := seq.FAR,
    recv_next := seq.CYCLE, recv_irs := seq.CYCLE, recv_edge := seq.CYCLE, recv_urgent := seq.CYCLE,
    last_ack_sent := seq.CYCLE, has_rx_ack_window := false, last_rx_ack_window := 0#u16,
    send_fin := conn.Fin.None, send_iss := seq.CYCLE, send_max := seq.CYCLE,
    send_max_window := 0#u64, send_window := 0#u64, send_wl1 := seq.CYCLE, send_wl2 := seq.CYCLE,
    cc_state :=
      { cwnd := 2144#u64, ssthresh := 1073725440#u64, mss := conn.DEFAULT_MSS_V4,
        duplicate_acks := 0#u64, recovery := congestion.Recovery.None, round_end := 0#u64,
        recover := 0#u64, repair := congestion.Repair.Partial },
    ecn := conn.EcnState.OFF, send_cold := conn.SendCold.EMPTY,
    probe_answered := conn.Answered.No,
    rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
    ts_recent := 0#u32, ts_recent_at := 0#u64,
    agreed :=
      { send_mss := conn.DEFAULT_MSS_V4, receive_mss := conn.MSS_V4,
        send_shift := 0#u8, receive_shift := 0#u8, stamps := conn.Stamps.Off,
        scaling := conn.Scaling.Off, sack := conn.Sack.Off, ecn := conn.Ecn.Off },
    tos := 0#u8, hop_limit := none, nagle := conn.Nagle.On,
    reports_enabled := conn.ReportSwitch.On, r2_ms := conn.DEFAULT_R2_MS,
    user_timeout_ms := seq.FAR, keep_alive_ms := seq.FAR,
    algorithm := congestion.Algorithm.Reno, opened := conn.Opened.Active,
    challenge := conn.ChallengeLimit.DEFAULT, offer := conn.Stamps.Off }

/-- Pure `conn.ReopenState` value of `conn.ReopenState.NONE`. -/
def reopenStateNoneVal : conn.ReopenState :=
  { saved := timeWaitSavedNoneVal, from_tw := false, tw_at_far := false, prev_max := seq.CYCLE }

theorem reopenState_NONE_eq : conn.ReopenState.NONE = ok reopenStateNoneVal := by
  have hlw : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
    unfold congestion.LARGEST_WINDOW; rfl
  have hiw : congestion.initial_window conn.DEFAULT_MSS_V4 = ok 2144#u64 := by
    unfold congestion.initial_window conn.DEFAULT_MSS_V4
    have h1 : ¬ (536#u64 > 2190#u64) := by decide
    have h2 : ¬ (536#u64 > 1095#u64) := by decide
    simp only [h1, h2, ↓reduceIte]; rfl
  have hcg : congestion.Congestion.new conn.DEFAULT_MSS_V4 =
      ok timeWaitSavedNoneVal.cc_state := by
    unfold congestion.Congestion.new; rw [hiw, bind_ok, hlw, bind_ok]; rfl
  have hrtt : fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT =
      ok timeWaitSavedNoneVal.rtt := by
    unfold fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT
    simp only [lift, bind_ok]
    have hcast : UScalar.cast UScalarTy.U128 1000#u64 = 1000#u128 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; decide
    rw [hcast]; rfl
  unfold conn.ReopenState.NONE conn.TimeWaitSaved.NONE
  rw [hcg, bind_ok, hrtt, bind_ok]; simp only [bind_ok]; rfl

/-- `Conn::close_row`: the row is CLOSED, its timers stopped, no ACK owed,
no FIN, no longer deferred and out of the initial window's count; it owes output exactly when it still holds a
pending reset; everything else is kept. -/
theorem close_row_spec (c : conn.Conn B E) :
    arrive.Conn.close_row iR iM eR eM c =
      ok { c with
        state := conn.State.Closed,
        owes := resetOwes c.reset,
        ack_owed := false,
        changed := true,
        cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
        timers := conn.Timers.NONE,
        send := { c.send with fin := conn.Fin.None },
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        keep_alive_owed := conn.KeepAlive.No,
        reopen := reopenStateNoneVal } := by
  unfold arrive.Conn.close_row
  rw [reopenState_NONE_eq]
  cases h : c.reset <;> simp [lift, h, resetOwes]

/-- The states CLOSE refuses with "connection closing" when no FIN is
queued yet (`close_refusal`): FIN-WAIT-1, FIN-WAIT-2, CLOSING, LAST-ACK
and TIME-WAIT. -/
def ClosingState : conn.State → Prop
  | .FinWait1 | .FinWait2 | .Closing | .LastAck | .TimeWait => True
  | _ => False

/-- The state a CLOSE that queues the FIN leaves: FIN-WAIT-1 from ESTABLISHED,
else the same state (`SynReceived` stays until the FIN is actually sent or
`arrive_ack` completes the handshake, RFC 9293 §3.10.4). -/
def finQueuedState (st : conn.State) : conn.State :=
  match st with
  | .Established => .FinWait1
  | s => s

/-- Pure `U64` value returned by `conn.Conn.rto_ms`. -/
def connRtoU64 {B E : Type} (c : conn.Conn B E) : U64 :=
  if c.rtt.rto > UScalar.cast .U128 seq.FAR then seq.FAR else UScalar.cast .U64 c.rtt.rto

/-- Pure `U64` maximum matching `seq.max64`. -/
def max64Val (a b : U64) : U64 :=
  if a < b then b else a

/-- The `user_timeout_deadline` value computed by `alive.Conn.arm_idle` when
`Conn::close` transitions `Established → FinWait1` with `idle = On`. -/
def finWait1UserTimeout {B E : Type} (c : conn.Conn B E) : U64 :=
  if c.user_timeout_ms = seq.FAR then seq.FAR
  else if ((c.send.window = 0#u64) && (match c.probe_answered with | .Yes => true | .No => false)) &&
      (c.send.una > c.send.iss) then seq.FAR
  else if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
  else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
    max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
      (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
  else seq.FAR

/-- `seq.min64` computes the minimum of two `U64` values. -/
theorem min64_spec (a b : U64) :
    ∃ m : U64, seq.min64 a b = ok m ∧ m.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · exact ⟨a, by simp [h], by have : a.val < b.val := h; omega⟩
  · exact ⟨b, by simp [h], by have : ¬ (a.val < b.val) := h; omega⟩

/-- `seq.max64` equals `ok (max64Val a b)`. -/
theorem max64_spec (a b : U64) : seq.max64 a b = ok (max64Val a b) := by
  unfold seq.max64 max64Val
  by_cases h : a < b <;> simp [h]

/-- `conn.Conn.rto_ms` equals `ok (connRtoU64 c)`. -/
theorem rto_ms_spec (c : conn.Conn B E) :
    conn.Conn.rto_ms iR iM eR eM c = ok (connRtoU64 c) := by
  unfold conn.Conn.rto_ms connRtoU64 fictionet_core.rtt.Tcp.impl.rto
  simp only [bind_ok, lift]
  split_ifs <;> rfl

/-- `conn.Timers.settle` sets `wake` to the minimum of the five timer deadlines. -/
theorem timers_settle_spec (tm : conn.Timers) :
    ∃ w : U64, conn.Timers.settle tm = ok { tm with wake := w } ∧
      w.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) := by
  unfold conn.Timers.settle
  obtain ⟨m1, hm1, hm1v⟩ := min64_spec tm.retransmit tm.persist
  obtain ⟨m2, hm2, hm2v⟩ := min64_spec tm.time_wait tm.ack
  obtain ⟨m3, hm3, hm3v⟩ := min64_spec m1 m2
  obtain ⟨m4, hm4, hm4v⟩ := min64_spec m3 tm.idle
  refine ⟨m4, by simp [hm1, hm2, hm3, hm4], by omega⟩

/-- `alive.Conn.user_timeout_deadline` equals `ok (finWait1UserTimeout c)` on a `FinWait1` row. -/
theorem user_timeout_deadline_eq (c : conn.Conn B E) (hst : c.state = conn.State.FinWait1) :
    alive.Conn.user_timeout_deadline iR iM eR eM c = ok (finWait1UserTimeout c) := by
  unfold alive.Conn.user_timeout_deadline finWait1UserTimeout
  cases hp : c.probe_answered <;> simp [hst, hp, lift, rto_ms_spec, max64_spec] <;> split_ifs <;> rfl

/-- `alive.Conn.arm_idle` on a `FinWait1` row disarms `keep_alive_at` to `FAR`,
computes `user_timeout_at := finWait1UserTimeout c`, and settles `timers.idle`. -/
theorem arm_idle_finWait1_spec (c : conn.Conn B E) (hst : c.state = conn.State.FinWait1) :
    ∃ w : U64,
      alive.Conn.arm_idle iR iM eR eM c =
        ok { c with
          timers := { c.timers with idle := finWait1UserTimeout c, wake := w },
          keep_alive_at := seq.FAR,
          user_timeout_at := finWait1UserTimeout c } ∧
      w.val = min c.timers.retransmit.val
        (min c.timers.ack.val
          (min c.timers.time_wait.val
            (min c.timers.persist.val (finWait1UserTimeout c).val))) := by
  obtain ⟨m, hm, hmv⟩ := min64_spec seq.FAR (finWait1UserTimeout c)
  have hm_eq : m = finWait1UserTimeout c := by
    apply UScalar.eq_of_val_eq
    have hfar : seq.FAR.val = 18446744073709551615 := by
      simp [seq.FAR, core.num.U64.MAX, U64.rMax]
    have hx : (finWait1UserTimeout c).val ≤ 18446744073709551615 := by
      have := (finWait1UserTimeout c).hBounds
      change (finWait1UserTimeout c).val < 2 ^ 64 at this
      omega
    omega
  subst hm_eq
  obtain ⟨w, hw, hwv⟩ := timers_settle_spec { c.timers with idle := finWait1UserTimeout c }
  refine ⟨w, ?_, hwv⟩
  unfold alive.Conn.arm_idle
  have hut : ∀ ka : conn.KeepAlive,
      alive.Conn.user_timeout_deadline iR iM eR eM
        { c with state := conn.State.FinWait1, keep_alive_owed := ka, keep_alive_at := seq.FAR } =
        ok (finWait1UserTimeout c) := fun ka => by
    rw [user_timeout_deadline_eq iR iM eR eM _ rfl]
    simp [finWait1UserTimeout, connRtoU64]
  have hst_eta : ∀ ka : conn.KeepAlive, c.keep_alive_owed = ka →
      { c with
        state := conn.State.FinWait1,
        keep_alive_owed := ka,
        timers := { c.timers with idle := finWait1UserTimeout c, wake := w },
        keep_alive_at := seq.FAR,
        user_timeout_at := finWait1UserTimeout c } =
      { c with
        keep_alive_owed := ka,
        timers := { c.timers with idle := finWait1UserTimeout c, wake := w },
        keep_alive_at := seq.FAR,
        user_timeout_at := finWait1UserTimeout c } := fun _ _ => by
    rw [← hst]
  cases hka : c.keep_alive_owed with
  | No => simp [hst, hka, hut, hm, hw, hst_eta _ hka]
  | Owed => simp [hst, hka, hut, hm, hw, hst_eta _ hka]

/-- The text of row `c` not yet sent: `Conn::unsent`. -/
def unsentNat (c : conn.Conn B E) : Nat :=
  c.send.buffer.len.val - (c.send.next.val - c.send.una.val)

/-- `cold_mask` once CLOSE has run on row `c` without closing it: `COLD_IW`
cleared when no text is unsent (`Conn::close`). -/
def closeIwMask (c : conn.Conn B E) : U8 :=
  if unsentNat c = 0 then c.cold_mask &&& ~~~conn.COLD_IW else c.cold_mask

/-- `closeIwMask` keeps the `COLD_TX`, `COLD_RX` and `COLD_DEFERRED` bits. -/
theorem closeIwMask_bits (c : conn.Conn B E) (k : U8)
    (hk : k = conn.COLD_TX ∨ k = conn.COLD_RX ∨ k = conn.COLD_DEFERRED) :
    ((closeIwMask c).val &&& k.val) = (c.cold_mask.val &&& k.val) := by
  unfold closeIwMask
  split
  · have h8 : conn.COLD_IW = 8#u8 := by unfold conn.COLD_IW; rfl
    have hn : (~~~(8#u8) : U8) = 247#u8 := by decide
    rw [h8, hn, UScalar.val_and, Nat.and_assoc]
    have h247 : (247#u8 : U8).val = 247 := rfl
    rw [h247]
    rcases hk with rfl | rfl | rfl
    · have : (247 &&& conn.COLD_TX.val) = conn.COLD_TX.val := by unfold conn.COLD_TX; decide
      rw [this]
    · have : (247 &&& conn.COLD_RX.val) = conn.COLD_RX.val := by unfold conn.COLD_RX; decide
      rw [this]
    · have : (247 &&& conn.COLD_DEFERRED.val) = conn.COLD_DEFERRED.val := by
        unfold conn.COLD_DEFERRED; decide
      rw [this]
  · rfl

private theorem bv_and_not_or_and_not {n : Nat} (x y z : BitVec n) :
    (x &&& ~~~(y ||| z)) &&& ~~~z = x &&& ~~~(y ||| z) := by
  ext k; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or]
  cases x[k] <;> cases y[k] <;> cases z[k] <;> rfl

/-- Clearing again a bit `close_row` cleared changes nothing. -/
theorem mask_clear_again (m a i : U8) :
    (m &&& ~~~(a ||| i)) &&& ~~~i = m &&& ~~~(a ||| i) := by
  cases m; cases a; cases i
  simp only [HAnd.hAnd, AndOp.and, Complement.complement, HOr.hOr, OrOp.or, UScalar.and,
    UScalar.not, UScalar.or]
  congr 1
  exact bv_and_not_or_and_not _ _ _

private theorem bv_and_or {n : Nat} (x y z : BitVec n) :
    x &&& (y ||| z) = (x &&& y) ||| (x &&& z) := by
  ext k; simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases x[k] <;> cases y[k] <;> cases z[k] <;> rfl

/-- A mask meets one of two bits when it meets neither: never. -/
theorem mask_meets_one (m a b : U8) (h : (m &&& (a ||| b)) ≠ 0#u8) (ha : (m &&& a) = 0#u8) :
    (m &&& b) ≠ 0#u8 := by
  intro hb
  apply h
  have e : m &&& (a ||| b) = (m &&& a) ||| (m &&& b) := by
    cases m; cases a; cases b
    simp only [HAnd.hAnd, AndOp.and, HOr.hOr, OrOp.or, UScalar.and, UScalar.or]
    congr 1
    exact bv_and_or _ _ _
  rw [e, ha, hb]; rfl

/-- `Conn::unsent`. -/
theorem unsent_spec (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent iR iM eR eM c = ok u ∧ u.val = unsentNat c := by
  unfold conn.Conn.unsent unsentNat
  obtain ⟨sent, hsent, hsentv⟩ :=
    TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec c.send.next c.send.una)
  obtain ⟨u, hu, huv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.sub0_spec (UScalar.cast .U64 c.send.buffer.len) sent)
  simp only [hsent, lift, hu, bind_ok]
  refine ⟨u, rfl, ?_⟩
  rw [huv, TcpLayerArrive.cast_usize_u64, hsentv]

/-- The end of `Conn::close` once the state's work is done: `COLD_IW`
cleared when no text is unsent. -/
theorem close_finish_spec (c : conn.Conn B E) :
    (do
      let i ← conn.Conn.unsent iR iM eR eM c
      if i = 0#u64 then do
        let i1 ← lift (~~~conn.COLD_IW)
        let i2 ← lift (c.cold_mask &&& i1)
        ok ((core.result.Result.Ok () : core.result.Result Unit user.CallError),
          { c with changed := true, cold_mask := i2 })
      else ok (core.result.Result.Ok (), { c with changed := true })) =
    ok (core.result.Result.Ok (), { c with changed := true, cold_mask := closeIwMask c }) := by
  obtain ⟨u, hu, huv⟩ := unsent_spec iR iM eR eM c
  rw [hu, bind_ok]
  unfold closeIwMask
  by_cases h0 : unsentNat c = 0
  · have hu0 : u = 0#u64 := UScalar.eq_of_val_eq (by rw [huv, h0]; rfl)
    simp only [hu0, h0, ↓reduceIte, lift, bind_ok]
  · have hu0 : u ≠ 0#u64 := fun h => h0 (by rw [← huv, h]; rfl)
    simp only [hu0, h0, ↓reduceIte]

/-- `Conn::close` (RFC 9293 section 3.10.4), in every state. Refusals change
nothing: "connection closing" once a FIN is
queued or sent, or in FIN-WAIT-1, FIN-WAIT-2, CLOSING, LAST-ACK and
TIME-WAIT; "connection does not exist" in CLOSED. LISTEN closes the row;
SYN-SENT closes it, flushes the queued text and owes a `Closing` report when
text was queued; SYN-RECEIVED, ESTABLISHED and CLOSE-WAIT queue the FIN,
entering FIN-WAIT-1 (and re-arming idle timers if `idle = On`) from ESTABLISHED
and keeping SYN-RECEIVED/CLOSE-WAIT. With no text unsent the row leaves the
initial window's count (`closeIwMask`). -/
theorem close_spec (c : conn.Conn B E) :
    ∃ res c', user.Conn.close iR iM eR eM c = ok (res, c') ∧
      (c.send.fin ≠ conn.Fin.None →
        res = .Err user.CallError.ConnectionClosing ∧ c' = c) ∧
      (c.send.fin = conn.Fin.None → c.state = conn.State.Closed →
        res = .Err user.CallError.ConnectionDoesNotExist ∧ c' = c) ∧
      (c.send.fin = conn.Fin.None → ClosingState c.state →
        res = .Err user.CallError.ConnectionClosing ∧ c' = c) ∧
      (c.send.fin = conn.Fin.None → c.state = conn.State.Listen →
        res = .Ok () ∧
        c' = { c with
          owes := resetOwes c.reset,
          state := conn.State.Closed,
          ack_owed := false,
          changed := true,
          cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
          timers := conn.Timers.NONE,
          send := { c.send with fin := conn.Fin.None },
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          keep_alive_owed := conn.KeepAlive.No,
          reopen := reopenStateNoneVal }) ∧
      (c.send.fin = conn.Fin.None → c.state = conn.State.SynSent →
        res = .Ok () ∧
        c' = { c with
          owes := resetOwes c.reset,
          state := conn.State.Closed,
          ack_owed := false,
          changed := true,
          cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
          timers := conn.Timers.NONE,
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          keep_alive_owed := conn.KeepAlive.No,
          reopen := reopenStateNoneVal,
          reports := if c.send.buffer.len.val > 0
            then { c.reports with close := conn.CloseReport.Closing, pending := true }
            else c.reports,
          send := { c.send with
            fin := conn.Fin.None,
            buffer := { c.send.buffer with start := 0#usize, len := 0#usize } } }) ∧
      (c.send.fin = conn.Fin.None →
        (c.state = conn.State.SynReceived ∨ c.state = conn.State.CloseWait) →
        res = .Ok () ∧
        c' = { c with
          owes := true,
          changed := true,
          cold_mask := closeIwMask c,
          send := { c.send with fin := conn.Fin.Queued } }) ∧
      (c.send.fin = conn.Fin.None → c.state = conn.State.Established →
        res = .Ok () ∧
        (c.idle = conn.Idle.Off →
          c' = { c with
            owes := true,
            changed := true,
            cold_mask := closeIwMask c,
            state := conn.State.FinWait1,
            send := { c.send with fin := conn.Fin.Queued } }) ∧
        (c.idle = conn.Idle.On →
          ∃ w : U64,
            w.val = min c.timers.retransmit.val
              (min c.timers.ack.val
                (min c.timers.time_wait.val
                  (min c.timers.persist.val (finWait1UserTimeout c).val))) ∧
            c' = { c with
              owes := true,
              changed := true,
              cold_mask := closeIwMask c,
              state := conn.State.FinWait1,
              send := { c.send with fin := conn.Fin.Queued },
              keep_alive_at := seq.FAR,
              user_timeout_at := finWait1UserTimeout c,
              timers := { c.timers with idle := finWait1UserTimeout c, wake := w } })) := by
  unfold user.Conn.close user.Conn.close_refusal
  simp only [close_finish_spec]
  cases hf : c.send.fin with
  | Queued =>
    refine ⟨.Err .ConnectionClosing, c, ?_, fun _ => ⟨rfl, rfl⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    all_goals (intro h; simp at h)
  | Sent at' =>
    refine ⟨.Err .ConnectionClosing, c, ?_, fun _ => ⟨rfl, rfl⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    all_goals (intro h; simp at h)
  | None =>
    cases hs : c.state with
    | Established =>
      cases hi : c.idle with
      | Off =>
        refine ⟨.Ok (), { c with
            owes := true, changed := true, cold_mask := closeIwMask c, state := conn.State.FinWait1,
            send := { c.send with fin := conn.Fin.Queued } }, ?_,
          fun h => absurd rfl h,
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (by rcases h with h | h <;> cases h),
          fun _ _ => ⟨rfl, fun _ => by simp [hi], fun h => (nomatch h)⟩⟩
        simp [hf, hs, hi, alive.Conn.idle_on, closeIwMask, unsentNat]
        rfl
      | On =>
        set c0 : conn.Conn B E :=
          { c with
            state := conn.State.FinWait1, owes := true, idle := conn.Idle.On,
            send := { c.send with fin := conn.Fin.Queued } }
        obtain ⟨w, harm, hwv⟩ := arm_idle_finWait1_spec iR iM eR eM c0 rfl
        have hfut : finWait1UserTimeout c0 = finWait1UserTimeout c := by
          simp [finWait1UserTimeout, connRtoU64, c0]
        rw [hfut] at harm hwv
        refine ⟨.Ok (), { c with
            owes := true, changed := true, cold_mask := closeIwMask c, state := conn.State.FinWait1,
            send := { c.send with fin := conn.Fin.Queued },
            keep_alive_at := seq.FAR, user_timeout_at := finWait1UserTimeout c,
            timers := { c.timers with idle := finWait1UserTimeout c, wake := w } }, ?_,
          fun h => absurd rfl h,
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (by rcases h with h | h <;> cases h),
          fun _ _ => ⟨rfl, fun h => (nomatch h), fun _ => ⟨w, hwv, by simp [hi]⟩⟩⟩
        simp only [hf, hs, bind_ok, alive.Conn.idle_on, hi, ↓reduceIte, c0] at harm ⊢
        simp [harm, closeIwMask, unsentNat]
        rfl
    | SynSent =>
      simp [hs, ClosingState, close_row_spec, ring.Ring.clear, closeIwMask, unsentNat,
        mask_clear_again]
      split <;> rename_i h0 <;> simp_all
    | SynReceived | CloseWait =>
      simp [hs, ClosingState, closeIwMask, unsentNat]
      rfl
    | _ =>
      simp [hs, ClosingState, close_row_spec, ring.Ring.clear, closeIwMask, unsentNat,
        mask_clear_again]

/-- A record update that sets `ecn` to the value it has changes nothing. -/
theorem agreed_ecn_eta (a : conn.Agreed) (e : conn.Ecn) (h : a.ecn = e) :
    ({ a with ecn := e } : conn.Agreed) = a := by
  subst h; rfl

/-- The states in which ABORT owes `<SEQ=SND.NXT><CTL=RST>` (RFC 9293 section
3.10.5): SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and CLOSE-WAIT. -/
def AbortSends : conn.State → Prop
  | .SynReceived | .Established | .FinWait1 | .FinWait2 | .CloseWait => True
  | _ => False

/-- `conn.Conn.tx_tsval`: wire-truncated `now` plus per-connection `ts_offset` mod 2^32. -/
theorem tx_tsval_spec (c : conn.Conn B E) :
    ∃ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv ∧
      UInt32.ofNat tv.val = UInt32.ofNat c.now.val + UInt32.ofNat c.send_cold.ts_offset.val := by
  obtain ⟨w, hw, hwv⟩ := TcpLayerArrive.wire_val c.now
  unfold conn.Conn.tx_tsval
  rw [hw]; simp only [bind_ok]
  refine ⟨core.num.U32.wrapping_add w c.send_cold.ts_offset, rfl, ?_⟩
  have hwa : (core.num.U32.wrapping_add w c.send_cold.ts_offset).val =
      (w.val + c.send_cold.ts_offset.val) % 4294967296 := by
    rw [core.num.U32.wrapping_add_val_eq]
    have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
      rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
    rw [h32]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, hwa, hwv]
  simp only [UInt32.toNat_ofNat']
  have h1 : c.send_cold.ts_offset.val < 2 ^ 32 := c.send_cold.ts_offset.hBounds
  omega

/-- `Conn::abort` (RFC 9293 section 3.10.5), in every state. In CLOSED it is
refused with "connection does not exist" and changes nothing. Elsewhere the row is CLOSED (`close_row`), its send and
receive buffers and early runs flushed, and in the states of `AbortSends` the
reset `<SEQ=SND.NXT><CTL=RST>` is owed (SND.NXT is `send.max`, on the wire
modulo 2^32, with the ECN bits cleared from the TOS and RFC 7323 Timestamps
when negotiated); in the other states the pending reset is kept. -/
theorem abort_spec (c : conn.Conn B E) :
    ∃ res c', user.Conn.abort iR iM eR eM c = ok (res, c') ∧
      (c.state = conn.State.Closed →
        res = .Err user.CallError.ConnectionDoesNotExist ∧ c' = c) ∧
      (c.state ≠ conn.State.Closed →
        res = .Ok () ∧
        c' = { c with
          state := conn.State.Closed,
          owes := resetOwes c'.reset,
          ack_owed := false,
          changed := true,
          cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
          timers := conn.Timers.NONE,
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          keep_alive_owed := conn.KeepAlive.No,
          reopen := reopenStateNoneVal,
          reset := c'.reset,
          send := { c.send with
            fin := conn.Fin.None,
            buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
          recv := { c.recv with
            buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
            early := { c.recv.early with len := 0#usize } } } ∧
        (AbortSends c.state → ∃ w tv : U32,
          w.val = (if c.send.iss.val < c.send.max.val then c.send.max.val % 4294967296 else 0) ∧
          UInt32.ofNat tv.val = UInt32.ofNat c.now.val + UInt32.ofNat c.send_cold.ts_offset.val ∧
          c'.reset = conn.Reset.Owed c.ends w (c.tos &&& 252#u8) c.hop_limit
            (match c.agreed.stamps with | .On => true | .Off => false)
            (match c.agreed.stamps with | .On => tv | .Off => 0#u32)
            (match c.agreed.stamps with | .On => c.ts_recent | .Off => 0#u32)) ∧
        (¬ AbortSends c.state → c'.reset = c.reset)) := by
  obtain ⟨w, hw, hwv⟩ := TcpLayerArrive.wire_val c.send.max
  obtain ⟨tv, htv, htvv⟩ := tx_tsval_spec iR iM eR eM c
  have htv_eq : ∀ d : conn.Conn B E, d.now = c.now → d.send_cold.ts_offset = c.send_cold.ts_offset →
      conn.Conn.tx_tsval iR iM eR eM d = ok tv := fun d h1 h2 => by
    unfold conn.Conn.tx_tsval at htv ⊢; rw [h1, h2]; exact htv
  have hag_eta : ∀ st : conn.Stamps, c.agreed.stamps = st →
      { c.agreed with stamps := st } = c.agreed := fun st h => by cases h; rfl
  cases hs : c.state with
  | Closed =>
    refine ⟨.Err user.CallError.ConnectionDoesNotExist, c, ?_, fun _ => ⟨rfl, rfl⟩,
      fun h => absurd rfl h⟩
    unfold user.Conn.abort user.Conn.abort_refusal
    simp [hs]
  | Listen | SynSent | Closing | LastAck | TimeWait =>
    let c' : conn.Conn B E := { c with
      state := conn.State.Closed,
      owes := resetOwes c.reset,
      ack_owed := false,
      changed := true,
      cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
      timers := conn.Timers.NONE,
      keep_alive_at := seq.FAR,
      user_timeout_at := seq.FAR,
      keep_alive_owed := conn.KeepAlive.No,
      reopen := reopenStateNoneVal,
      send := { c.send with
        fin := conn.Fin.None,
        buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
      recv := { c.recv with
        buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
        early := { c.recv.early with len := 0#usize } } }
    refine ⟨.Ok (), c', ?_, (fun h => by cases h), fun _ =>
      ⟨rfl, rfl, (fun h => by exact False.elim h), fun _ => rfl⟩⟩
    unfold user.Conn.abort user.Conn.abort_refusal
    simp only [hs, bind_ok, Bool.false_eq_true, ↓reduceIte, close_row_spec,
      ring.Ring.clear, assemble.Runs.clear, c']
    rfl
  | SynReceived | Established | FinWait1 | FinWait2 | CloseWait =>
    let w' : U32 := if c.send.iss.val < c.send.max.val then w else 0#u32
    let r' : conn.Reset := conn.Reset.Owed c.ends w' (c.tos &&& 252#u8) c.hop_limit
      (match c.agreed.stamps with | .On => true | .Off => false)
      (match c.agreed.stamps with | .On => tv | .Off => 0#u32)
      (match c.agreed.stamps with | .On => c.ts_recent | .Off => 0#u32)
    let c' : conn.Conn B E := { c with
      state := conn.State.Closed,
      owes := true,
      ack_owed := false,
      changed := true,
      cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
      timers := conn.Timers.NONE,
      keep_alive_at := seq.FAR,
      user_timeout_at := seq.FAR,
      keep_alive_owed := conn.KeepAlive.No,
      reopen := reopenStateNoneVal,
      reset := r',
      send := { c.send with
        fin := conn.Fin.None,
        buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
      recv := { c.recv with
        buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
        early := { c.recv.early with len := 0#usize } } }
    have hw'_val : w'.val = (if c.send.iss.val < c.send.max.val then c.send.max.val % 4294967296 else 0) := by
      dsimp only [w']; split_ifs <;> [exact hwv; rfl]
    refine ⟨.Ok (), c', ?_, (fun h => by cases h), fun _ =>
      ⟨rfl, rfl, (fun _ => ⟨w', tv, hw'_val, htvv, rfl⟩), fun h => absurd trivial h⟩⟩
    unfold user.Conn.abort user.Conn.abort_refusal
    by_cases hgt : c.send.iss.val < c.send.max.val
    · have hgt' : c.send.max > c.send.iss := hgt
      cases hst : c.agreed.stamps <;> (
        simp [hs, hgt, hgt', hw, htv_eq, hst, hag_eta _ hst, close_row_spec, resetOwes,
          ring.Ring.clear, assemble.Runs.clear, lift, c', r', w'])
    · have hgt' : ¬ (c.send.max > c.send.iss) := hgt
      cases hst : c.agreed.stamps <;> (
        simp [hs, hgt, hgt', htv_eq, hst, hag_eta _ hst, close_row_spec, resetOwes,
          ring.Ring.clear, assemble.Runs.clear, lift, c', r', w'])

/-- How many reports a row holds: the close report, the urgent report, the
ICMP report and the R1 report. -/
def reportCount (r : conn.Reports) : Nat :=
  (match r.close with | .None => 0 | _ => 1) +
  (if r.urgent then 1 else 0) + (if r.icmp.active then 1 else 0) + (if r.r1 then 1 else 0)

/-- An R1 report queued with an abort comes first. Otherwise the close,
urgent, ICMP and R1 reports are read in that order. -/
def firstReport (r : conn.Reports) : Option conn.Report :=
  match r.close with
  | .Normal => some .ClosedNormally
  | .Aborted => if r.r1 then some .ExcessiveRetransmission else some .Aborted
  | .Refused => some .Refused
  | .UserTimeout => some .UserTimeout
  | .Closing => some .Closing
  | .None =>
    if r.urgent then some (.Urgent r.urgent_remaining)
    else if r.icmp.active then some (.Icmp r.icmp.ipv6 r.icmp.kind r.icmp.code)
    else if r.r1 then some .ExcessiveRetransmission
    else none

/-- Pure Boolean mirror of `conn.Conn.time_wait_due`. -/
def isTimeWaitDue {B E : Type} (c : conn.Conn B E) (now : U64) : Bool :=
  (match c.state with | .TimeWait => true | _ => false) &&
    ((decide (c.timers.time_wait.val < seq.FAR.val) && decide (c.timers.time_wait.val ≤ now.val)) ||
     (decide (now = seq.FAR) && c.reopen.tw_at_far))

theorem isTimeWaitDue_eq_true_iff {B E : Type} (c : conn.Conn B E) (now : U64) :
    isTimeWaitDue c now = true ↔
      c.state = conn.State.TimeWait ∧
      ((c.timers.time_wait.val < seq.FAR.val ∧ c.timers.time_wait.val ≤ now.val) ∨
       (now = seq.FAR ∧ c.reopen.tw_at_far = true)) := by
  unfold isTimeWaitDue
  cases hst : c.state <;> simp [hst]

/-- `Conn::time_wait_due` equals `ok (isTimeWaitDue c now)`. -/
theorem time_wait_due_spec (c : conn.Conn B E) (now : U64) :
    conn.Conn.time_wait_due iR iM eR eM c now = ok (isTimeWaitDue c now) := by
  unfold conn.Conn.time_wait_due seq.reached isTimeWaitDue
  cases hst : c.state <;> simp [hst]
  by_cases hlt : c.timers.time_wait < seq.FAR
  · by_cases hle : now ≥ c.timers.time_wait
    · have h1 : c.timers.time_wait.val < seq.FAR.val := hlt
      have h2 : c.timers.time_wait.val ≤ now.val := hle
      simp [hlt, hle, h1, h2]
    · have h2 : ¬ (c.timers.time_wait.val ≤ now.val) := hle
      by_cases hf : now = seq.FAR
      · exfalso; have h1 : c.timers.time_wait.val < seq.FAR.val := hlt; subst hf; omega
      · cases htw : c.reopen.tw_at_far <;> simp [hlt, hle, h2, hf, htw]
  · have h1 : ¬ (c.timers.time_wait.val < seq.FAR.val) := hlt
    by_cases hf : now = seq.FAR <;> cases htw : c.reopen.tw_at_far <;> simp [hlt, h1, hf, htw]

/-- `output.Conn.tick` when `time_wait_due` holds at `now`: sets `CloseReport.Normal`
with `pending := true`, runs `close_row`, and updates `now` to `max c.now now`. -/
theorem tick_time_wait_due_spec (c : conn.Conn B E) (now : U64)
    (hdue : conn.Conn.time_wait_due iR iM eR eM
      { c with now := if c.now.val < now.val then now else c.now } now = ok true) :
    output.Conn.tick iR iM eR eM c now =
      ok { c with
        now := if c.now.val < now.val then now else c.now,
        state := conn.State.Closed,
        owes := resetOwes c.reset,
        ack_owed := false,
        changed := true,
        cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
        timers := conn.Timers.NONE,
        send := { c.send with fin := conn.Fin.None },
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        keep_alive_owed := conn.KeepAlive.No,
        reopen := reopenStateNoneVal,
        reports := { c.reports with close := conn.CloseReport.Normal, pending := true } } := by
  unfold output.Conn.tick
  have hnow : (if now > c.now then ok now else ok c.now) =
      ok (if c.now.val < now.val then now else c.now) := by
    by_cases h : c.now.val < now.val
    · have h' : now > c.now := h; simp [h, h']
    · have h' : ¬ (now > c.now) := h; simp [h, h']
  rw [hnow]
  simp only [bind_ok, hdue]
  obtain ⟨b, hb⟩ : ∃ b, seq.reached c.timers.wake now = ok b := by
    unfold seq.reached
    by_cases h1 : c.timers.wake < seq.FAR <;> by_cases h2 : now ≥ c.timers.wake <;> simp [h1, h2]
  rw [hb]
  cases b <;> simp [close_row_spec]

/-- `Conn::take_report`: only the row's reports change. With no report
pending nothing changes. With one pending, the first report (`firstReport`)
is taken, one fewer report is held, and `pending` says whether any is left;
when none was held, `pending` is cleared. -/
theorem take_report_spec (c : conn.Conn B E) :
    ∃ o rs, conn.Conn.take_report iR iM eR eM c = ok (o, { c with reports := rs }) ∧
      (c.reports.pending = false → o = none ∧ rs = c.reports) ∧
      (c.reports.pending = true →
        o = firstReport c.reports ∧
        rs.enabled = c.reports.enabled ∧
        (o = none → reportCount c.reports = 0 ∧ rs = { c.reports with pending := false }) ∧
        (o ≠ none → reportCount rs + 1 = reportCount c.reports ∧
          rs.pending = decide (reportCount rs ≠ 0))) := by
  unfold conn.Conn.take_report conn.Conn.refresh_has_report
  cases hp : c.reports.pending
  · exact ⟨none, c.reports, by simp [hp], fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  · cases hc : c.reports.close <;> cases hu : c.reports.urgent <;>
      cases hi : c.reports.icmp.active <;> cases hr : c.reports.r1 <;>
      simp [hp, hc, hu, hi, hr, firstReport, reportCount, conn.IcmpReport.NONE]

end conn

section host
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The row a host call runs on, after the call: the rows store `t'` holds
`c'` at slot `i` and every other slot as `t` did. -/
def RowSet (t t' : Rw) (i : Usize) (c' : conn.Conn Bf Rn) : Prop :=
  mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count t ∧
  ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
    if j = i then ok (some c') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j

/-- `Tcp::host_close` (RFC 9293 section 3.10.4 at the host): a name whose
slot holds no row, or a row of another generation, is refused with
"connection does not exist" and the rows read as before; otherwise the row's
clock moves to `now` if later, `Conn::close` runs on it (`close_spec`), the
row is written back, `reports_owed` is set when the row then holds a report,
and the answer is `Taken` or the refusal `close` gave. Only `rows` and
`reports_owed` change. -/
theorem host_close_spec (hR : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ ans t b, Tcp.host_close mem s now nm = ok (ans, { s with rows := t, reports_owed := b }) ∧
      ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok o ∧
      (o = none → ans = .Refused .ConnectionDoesNotExist ∧ t = s.rows ∧ b = s.reports_owed) ∧
      (∀ r, o = some r → r.generation ≠ nm.generation →
        ans = .Refused .ConnectionDoesNotExist ∧ b = s.reports_owed ∧ RowSet mem s.rows t nm.row r) ∧
      (∀ r, o = some r → r.generation = nm.generation →
        ∃ res r1, user.Conn.close mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { r with now := if r.now.val < now.val then now else r.now } = ok (res, r1) ∧
          RowSet mem s.rows t nm.row r1 ∧
          b = (r1.reports.pending || s.reports_owed) ∧
          (res = .Ok () → ans = .Taken) ∧
          (∀ e, res = .Err e → ∃ te, tcp_error_of e = ok te ∧ ans = .Refused te)) := by
  obtain ⟨o, back, hrow, hmut⟩ := hR.1 s.rows nm.row
  unfold Tcp.host_close
  rw [hmut]
  cases o with
  | none =>
    have hb := hR.2.2.2 s.rows nm.row back hmut
    refine ⟨_, _, _, ?_, none, hrow, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · simp [hb]
    · intro r h; cases h
    · intro r h; cases h
  | some r =>
    by_cases hg : r.generation = nm.generation
    · obtain ⟨res, r1, hc, -⟩ := close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { r with now := if r.now.val < now.val then now else r.now }
      have hset := hR.2.1 s.rows nm.row r back hmut r1
      have hgv : r.generation.val = nm.generation.val := by rw [hg]
      cases res with
      | Ok u =>
        refine ⟨.Taken, back (some r1), r1.reports.pending || s.reports_owed, ?_, some r, hrow,
          ?_, ?_, ?_⟩
        · by_cases hn : r.now.val < now.val <;> simp only [hn, ↓reduceIte] at hc <;>
            simp [hgv, hn, hc] <;> cases r1.reports.pending <;> simp
        · intro h; cases h
        · intro r' h hne
          cases h
          exact absurd hg hne
        · intro r' h _
          cases h
          exact ⟨.Ok u, r1, hc, hset, rfl, fun _ => rfl, fun _ h => by cases h⟩
      | Err e =>
        obtain ⟨te, hte⟩ : ∃ te, tcp_error_of e = ok te := by cases e <;> simp [tcp_error_of]
        refine ⟨.Refused te, back (some r1), r1.reports.pending || s.reports_owed, ?_, some r, hrow,
          ?_, ?_, ?_⟩
        · by_cases hn : r.now.val < now.val <;> simp only [hn, ↓reduceIte] at hc <;>
            simp [hgv, hn, hc, hte] <;> cases r1.reports.pending <;> simp
        · intro h; cases h
        · intro r' h hne
          cases h
          exact absurd hg hne
        · intro r' h _
          cases h
          refine ⟨.Err e, r1, hc, hset, rfl, ?_, ?_⟩
          · intro h
            cases h
          intro e' h
          cases h
          exact ⟨te, hte, rfl⟩
    · have hset := hR.2.1 s.rows nm.row r back hmut r
      have hgv : r.generation.val ≠ nm.generation.val := fun h => hg (UScalar.eq_of_val_eq h)
      refine ⟨.Refused .ConnectionDoesNotExist, back (some r), s.reports_owed, ?_, some r, hrow,
        ?_, ?_, ?_⟩
      · simp [hgv]
      · intro h; cases h
      · intro r' h _
        cases h
        exact ⟨rfl, rfl, hset⟩
      · intro r' h he
        cases h
        exact absurd he hg

/-- `Tcp::host_abort` (RFC 9293 section 3.10.5 at the host): a name whose
slot holds no row, or a row of another generation, is refused with
"connection does not exist" and the rows read as before; otherwise the row's
clock moves to `now` if later; if `time_wait_due` holds at `now`, `tick` first
closes the expired `TIME-WAIT` row with `CloseReport.Normal` so `abort` refuses
with `ConnectionDoesNotExist` and sets `reports_owed = true`; otherwise
`Conn::abort` runs directly on the clock-bumped row (`abort_spec`). Only `rows`
and `reports_owed` change. -/
theorem host_abort_spec (hR : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ ans t b, Tcp.host_abort mem s now nm = ok (ans, { s with rows := t, reports_owed := b }) ∧
      ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok o ∧
      (o = none → ans = .Refused .ConnectionDoesNotExist ∧ t = s.rows ∧ b = s.reports_owed) ∧
      (∀ r, o = some r → r.generation ≠ nm.generation →
        ans = .Refused .ConnectionDoesNotExist ∧ b = s.reports_owed ∧ RowSet mem s.rows t nm.row r) ∧
      (∀ r, o = some r → r.generation = nm.generation →
        let r0 := { r with now := if r.now.val < now.val then now else r.now }
        (isTimeWaitDue r now = true →
          let r1 := { r0 with
            state := conn.State.Closed,
            owes := resetOwes r.reset,
            ack_owed := false,
            changed := true,
            cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
            timers := conn.Timers.NONE,
            send := { r.send with fin := conn.Fin.None },
            keep_alive_at := seq.FAR,
            user_timeout_at := seq.FAR,
            keep_alive_owed := conn.KeepAlive.No,
            reopen := reopenStateNoneVal,
            reports := { r.reports with close := conn.CloseReport.Normal, pending := true } }
          ans = .Refused .ConnectionDoesNotExist ∧
          RowSet mem s.rows t nm.row r1 ∧
          b = true) ∧
        (isTimeWaitDue r now = false →
          ∃ res r1, user.Conn.abort mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst r0 = ok (res, r1) ∧
            RowSet mem s.rows t nm.row r1 ∧
            b = (r1.reports.pending || s.reports_owed) ∧
            (res = .Ok () → ans = .Taken) ∧
            (∀ e, res = .Err e → ∃ te, tcp_error_of e = ok te ∧ ans = .Refused te))) := by
  obtain ⟨o, back, hrow, hmut⟩ := hR.1 s.rows nm.row
  unfold Tcp.host_abort
  rw [hmut]
  cases o with
  | none =>
    have hb := hR.2.2.2 s.rows nm.row back hmut
    refine ⟨_, _, _, ?_, none, hrow, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · simp [hb]
    · intro r h; cases h
    · intro r h; cases h
  | some r =>
    by_cases hg : r.generation = nm.generation
    · let r0 := { r with now := if r.now.val < now.val then now else r.now }
      have hgv : r.generation.val = nm.generation.val := by rw [hg]
      have htw := time_wait_due_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst r0 now
      cases hdue : isTimeWaitDue r now
      · -- twDue = false
        have htw' : conn.Conn.time_wait_due mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst r0 now = ok false := by
          have hr0_tw : isTimeWaitDue r0 now = isTimeWaitDue r now := rfl
          rw [hr0_tw, hdue] at htw; exact htw
        obtain ⟨res, r1, hc, -⟩ := abort_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst r0
        have hset := hR.2.1 s.rows nm.row r back hmut r1
        cases res with
        | Ok u =>
          refine ⟨.Taken, back (some r1), r1.reports.pending || s.reports_owed, ?_, some r, hrow,
            ?_, ?_, ?_⟩
          · by_cases hn : r.now.val < now.val
            · have hr0_eq : { r with now := now } = r0 := by simp [r0, hn]
              rw [← hr0_eq] at htw' hc
              simp [hgv, hn, htw', hc]
              cases r1.reports.pending <;> simp
            · have hr0_eq : r = r0 := by simp [r0, hn]
              rw [← hr0_eq] at htw' hc
              simp [hgv, hn, htw', hc]
              cases r1.reports.pending <;> simp
          · intro h; cases h
          · intro r' h hne; cases h; exact absurd hg hne
          · intro r' h _
            cases h
            refine ⟨(fun h => by rw [hdue] at h; cases h), fun _ =>
              ⟨.Ok u, r1, hc, hset, rfl, fun _ => rfl, fun _ h => by cases h⟩⟩
        | Err e =>
          obtain ⟨te, hte⟩ : ∃ te, tcp_error_of e = ok te := by cases e <;> simp [tcp_error_of]
          refine ⟨.Refused te, back (some r1), r1.reports.pending || s.reports_owed, ?_, some r, hrow,
            ?_, ?_, ?_⟩
          · by_cases hn : r.now.val < now.val
            · have hr0_eq : { r with now := now } = r0 := by simp [r0, hn]
              rw [← hr0_eq] at htw' hc
              simp [hgv, hn, htw', hc, hte]
              cases r1.reports.pending <;> simp
            · have hr0_eq : r = r0 := by simp [r0, hn]
              rw [← hr0_eq] at htw' hc
              simp [hgv, hn, htw', hc, hte]
              cases r1.reports.pending <;> simp
          · intro h; cases h
          · intro r' h hne; cases h; exact absurd hg hne
          · intro r' h _
            cases h
            refine ⟨(fun h => by rw [hdue] at h; cases h), fun _ =>
              ⟨.Err e, r1, hc, hset, rfl, (fun h => by cases h), fun e' h => by cases h; exact ⟨te, hte, rfl⟩⟩⟩
      · -- twDue = true
        have htw' : conn.Conn.time_wait_due mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst r0 now = ok true := by
          have hr0_tw : isTimeWaitDue r0 now = isTimeWaitDue r now := rfl
          rw [hr0_tw, hdue] at htw; exact htw
        have htw_r0 : conn.Conn.time_wait_due mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { r0 with now := if r0.now.val < now.val then now else r0.now } now = ok true := by
          have hr0_now : (if r0.now.val < now.val then now else r0.now) = r0.now := by
            dsimp only [r0]; by_cases h : r.now.val < now.val <;> simp [h]
          simpa [hr0_now] using htw'
        have htick := tick_time_wait_due_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst r0 now htw_r0
        have hr0_now : (if r0.now.val < now.val then now else r0.now) = r0.now := by
          dsimp only [r0]; by_cases h : r.now.val < now.val <;> simp [h]
        rw [hr0_now] at htick
        let r1 := { r0 with
          state := conn.State.Closed,
          owes := resetOwes r.reset,
          ack_owed := false,
          changed := true,
          cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
          timers := conn.Timers.NONE,
          send := { r.send with fin := conn.Fin.None },
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          keep_alive_owed := conn.KeepAlive.No,
          reopen := reopenStateNoneVal,
          reports := { r.reports with close := conn.CloseReport.Normal, pending := true } }
        have hab1 : user.Conn.abort mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst r1 =
            ok (.Err user.CallError.ConnectionDoesNotExist, r1) := by
          obtain ⟨res, c', hc', hcl, -⟩ := abort_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst r1
          obtain ⟨rfl, rfl⟩ := hcl rfl
          exact hc'
        have hset := hR.2.1 s.rows nm.row r back hmut r1
        refine ⟨.Refused .ConnectionDoesNotExist, back (some r1), true, ?_, some r, hrow,
          ?_, ?_, ?_⟩
        · have htick_eq : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst r0 now = ok r1 := htick
          by_cases hn : r.now.val < now.val
          · have hr0_eq : { r with now := now } = r0 := by simp [r0, hn]
            rw [← hr0_eq] at htw' htick_eq
            simp [hgv, hn, htw', htick_eq, hab1, r1, tcp_error_of]
          · have hr0_eq : r = r0 := by simp [r0, hn]
            rw [← hr0_eq] at htw' htick_eq
            simp [hgv, hn, htw', htick_eq, hab1, r1, tcp_error_of]
        · intro h; cases h
        · intro r' h hne; cases h; exact absurd hg hne
        · intro r' h _
          cases h
          refine ⟨fun _ => ⟨rfl, hset, rfl⟩, (fun h => by rw [hdue] at h; cases h)⟩
    · have hset := hR.2.1 s.rows nm.row r back hmut r
      have hgv : r.generation.val ≠ nm.generation.val := fun h => hg (UScalar.eq_of_val_eq h)
      refine ⟨.Refused .ConnectionDoesNotExist, back (some r), s.reports_owed, ?_, some r, hrow,
        ?_, ?_, ?_⟩
      · simp [hgv]
      · intro h; cases h
      · intro r' h _
        cases h
        exact ⟨rfl, rfl, hset⟩
      · intro r' h he
        cases h
        exact absurd he hg

end host

end TcpLayerTopCloseSpec

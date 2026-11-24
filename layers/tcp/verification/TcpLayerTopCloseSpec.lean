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

/-- `Conn::close_row`: the row is CLOSED, its timers stopped, no ACK owed,
no FIN, and no longer deferred; it owes output exactly when it still holds a
pending reset; everything else is kept. -/
theorem close_row_spec (c : conn.Conn B E) :
    arrive.Conn.close_row iR iM eR eM c =
      ok { c with
        state := conn.State.Closed,
        owes := resetOwes c.reset,
        ack_owed := false,
        changed := true,
        cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
        timers := conn.Timers.NONE,
        send := { c.send with fin := conn.Fin.None } } := by
  unfold arrive.Conn.close_row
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

/-- The `user_timeout_deadline` value computed by `alive.Conn.arm_idle` when
`Conn::close` transitions `Established → FinWait1` with `idle = On`. -/
def finWait1UserTimeout {B E : Type} (c : conn.Conn B E) : U64 :=
  if c.user_timeout_ms = seq.FAR then seq.FAR
  else if (c.send.window = 0#u64) && (match c.probe_answered with | .Yes => true | .No => false) then seq.FAR
  else if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
  else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
    core.num.U64.saturating_add c.last_heard c.user_timeout_ms
  else seq.FAR

/-- `seq.min64` computes the minimum of two `U64` values. -/
theorem min64_spec (a b : U64) :
    ∃ m : U64, seq.min64 a b = ok m ∧ m.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · exact ⟨a, by simp [h], by have : a.val < b.val := h; omega⟩
  · exact ⟨b, by simp [h], by have : ¬ (a.val < b.val) := h; omega⟩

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
  cases hp : c.probe_answered <;> simp [hst, hp] <;> split_ifs <;> rfl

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
    simp [finWait1UserTimeout]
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

/-- `Conn::close` (RFC 9293 section 3.10.4), in every state. Refusals change
nothing: "connection closing" once a FIN is
queued or sent, or in FIN-WAIT-1, FIN-WAIT-2, CLOSING, LAST-ACK and
TIME-WAIT; "connection does not exist" in CLOSED. LISTEN closes the row;
SYN-SENT closes it, flushes the queued text and owes a `Closing` report when
text was queued; SYN-RECEIVED, ESTABLISHED and CLOSE-WAIT queue the FIN,
entering FIN-WAIT-1 (and re-arming idle timers if `idle = On`) from ESTABLISHED
and keeping SYN-RECEIVED/CLOSE-WAIT. -/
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
          cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
          timers := conn.Timers.NONE,
          send := { c.send with fin := conn.Fin.None } }) ∧
      (c.send.fin = conn.Fin.None → c.state = conn.State.SynSent →
        res = .Ok () ∧
        c' = { c with
          owes := resetOwes c.reset,
          state := conn.State.Closed,
          ack_owed := false,
          changed := true,
          cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
          timers := conn.Timers.NONE,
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
          send := { c.send with fin := conn.Fin.Queued } }) ∧
      (c.send.fin = conn.Fin.None → c.state = conn.State.Established →
        res = .Ok () ∧
        (c.idle = conn.Idle.Off →
          c' = { c with
            owes := true,
            changed := true,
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
              state := conn.State.FinWait1,
              send := { c.send with fin := conn.Fin.Queued },
              keep_alive_at := seq.FAR,
              user_timeout_at := finWait1UserTimeout c,
              timers := { c.timers with idle := finWait1UserTimeout c, wake := w } })) := by
  unfold user.Conn.close user.Conn.close_refusal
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
            owes := true, changed := true, state := conn.State.FinWait1,
            send := { c.send with fin := conn.Fin.Queued } }, ?_,
          fun h => absurd rfl h,
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (by rcases h with h | h <;> cases h),
          fun _ _ => ⟨rfl, fun _ => by simp [hi], fun h => (nomatch h)⟩⟩
        simp [hf, hs, hi, alive.Conn.idle_on]
      | On =>
        set c0 : conn.Conn B E :=
          { c with
            state := conn.State.FinWait1, owes := true, idle := conn.Idle.On,
            send := { c.send with fin := conn.Fin.Queued } }
        obtain ⟨w, harm, hwv⟩ := arm_idle_finWait1_spec iR iM eR eM c0 rfl
        have hfut : finWait1UserTimeout c0 = finWait1UserTimeout c := by
          simp [finWait1UserTimeout, c0]
        rw [hfut] at harm hwv
        refine ⟨.Ok (), { c with
            owes := true, changed := true, state := conn.State.FinWait1,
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
        simp [harm]
    | SynSent =>
      simp [hs, ClosingState, close_row_spec, ring.Ring.clear]
      split <;> rename_i h0 <;> simp_all
    | _ =>
      simp [hs, ClosingState, close_row_spec, ring.Ring.clear]

/-- A record update that sets `ecn` to the value it has changes nothing. -/
theorem agreed_ecn_eta (a : conn.Agreed) (e : conn.Ecn) (h : a.ecn = e) :
    ({ a with ecn := e } : conn.Agreed) = a := by
  subst h; rfl

/-- The states in which ABORT owes `<SEQ=SND.NXT><CTL=RST>` (RFC 9293 section
3.10.5): SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and CLOSE-WAIT. -/
def AbortSends : conn.State → Prop
  | .SynReceived | .Established | .FinWait1 | .FinWait2 | .CloseWait => True
  | _ => False

/-- `Conn::abort` (RFC 9293 section 3.10.5), in every state. In CLOSED it is
refused with "connection does not exist" and changes nothing. Elsewhere the row is CLOSED (`close_row`), its send and
receive buffers and early runs flushed, and in the states of `AbortSends` the
reset `<SEQ=SND.NXT><CTL=RST>` is owed (SND.NXT is `send.max`, on the wire
modulo 2^32, with the ECN bits cleared from the TOS when ECN was agreed);
in the other states the pending reset is kept. -/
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
          cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
          timers := conn.Timers.NONE,
          reset := c'.reset,
          send := { c.send with
            fin := conn.Fin.None,
            buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
          recv := { c.recv with
            buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
            early := { c.recv.early with len := 0#usize } } } ∧
        (AbortSends c.state → ∃ w : U32,
          w.val = (if c.send.iss.val < c.send.max.val then c.send.max.val % 4294967296 else 0) ∧
          c'.reset = conn.Reset.Owed c.ends w
            (match c.agreed.ecn with
             | conn.Ecn.On => c.tos &&& 252#u8
             | conn.Ecn.Off => c.tos) c.hop_limit) ∧
        (¬ AbortSends c.state → c'.reset = c.reset)) := by
  obtain ⟨w, hw, hwv⟩ := TcpLayerArrive.wire_val c.send.max
  unfold user.Conn.abort user.Conn.abort_refusal
  by_cases hgt : c.send.iss.val < c.send.max.val
  · have hgt' : c.send.max > c.send.iss := hgt
    cases hs : c.state <;> cases he : c.agreed.ecn <;>
      cases hr : c.reset <;>
      simp [hs, he, hgt, hgt', hw, hwv, hr, AbortSends, resetOwes, close_row_spec,
        ring.Ring.clear, assemble.Runs.clear, agreed_ecn_eta _ _ he]
  · have hgt' : ¬ (c.send.max > c.send.iss) := hgt
    cases hs : c.state <;> cases he : c.agreed.ecn <;>
      cases hr : c.reset <;>
      simp [hs, he, hgt, hgt', hr, AbortSends, resetOwes, close_row_spec,
        ring.Ring.clear, assemble.Runs.clear, agreed_ecn_eta _ _ he]

/-- How many reports a row holds: the close report, the urgent report, the
ICMP report and the R1 report. -/
def reportCount (r : conn.Reports) : Nat :=
  (match r.close with | .None => 0 | _ => 1) +
  (if r.urgent then 1 else 0) + (if r.icmp.active then 1 else 0) + (if r.r1 then 1 else 0)

/-- The report `take_report` hands up first: the close report, then the
urgent report, then the ICMP report, then R1. -/
def firstReport (r : conn.Reports) : Option conn.Report :=
  match r.close with
  | .Normal => some .ClosedNormally
  | .Aborted => some .Aborted
  | .Closing => some .Closing
  | .None =>
    if r.urgent then some (.Urgent r.urgent_remaining)
    else if r.icmp.active then some (.Icmp r.icmp.ipv6 r.icmp.kind r.icmp.code)
    else if r.r1 then some .ExcessiveRetransmission
    else none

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
clock moves to `now` if later, `Conn::abort` runs on it (`abort_spec`), the
row is written back, `reports_owed` is set when the row then holds a report,
and the answer is `Taken` or the refusal `abort` gave. Only `rows` and
`reports_owed` change. -/
theorem host_abort_spec (hR : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ ans t b, Tcp.host_abort mem s now nm = ok (ans, { s with rows := t, reports_owed := b }) ∧
      ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok o ∧
      (o = none → ans = .Refused .ConnectionDoesNotExist ∧ t = s.rows ∧ b = s.reports_owed) ∧
      (∀ r, o = some r → r.generation ≠ nm.generation →
        ans = .Refused .ConnectionDoesNotExist ∧ b = s.reports_owed ∧ RowSet mem s.rows t nm.row r) ∧
      (∀ r, o = some r → r.generation = nm.generation →
        ∃ res r1, user.Conn.abort mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { r with now := if r.now.val < now.val then now else r.now } = ok (res, r1) ∧
          RowSet mem s.rows t nm.row r1 ∧
          b = (r1.reports.pending || s.reports_owed) ∧
          (res = .Ok () → ans = .Taken) ∧
          (∀ e, res = .Err e → ∃ te, tcp_error_of e = ok te ∧ ans = .Refused te)) := by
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
    · obtain ⟨res, r1, hc, -⟩ := abort_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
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

end host

end TcpLayerTopCloseSpec

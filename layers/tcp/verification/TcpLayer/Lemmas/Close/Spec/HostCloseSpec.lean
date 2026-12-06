import StorageLaws
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseSpec

section conn
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The `user_timeout_deadline` value computed by `alive.Conn.arm_idle` when
`Conn::close` transitions `Established → FinWait1` with `idle = On`. -/
def finWait1UserTimeout {B E : Type} (c : conn.Conn B E) : U64 :=
  if c.user_timeout_ms = seq.FAR then seq.FAR
  else if ((c.send.window = 0#u64) && (match c.probe_answered with | .Yes => true | .No => false)) &&
      (c.send.una > c.send.iss) then seq.FAR
  else if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
  else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
    TcpEffect.greater (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
      (core.num.U64.saturating_add c.keep_alive_from (TcpEffect.rtoMs c))
  else seq.FAR

/-- `alive.Conn.user_timeout_deadline` equals `ok (finWait1UserTimeout c)` on a `FinWait1` row. -/
theorem user_timeout_deadline_eq (c : conn.Conn B E) (hst : c.state = conn.State.FinWait1) :
    alive.Conn.user_timeout_deadline iR iM eR eM c = ok (finWait1UserTimeout c) := by
  unfold alive.Conn.user_timeout_deadline finWait1UserTimeout
  cases hp : c.probe_answered <;> simp [hst, hp, lift, TcpEffect.rto_ms_eq, TcpEffect.max64_eq] <;> split_ifs <;> rfl

/-- `alive.Conn.arm_idle` on a `FinWait1` row disarms `keep_alive_at` to `FAR`,
computes `user_timeout_at := finWait1UserTimeout c`, and settles `timers.idle`. -/
theorem arm_idle_finWait1_spec (c : conn.Conn B E) (hst : c.state = conn.State.FinWait1) :
    ∃ w : U64,
      alive.Conn.arm_idle iR iM eR eM c =
        ok { c with incarnation := { c.incarnation with
          timers := { c.timers with idle := finWait1UserTimeout c, wake := w },
          keep_alive_at := seq.FAR,
          user_timeout_at := finWait1UserTimeout c } } ∧
      w.val = min c.timers.retransmit.val
        (min c.timers.ack.val
          (min c.timers.time_wait.val
            (min c.timers.persist.val (finWait1UserTimeout c).val))) := by
  obtain ⟨m, hm, hmv⟩ := TcpEffect.min64_exists seq.FAR (finWait1UserTimeout c)
  have hm_eq : m = finWait1UserTimeout c := by
    apply UScalar.eq_of_val_eq
    have hfar : seq.FAR.val = 18446744073709551615 := by
      simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
    have hx : (finWait1UserTimeout c).val ≤ 18446744073709551615 := by
      have := (finWait1UserTimeout c).hBounds
      change (finWait1UserTimeout c).val < 2 ^ 64 at this
      omega
    omega
  subst hm_eq
  obtain ⟨w, hw, hwv⟩ := TcpEffect.settle_exists { c.timers with idle := finWait1UserTimeout c }
  refine ⟨w, ?_, hwv⟩
  unfold alive.Conn.arm_idle
  have hut : ∀ ka : conn.KeepAlive,
      alive.Conn.user_timeout_deadline iR iM eR eM
        { c with incarnation := { c.incarnation with
          state := conn.State.FinWait1, keep_alive_owed := ka, keep_alive_at := seq.FAR } } =
        ok (finWait1UserTimeout c) := fun ka => by
    rw [user_timeout_deadline_eq iR iM eR eM _ rfl]
    simp [finWait1UserTimeout, TcpEffect.rtoMs]
  have hst_eta : ∀ ka : conn.KeepAlive, c.keep_alive_owed = ka →
      { c with incarnation := { c.incarnation with
        state := conn.State.FinWait1,
        keep_alive_owed := ka,
        timers := { c.timers with idle := finWait1UserTimeout c, wake := w },
        keep_alive_at := seq.FAR,
        user_timeout_at := finWait1UserTimeout c } } =
      { c with incarnation := { c.incarnation with
        keep_alive_owed := ka,
        timers := { c.timers with idle := finWait1UserTimeout c, wake := w },
        keep_alive_at := seq.FAR,
        user_timeout_at := finWait1UserTimeout c } } := fun _ _ => by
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
        c' = closedRow c) ∧
      (c.send.fin = conn.Fin.None → c.state = conn.State.SynSent →
        res = .Ok () ∧
        c' = closedRow { c with
          reports := if c.send_buffer.len.val > 0
            then { c.reports with close := conn.CloseReport.Closing, pending := true }
            else c.reports,
          send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize } }) ∧
      (c.send.fin = conn.Fin.None →
        (c.state = conn.State.SynReceived ∨ c.state = conn.State.CloseWait) →
        res = .Ok () ∧
        c' = { c with
          owes := true,
          changed := true,
          incarnation := { c.incarnation with
            cold_mask := closeIwMask c,
            send := { c.send with fin := conn.Fin.Queued } } }) ∧
      (c.send.fin = conn.Fin.None → c.state = conn.State.Established →
        res = .Ok () ∧
        (c.idle = conn.Idle.Off →
          c' = { c with
            owes := true,
            changed := true,
            incarnation := { c.incarnation with
              cold_mask := closeIwMask c,
              state := conn.State.FinWait1,
              send := { c.send with fin := conn.Fin.Queued } } }) ∧
        (c.idle = conn.Idle.On →
          ∃ w : U64,
            w.val = min c.timers.retransmit.val
              (min c.timers.ack.val
                (min c.timers.time_wait.val
                  (min c.timers.persist.val (finWait1UserTimeout c).val))) ∧
            c' = { c with
              owes := true,
              changed := true,
              incarnation := { c.incarnation with
                cold_mask := closeIwMask c,
                state := conn.State.FinWait1,
                send := { c.send with fin := conn.Fin.Queued },
                keep_alive_at := seq.FAR,
                user_timeout_at := finWait1UserTimeout c,
                timers := { c.timers with idle := finWait1UserTimeout c, wake := w } } })) := by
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
            owes := true, changed := true,
            incarnation := { c.incarnation with
              cold_mask := closeIwMask c
              state := conn.State.FinWait1
              send := { c.send with fin := conn.Fin.Queued } } }, ?_,
          fun h => absurd rfl h,
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (by rcases h with h | h <;> cases h),
          fun _ _ => ⟨rfl, fun _ => by simp [hi], fun h => (nomatch h)⟩⟩
        simp [hf, hs, hi, TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn, closeIwMask, unsentNat]
        rfl
      | On =>
        set c0 : conn.Conn B E :=
          { c with
            owes := true,
            incarnation := { c.incarnation with
              state := conn.State.FinWait1
              idle := conn.Idle.On
              send := { c.send with fin := conn.Fin.Queued } } }
        obtain ⟨w, harm, hwv⟩ := arm_idle_finWait1_spec iR iM eR eM c0 rfl
        have hfut : finWait1UserTimeout c0 = finWait1UserTimeout c := by
          simp [finWait1UserTimeout, TcpEffect.rtoMs, c0]
        rw [hfut] at harm hwv
        refine ⟨.Ok (), { c with
            owes := true, changed := true,
            incarnation := { c.incarnation with
              cold_mask := closeIwMask c
              state := conn.State.FinWait1
              send := { c.send with fin := conn.Fin.Queued }
              keep_alive_at := seq.FAR
              user_timeout_at := finWait1UserTimeout c
              timers := { c.timers with idle := finWait1UserTimeout c, wake := w } } }, ?_,
          fun h => absurd rfl h,
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (nomatch h),
          fun _ h => (by rcases h with h | h <;> cases h),
          fun _ _ => ⟨rfl, fun h => (nomatch h), fun _ => ⟨w, hwv, by simp [hi]⟩⟩⟩
        simp only [hf, hs, bind_ok, TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn, hi, ↓reduceIte, c0] at harm ⊢
        simp [harm, closeIwMask, unsentNat]
        rfl
    | SynSent =>
      simp [hs, ClosingState, close_row_spec, ring.Ring.clear, closeIwMask, unsentNat,
        closedRow, conn.Conn.cold_mask, mask_clear_again]
      split <;> simp_all
    | SynReceived | CloseWait =>
      simp [hs, ClosingState, closeIwMask, unsentNat]
      rfl
    | _ =>
      simp [hs, ClosingState, close_row_spec, ring.Ring.clear, closeIwMask, unsentNat,
        closedRow, conn.Conn.cold_mask, mask_clear_again]

end conn

section host
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `Tcp::host_close` (RFC 9293 section 3.10.4 at the host): a name whose
slot holds no row, or a row of another generation, is refused with
"connection does not exist" and the rows read as before; otherwise the row's
clock moves to `now` if later, `Conn::close` runs on it (`close_spec`), the
row is written back, `reports_owed` is set when the row then holds a report,
and the answer is `Taken` or the refusal `close` gave. Only `rows` and
`reports_owed` change. -/
theorem host_close_spec (hR : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ ans t b, Tcp.host_close mem s now nm = ok (ans, { s with rows := t, reports_owed := b }) ∧
      ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok o ∧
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

end host
end TcpLayerTopCloseSpec

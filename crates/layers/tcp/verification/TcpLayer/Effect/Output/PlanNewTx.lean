import FictionetLayerTcp.Groups.output_Conn_fits
import Library
import TcpLayer.Effect.Output.FinUnsent
import FictionetLayerTcp.Groups.output_Conn_plan_new_tx

/-! # `Conn::plan_new_tx`, the one place proofs read it

`plan_new_tx` plans a new transmission on a cold or constrained path:
- Under an active ECN timer hold (`ecn.timer_hold = true`), it delegates to
  `plan_ecn_hold`.
- Otherwise it computes `data_mss_cold`, `ts_byte_room`, `ep_holds_new`, and
  `ep_repairing`, and tests `planNewTxCanSend`.
  - When allowed, it computes `text` via `PlanNewTxText` (zero if no unsent or
    timestamp room, otherwise `sendable_counted` or `sendable_unsent` clamped by
    `ts_room` and optionally by SACK pipe/cwnd room in fast recovery), asks
    `fin_goes`, and emits a data/FIN segment when `text > 0` or `fin = true`.
  - When `text = 0` and `fin = false`, or when `planNewTxCanSend = false`, it
    falls through to `PlanNewTxTail`: a persist probe when the persist timer
    is reached and the probe guard holds, a keep-alive probe when owed with
    nothing in flight and no ACK owed, a `plan_ack` segment, or `Held`/`Nothing`.

`plan_new_tx_effect` states all outcomes as `PlanNewTxRun`. This is the only
file that unfolds `output.Conn.plan_new_tx`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether congestion recovery is in fast recovery. -/
def planNewTxInFast (self : conn.Conn B E) : Bool :=
  match self.incarnation.congestion.recovery with
  | .None => false
  | .Fast => true
  | .Timeout => false

/-- Whether congestion repair mode is SACK. -/
def planNewTxInSack (self : conn.Conn B E) : Bool :=
  match self.incarnation.congestion.repair with
  | .Partial => false
  | .Sack => true

/-- Outer transmission gate in `plan_new_tx`: either not held by fast-recovery
episode budget, or zero `unsent` while not repairing and under the episode segment budget. -/
def planNewTxCanSend (self : conn.Conn B E) (unsent : U64)
    (epHolds epRepairing : Bool) : Bool :=
  (¬ (planNewTxInFast self && epHolds)) ||
    (((unsent = 0#u64) && (¬ epRepairing)) &&
      (self.incarnation.send_cold.ep_seg_sent <
        self.incarnation.send_cold.ep_seg_budget))

/-- Guard for sizing new data inside `plan_new_tx`. -/
def planNewTxHasRoom (unsent tsRoom : U64) : Bool :=
  (unsent > 0#u64) && (tsRoom > 0#u64)

/-- Segment flags for a `plan_new_tx` data or FIN segment. -/
def planNewTxFlags (unsent text : U64) (fin : Bool) : U8 :=
  let base := if (text > 0#u64) && (text >= unsent) then arrive.ACK ||| arrive.PSH else arrive.ACK
  if fin then base ||| arrive.FIN else base

/-- Guard for emitting a persist probe in the zero-text tail of `plan_new_tx`. -/
def planNewTxPersistGuard (self : conn.Conn B E) (unsent mss tsRoom : U64)
    (epHolds persistReached : Bool) : Bool :=
  (((((¬ (planNewTxInFast self && epHolds)) && persistReached) &&
    (self.incarnation.send.max = self.incarnation.send.una)) &&
    (unsent > 0#u64)) && (mss > 0#u64)) && (tsRoom > 0#u64)

/-- Guard for emitting a keep-alive probe in the zero-text tail of `plan_new_tx`. -/
def planNewTxKeepAliveGuard (self : conn.Conn B E) : Bool :=
  ((match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) &&
    (self.incarnation.send.max = self.incarnation.send.una)) && (¬ self.incarnation.ack_owed)

/-- Payload sizing inside `plan_new_tx` when `planNewTxCanSend` holds. -/
inductive PlanNewTxText (self : conn.Conn B E) (unsent : U64) (counted : Bool)
    (mss tsRoom : U64) : U64 → Prop
  | no_room
      (no_room : planNewTxHasRoom unsent tsRoom = false) :
      PlanNewTxText self unsent counted mss tsRoom 0#u64
  | direct {sendable raw : U64}
      (has_room : planNewTxHasRoom unsent tsRoom = true)
      (sendable_ok : (if counted then output.Conn.sendable_counted iR iM eR eM self unsent mss
        else output.Conn.sendable_unsent iR iM eR eM self unsent mss) = ok sendable)
      (raw_ok : seq.min64 sendable tsRoom = ok raw)
      (not_fast_sack : (planNewTxInFast self && planNewTxInSack self) = false) :
      PlanNewTxText self unsent counted mss tsRoom raw
  | sack_cwnd_full {sendable raw pipeCwnd pipeWin pipeRoom cwndRoom : U64}
      (has_room : planNewTxHasRoom unsent tsRoom = true)
      (sendable_ok : (if counted then output.Conn.sendable_counted iR iM eR eM self unsent mss
        else output.Conn.sendable_unsent iR iM eR eM self unsent mss) = ok sendable)
      (raw_ok : seq.min64 sendable tsRoom = ok raw)
      (fast_sack : (planNewTxInFast self && planNewTxInSack self) = true)
      (pipe_cwnd_ok : seq.sub0 self.incarnation.congestion.cwnd
        self.incarnation.send_cold.sack_resent = ok pipeCwnd)
      (pipe_win_ok : seq.min64 self.incarnation.send.window pipeCwnd = ok pipeWin)
      (pipe_room_ok : seq.sub0 (core.num.U64.saturating_add self.incarnation.send.una pipeWin)
        self.incarnation.send.next = ok pipeRoom)
      (cwnd_room_ok : seq.sub0 (core.num.U64.saturating_add self.incarnation.send.una pipeCwnd)
        self.incarnation.send.next = ok cwndRoom)
      (cwnd_full : cwndRoom < self.incarnation.congestion.mss) :
      PlanNewTxText self unsent counted mss tsRoom 0#u64
  | sack_capped {sendable raw pipeCwnd pipeWin pipeRoom cwndRoom capped : U64}
      (has_room : planNewTxHasRoom unsent tsRoom = true)
      (sendable_ok : (if counted then output.Conn.sendable_counted iR iM eR eM self unsent mss
        else output.Conn.sendable_unsent iR iM eR eM self unsent mss) = ok sendable)
      (raw_ok : seq.min64 sendable tsRoom = ok raw)
      (fast_sack : (planNewTxInFast self && planNewTxInSack self) = true)
      (pipe_cwnd_ok : seq.sub0 self.incarnation.congestion.cwnd
        self.incarnation.send_cold.sack_resent = ok pipeCwnd)
      (pipe_win_ok : seq.min64 self.incarnation.send.window pipeCwnd = ok pipeWin)
      (pipe_room_ok : seq.sub0 (core.num.U64.saturating_add self.incarnation.send.una pipeWin)
        self.incarnation.send.next = ok pipeRoom)
      (cwnd_room_ok : seq.sub0 (core.num.U64.saturating_add self.incarnation.send.una pipeCwnd)
        self.incarnation.send.next = ok cwndRoom)
      (cwnd_ok : ¬ cwndRoom < self.incarnation.congestion.mss)
      (capped_ok : seq.min64 raw pipeRoom = ok capped) :
      PlanNewTxText self unsent counted mss tsRoom capped

/-- The shared zero-text tail of `plan_new_tx`. -/
inductive PlanNewTxTail (self : conn.Conn B E) (unsent mss tsRoom : U64)
    (epHolds : Bool) : output.Planned → Prop
  | persist_probe {persistReached : Bool} {fit fits : U64}
      (persist_ok : seq.reached self.incarnation.timers.persist self.now = ok persistReached)
      (persist_guard : planNewTxPersistGuard self unsent mss tsRoom epHolds persistReached = true)
      (fits_ok : output.Conn.fits iR iM eR eM self unsent mss = ok fit)
      (min_ok : seq.min64 fit tsRoom = ok fits) :
      PlanNewTxTail self unsent mss tsRoom epHolds (.Segment
        { seq := self.incarnation.send.next,
          text := if fits > 0#u64 then fits else 1#u64,
          flags := arrive.ACK ||| arrive.PSH })
  | keep_alive {persistReached : Bool} {kaSeq : U64}
      (persist_ok : seq.reached self.incarnation.timers.persist self.now = ok persistReached)
      (no_persist : planNewTxPersistGuard self unsent mss tsRoom epHolds persistReached = false)
      (ka_guard : planNewTxKeepAliveGuard self = true)
      (ka_seq : self.incarnation.send.next - 1#u64 = ok kaSeq) :
      PlanNewTxTail self unsent mss tsRoom epHolds (.Segment
        { seq := kaSeq, text := 0#u64, flags := arrive.ACK })
  | ack {persistReached : Bool} {p : output.Plan}
      (persist_ok : seq.reached self.incarnation.timers.persist self.now = ok persistReached)
      (no_persist : planNewTxPersistGuard self unsent mss tsRoom epHolds persistReached = false)
      (no_ka : planNewTxKeepAliveGuard self = false)
      (ack_ok : output.Conn.plan_ack iR iM eR eM self = ok (some p)) :
      PlanNewTxTail self unsent mss tsRoom epHolds (.Segment p)
  | no_ack {persistReached : Bool}
      (persist_ok : seq.reached self.incarnation.timers.persist self.now = ok persistReached)
      (no_persist : planNewTxPersistGuard self unsent mss tsRoom epHolds persistReached = false)
      (no_ka : planNewTxKeepAliveGuard self = false)
      (ack_none : output.Conn.plan_ack iR iM eR eM self = ok none) :
      PlanNewTxTail self unsent mss tsRoom epHolds
        (if waitsWith self unsent then .Held else .Nothing)

/-- What a run of `plan_new_tx` answers. -/
inductive PlanNewTxRun (self : conn.Conn B E) (unsent : U64) (counted : Bool) :
    output.Planned → Prop
  | ecn_hold {out : output.Planned}
      (hold : self.incarnation.ecn.timer_hold = true)
      (ecn_ok : output.Conn.plan_ecn_hold iR iM eR eM self unsent = ok out) :
      PlanNewTxRun self unsent counted out
  | send {mss tsRoom text : U64} {epHolds epRepairing fin : Bool}
      (no_hold : self.incarnation.ecn.timer_hold = false)
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (ts_ok : output.Conn.ts_byte_room iR iM eR eM self = ok tsRoom)
      (ep_holds_ok : output.Conn.ep_holds_new iR iM eR eM self = ok epHolds)
      (ep_rep_ok : output.Conn.ep_repairing iR iM eR eM self = ok epRepairing)
      (can_send : planNewTxCanSend self unsent epHolds epRepairing = true)
      (text_run : PlanNewTxText iR iM eR eM self unsent counted mss tsRoom text)
      (fin_ok : output.Conn.fin_goes iR iM eR eM self text unsent = ok fin)
      (emit : text > 0#u64 ∨ fin = true) :
      PlanNewTxRun self unsent counted (.Segment
        { seq := self.incarnation.send.next, text := text,
          flags := planNewTxFlags unsent text fin })
  | zero_text {mss tsRoom text : U64} {epHolds epRepairing : Bool} {out : output.Planned}
      (no_hold : self.incarnation.ecn.timer_hold = false)
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (ts_ok : output.Conn.ts_byte_room iR iM eR eM self = ok tsRoom)
      (ep_holds_ok : output.Conn.ep_holds_new iR iM eR eM self = ok epHolds)
      (ep_rep_ok : output.Conn.ep_repairing iR iM eR eM self = ok epRepairing)
      (can_send : planNewTxCanSend self unsent epHolds epRepairing = true)
      (text_run : PlanNewTxText iR iM eR eM self unsent counted mss tsRoom text)
      (fin_ok : output.Conn.fin_goes iR iM eR eM self text unsent = ok false)
      (text_zero : ¬ text > 0#u64)
      (tail_run : PlanNewTxTail iR iM eR eM self unsent mss tsRoom epHolds out) :
      PlanNewTxRun self unsent counted out
  | held_by_ep {mss tsRoom : U64} {epHolds epRepairing : Bool} {out : output.Planned}
      (no_hold : self.incarnation.ecn.timer_hold = false)
      (mss_ok : output.Conn.data_mss_cold iR iM eR eM self = ok mss)
      (ts_ok : output.Conn.ts_byte_room iR iM eR eM self = ok tsRoom)
      (ep_holds_ok : output.Conn.ep_holds_new iR iM eR eM self = ok epHolds)
      (ep_rep_ok : output.Conn.ep_repairing iR iM eR eM self = ok epRepairing)
      (cannot_send : planNewTxCanSend self unsent epHolds epRepairing = false)
      (tail_run : PlanNewTxTail iR iM eR eM self unsent mss tsRoom epHolds out) :
      PlanNewTxRun self unsent counted out

/-- `PlanNewTxText` is deterministic. -/
theorem PlanNewTxText.det {self : conn.Conn B E} {unsent : U64} {counted : Bool}
    {mss tsRoom r1 r2 : U64}
    (h1 : PlanNewTxText iR iM eR eM self unsent counted mss tsRoom r1)
    (h2 : PlanNewTxText iR iM eR eM self unsent counted mss tsRoom r2) : r1 = r2 := by
  match h1, h2 with
  | .no_room .., .no_room .. => rfl
  | .no_room (no_room := hn), .direct (has_room := hy) ..
  | .no_room (no_room := hn), .sack_cwnd_full (has_room := hy) ..
  | .no_room (no_room := hn), .sack_capped (has_room := hy) ..
  | .direct (has_room := hy) .., .no_room (no_room := hn)
  | .sack_cwnd_full (has_room := hy) .., .no_room (no_room := hn)
  | .sack_capped (has_room := hy) .., .no_room (no_room := hn) =>
    cases hy.symm.trans hn
  | .direct (sendable_ok := hs1) (raw_ok := hr1) ..,
    .direct (sendable_ok := hs2) (raw_ok := hr2) .. =>
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    rw [hr1, Result.ok.injEq] at hr2; exact hr2
  | .direct (not_fast_sack := hnf) .., .sack_cwnd_full (fast_sack := hf) ..
  | .direct (not_fast_sack := hnf) .., .sack_capped (fast_sack := hf) ..
  | .sack_cwnd_full (fast_sack := hf) .., .direct (not_fast_sack := hnf) ..
  | .sack_capped (fast_sack := hf) .., .direct (not_fast_sack := hnf) .. =>
    cases hf.symm.trans hnf
  | .sack_cwnd_full .., .sack_cwnd_full .. => rfl
  | .sack_cwnd_full (pipe_cwnd_ok := hpc1) (cwnd_room_ok := hcr1) (cwnd_full := hf) ..,
    .sack_capped (pipe_cwnd_ok := hpc2) (cwnd_room_ok := hcr2) (cwnd_ok := hok) ..
  | .sack_capped (pipe_cwnd_ok := hpc2) (cwnd_room_ok := hcr2) (cwnd_ok := hok) ..,
    .sack_cwnd_full (pipe_cwnd_ok := hpc1) (cwnd_room_ok := hcr1) (cwnd_full := hf) .. =>
    rw [hpc1, Result.ok.injEq] at hpc2; subst hpc2
    rw [hcr1, Result.ok.injEq] at hcr2; subst hcr2
    exact absurd hf hok
  | .sack_capped (sendable_ok := hs1) (raw_ok := hr1) (pipe_cwnd_ok := hpc1)
      (pipe_win_ok := hpw1) (pipe_room_ok := hpr1) (capped_ok := hc1) ..,
    .sack_capped (sendable_ok := hs2) (raw_ok := hr2) (pipe_cwnd_ok := hpc2)
      (pipe_win_ok := hpw2) (pipe_room_ok := hpr2) (capped_ok := hc2) .. =>
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hpc1, Result.ok.injEq] at hpc2; subst hpc2
    rw [hpw1, Result.ok.injEq] at hpw2; subst hpw2
    rw [hpr1, Result.ok.injEq] at hpr2; subst hpr2
    rw [hc1, Result.ok.injEq] at hc2; exact hc2

/-- `PlanNewTxTail` is deterministic. -/
theorem PlanNewTxTail.det {self : conn.Conn B E} {unsent mss tsRoom : U64}
    {epHolds : Bool} {r1 r2 : output.Planned}
    (h1 : PlanNewTxTail iR iM eR eM self unsent mss tsRoom epHolds r1)
    (h2 : PlanNewTxTail iR iM eR eM self unsent mss tsRoom epHolds r2) : r1 = r2 := by
  match h1, h2 with
  | .persist_probe (fits_ok := hf1) (min_ok := hm1) ..,
    .persist_probe (fits_ok := hf2) (min_ok := hm2) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rfl
  | .persist_probe (persist_ok := hp1) (persist_guard := hg) ..,
    .keep_alive (persist_ok := hp2) (no_persist := hng) ..
  | .persist_probe (persist_ok := hp1) (persist_guard := hg) ..,
    .ack (persist_ok := hp2) (no_persist := hng) ..
  | .persist_probe (persist_ok := hp1) (persist_guard := hg) ..,
    .no_ack (persist_ok := hp2) (no_persist := hng) ..
  | .keep_alive (persist_ok := hp2) (no_persist := hng) ..,
    .persist_probe (persist_ok := hp1) (persist_guard := hg) ..
  | .ack (persist_ok := hp2) (no_persist := hng) ..,
    .persist_probe (persist_ok := hp1) (persist_guard := hg) ..
  | .no_ack (persist_ok := hp2) (no_persist := hng) ..,
    .persist_probe (persist_ok := hp1) (persist_guard := hg) .. =>
    rw [hp1, Result.ok.injEq] at hp2; subst hp2; rw [hg] at hng; cases hng
  | .keep_alive (ka_seq := hk1) .., .keep_alive (ka_seq := hk2) .. =>
    rw [hk1, Result.ok.injEq] at hk2; subst hk2; rfl
  | .keep_alive (ka_guard := hg) .., .ack (no_ka := hnk) ..
  | .keep_alive (ka_guard := hg) .., .no_ack (no_ka := hnk) ..
  | .ack (no_ka := hnk) .., .keep_alive (ka_guard := hg) ..
  | .no_ack (no_ka := hnk) .., .keep_alive (ka_guard := hg) .. =>
    rw [hg] at hnk; cases hnk
  | .ack (ack_ok := ha1) .., .ack (ack_ok := ha2) .. =>
    rw [ha1, Result.ok.injEq, Option.some.injEq] at ha2; subst ha2; rfl
  | .ack (ack_ok := ha1) .., .no_ack (ack_none := ha2) ..
  | .no_ack (ack_none := ha2) .., .ack (ack_ok := ha1) .. =>
    rw [ha1, Result.ok.injEq] at ha2; cases ha2
  | .no_ack .., .no_ack .. => rfl

/-- `PlanNewTxRun` is deterministic. -/
theorem PlanNewTxRun.det {self : conn.Conn B E} {unsent : U64} {counted : Bool}
    {r1 r2 : output.Planned}
    (h1 : PlanNewTxRun iR iM eR eM self unsent counted r1)
    (h2 : PlanNewTxRun iR iM eR eM self unsent counted r2) : r1 = r2 := by
  match h1, h2 with
  | .ecn_hold (ecn_ok := he1) .., .ecn_hold (ecn_ok := he2) .. =>
    rw [he1, Result.ok.injEq] at he2; exact he2
  | .ecn_hold (hold := hh) .., .send (no_hold := hnh) ..
  | .ecn_hold (hold := hh) .., .zero_text (no_hold := hnh) ..
  | .ecn_hold (hold := hh) .., .held_by_ep (no_hold := hnh) ..
  | .send (no_hold := hnh) .., .ecn_hold (hold := hh) ..
  | .zero_text (no_hold := hnh) .., .ecn_hold (hold := hh) ..
  | .held_by_ep (no_hold := hnh) .., .ecn_hold (hold := hh) .. =>
    rw [hh] at hnh; cases hnh
  | .send (mss_ok := hm1) (ts_ok := ht1) (text_run := htr1) (fin_ok := hf1) ..,
    .send (mss_ok := hm2) (ts_ok := ht2) (text_run := htr2) (fin_ok := hf2) .. =>
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    obtain rfl := PlanNewTxText.det iR iM eR eM htr1 htr2
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rfl
  | .send (mss_ok := hm1) (ts_ok := ht1) (text_run := htr1) (fin_ok := hf1) (emit := he) ..,
    .zero_text (mss_ok := hm2) (ts_ok := ht2) (text_run := htr2) (fin_ok := hf2)
      (text_zero := htz) ..
  | .zero_text (mss_ok := hm2) (ts_ok := ht2) (text_run := htr2) (fin_ok := hf2)
      (text_zero := htz) ..,
    .send (mss_ok := hm1) (ts_ok := ht1) (text_run := htr1) (fin_ok := hf1) (emit := he) .. =>
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    obtain rfl := PlanNewTxText.det iR iM eR eM htr1 htr2
    rw [hf1, Result.ok.injEq] at hf2; subst hf2
    rcases he with hpos | hfalse
    · exact absurd hpos htz
    · cases hfalse
  | .send (ep_holds_ok := he1) (ep_rep_ok := hr1) (can_send := hc) ..,
    .held_by_ep (ep_holds_ok := he2) (ep_rep_ok := hr2) (cannot_send := hnc) ..
  | .zero_text (ep_holds_ok := he1) (ep_rep_ok := hr1) (can_send := hc) ..,
    .held_by_ep (ep_holds_ok := he2) (ep_rep_ok := hr2) (cannot_send := hnc) ..
  | .held_by_ep (ep_holds_ok := he2) (ep_rep_ok := hr2) (cannot_send := hnc) ..,
    .send (ep_holds_ok := he1) (ep_rep_ok := hr1) (can_send := hc) ..
  | .held_by_ep (ep_holds_ok := he2) (ep_rep_ok := hr2) (cannot_send := hnc) ..,
    .zero_text (ep_holds_ok := he1) (ep_rep_ok := hr1) (can_send := hc) .. =>
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hc] at hnc; cases hnc
  | .zero_text (mss_ok := hm1) (ts_ok := ht1) (ep_holds_ok := he1) (tail_run := htr1) ..,
    .zero_text (mss_ok := hm2) (ts_ok := ht2) (ep_holds_ok := he2) (tail_run := htr2) .. =>
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rw [he1, Result.ok.injEq] at he2; subst he2
    exact PlanNewTxTail.det iR iM eR eM htr1 htr2
  | .held_by_ep (mss_ok := hm1) (ts_ok := ht1) (ep_holds_ok := he1) (tail_run := htr1) ..,
    .held_by_ep (mss_ok := hm2) (ts_ok := ht2) (ep_holds_ok := he2) (tail_run := htr2) .. =>
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rw [he1, Result.ok.injEq] at he2; subst he2
    exact PlanNewTxTail.det iR iM eR eM htr1 htr2

private theorem with_recovery_eq (c : conn.Conn B E) (r : congestion.Recovery)
    (hr : c.incarnation.congestion.recovery = r) :
    { c with incarnation := { c.incarnation with
      congestion := { c.incarnation.congestion with recovery := r } } } = c := by
  rw [← hr]

private theorem persistGuard_eq (self : conn.Conn B E) (unsent mss tsRoom : U64)
    (epHolds persistReached : Bool) :
    ((((((¬ (planNewTxInFast self && epHolds)) && persistReached) &&
      (self.incarnation.send.max = self.incarnation.send.una)) &&
      (unsent > 0#u64)) && (mss > 0#u64)) && (tsRoom > 0#u64)) =
      planNewTxPersistGuard self unsent mss tsRoom epHolds persistReached := rfl

private theorem keepAliveGuard_eq (self : conn.Conn B E) :
    (((match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) &&
      (self.incarnation.send.max = self.incarnation.send.una)) &&
      (¬ self.incarnation.ack_owed)) = planNewTxKeepAliveGuard self := rfl

private theorem with_send_recovery_repair_eq (c : conn.Conn B E)
    (s : conn.Sending) (r : congestion.Recovery) (rp : congestion.Repair)
    (hs : c.incarnation.send = s)
    (hr : c.incarnation.congestion.recovery = r)
    (hrp : c.incarnation.congestion.repair = rp) :
    { c with incarnation := { c.incarnation with
      send := s,
      congestion := { c.incarnation.congestion with recovery := r, repair := rp } } } = c := by
  rw [← hs, ← hr, ← hrp]

private def textBody (self : conn.Conn B E) (unsent : U64) (counted : Bool)
    (mss tsRoom : U64) : Result (conn.Sending × congestion.Repair × U64) :=
  if (unsent > 0#u64) && (tsRoom > 0#u64)
  then
    do
    let sendable ←
      if counted
      then output.Conn.sendable_counted iR iM eR eM self unsent mss
      else output.Conn.sendable_unsent iR iM eR eM self unsent mss
    let raw ← seq.min64 sendable tsRoom
    let (r2, b2) ←
      match self.incarnation.congestion.repair with
      | congestion.Repair.Partial => ok (congestion.Repair.Partial, false)
      | congestion.Repair.Sack => ok (congestion.Repair.Sack, true)
    let (s1, i) ←
      if planNewTxInFast self && b2
      then
        do
        let pipe_cwnd ←
          seq.sub0 self.incarnation.congestion.cwnd self.incarnation.send_cold.sack_resent
        let pipe_win ← seq.min64 self.incarnation.send.window pipe_cwnd
        let i1 ← lift (core.num.U64.saturating_add self.incarnation.send.una pipe_win)
        let pipe_room ← seq.sub0 i1 self.incarnation.send.next
        let i2 ← lift (core.num.U64.saturating_add self.incarnation.send.una pipe_cwnd)
        let cwnd_room ← seq.sub0 i2 self.incarnation.send.next
        let i3 ←
          if cwnd_room < self.incarnation.congestion.mss
          then ok 0#u64
          else seq.min64 raw pipe_room
        ok (self.incarnation.send, i3)
      else ok (self.incarnation.send, raw)
    ok (s1, r2, i)
  else
    ok (self.incarnation.send, self.incarnation.congestion.repair, 0#u64)

private def tailBody (self c : conn.Conn B E) (s : conn.Sending)
    (unsent mss tsRoom : U64) (epHolds : Bool) : Result output.Planned := do
  let b2 ← seq.reached self.incarnation.timers.persist self.now
  if (((((¬ (planNewTxInFast self && epHolds)) && b2) && (s.max = s.una)) &&
    (unsent > 0#u64)) && (mss > 0#u64)) && (tsRoom > 0#u64)
  then
    let i ← output.Conn.fits iR iM eR eM c unsent mss
    let fits ← seq.min64 i tsRoom
    let i1 ← lift (arrive.ACK ||| arrive.PSH)
    if fits > 0#u64
    then ok (output.Planned.Segment { seq := s.next, text := fits, flags := i1 })
    else ok (output.Planned.Segment { seq := s.next, text := 1#u64, flags := i1 })
  else
    let b3 ←
      match self.incarnation.keep_alive_owed with
      | conn.KeepAlive.No => ok false
      | conn.KeepAlive.Owed => ok true
    if (b3 && (s.max = s.una)) && (¬ self.incarnation.ack_owed)
    then
      let i ← s.next - 1#u64
      ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
    else
      let o ← output.Conn.plan_ack iR iM eR eM c
      match o with
      | none =>
        if unsent > 0#u64
        then ok output.Planned.Held
        else
          let b4 ← output.Conn.fin_unsent iR iM eR eM c
          if b4
          then ok output.Planned.Held
          else ok output.Planned.Nothing
      | some p => ok (output.Planned.Segment p)

private def body (self : conn.Conn B E) (unsent : U64) (counted : Bool) :
    Result output.Planned := do
  if self.incarnation.ecn.timer_hold
  then output.Conn.plan_ecn_hold iR iM eR eM self unsent
  else
    let mss ← output.Conn.data_mss_cold iR iM eR eM self
    let ts_room ← output.Conn.ts_byte_room iR iM eR eM self
    let ep_holds ← output.Conn.ep_holds_new iR iM eR eM self
    let ep_rep ← output.Conn.ep_repairing iR iM eR eM self
    if planNewTxCanSend self unsent ep_holds ep_rep
    then
      let (s, r1, text) ← textBody iR iM eR eM self unsent counted mss ts_room
      let fin ←
        output.Conn.fin_goes iR iM eR eM
          { self with incarnation := { self.incarnation with
            send := s,
            congestion := { self.incarnation.congestion with
              recovery := self.incarnation.congestion.recovery, repair := r1 } } }
          text unsent
      if (text > 0#u64) || fin
      then
        let flags ←
          if (text > 0#u64) && (text >= unsent)
          then ok (arrive.ACK ||| arrive.PSH)
          else ok arrive.ACK
        if fin
        then
          let flags1 ← lift (flags ||| arrive.FIN)
          ok (output.Planned.Segment { seq := s.next, text, flags := flags1 })
        else ok (output.Planned.Segment { seq := s.next, text, flags })
      else
        tailBody iR iM eR eM self
          { self with incarnation := { self.incarnation with
            send := s,
            congestion := { self.incarnation.congestion with
              recovery := self.incarnation.congestion.recovery, repair := r1 } } }
          s unsent mss ts_room ep_holds
    else
      tailBody iR iM eR eM self self self.incarnation.send unsent mss ts_room ep_holds

private theorem plan_new_tx_body (self : conn.Conn B E) (unsent : U64) (counted : Bool) :
    output.Conn.plan_new_tx iR iM eR eM self unsent counted =
      body iR iM eR eM self unsent counted := by
  unfold output.Conn.plan_new_tx body textBody tailBody planNewTxCanSend planNewTxInFast
  cases hrec : self.incarnation.congestion.recovery <;>
    (simp only [bind_ok, uncurry_apply_pair, with_recovery_eq self _ hrec]; try rfl)

private theorem textBody_to_run {self : conn.Conn B E} {unsent : U64} {counted : Bool}
    {mss tsRoom : U64} {s : conn.Sending} {rp : congestion.Repair} {text : U64}
    (h : textBody iR iM eR eM self unsent counted mss tsRoom = ok (s, rp, text)) :
    s = self.incarnation.send ∧ rp = self.incarnation.congestion.repair ∧
      PlanNewTxText iR iM eR eM self unsent counted mss tsRoom text := by
  unfold textBody at h
  cases hroom : planNewTxHasRoom unsent tsRoom with
  | false =>
    have hroom' : ((unsent > 0#u64) && (tsRoom > 0#u64)) = false := hroom
    simp only [hroom', Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, hrp⟩ := Prod.mk.inj (Library.ok_inj h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrp
    exact ⟨rfl, rfl, .no_room hroom⟩
  | true =>
    have hroom' : ((unsent > 0#u64) && (tsRoom > 0#u64)) = true := hroom
    simp only [hroom', ↓reduceIte] at h
    obtain ⟨sendable, hsend, h1⟩ := Library.bind_ok_inv h
    obtain ⟨raw, hraw, h2⟩ := Library.bind_ok_inv h1
    have hrep_step : (match self.incarnation.congestion.repair with
        | congestion.Repair.Partial => ok (congestion.Repair.Partial, false)
        | congestion.Repair.Sack => ok (congestion.Repair.Sack, true)) =
        ok (self.incarnation.congestion.repair, planNewTxInSack self) := by
      cases hrp : self.incarnation.congestion.repair <;> simp [planNewTxInSack, hrp]
    rw [hrep_step, bind_ok] at h2
    simp only [uncurry_apply_pair] at h2
    cases hfs : planNewTxInFast self && planNewTxInSack self with
    | false =>
      simp only [hfs, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at h2
      obtain ⟨rfl, hrp⟩ := Prod.mk.inj (Library.ok_inj h2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrp
      exact ⟨rfl, rfl, .direct hroom hsend hraw hfs⟩
    | true =>
      simp only [hfs, ↓reduceIte] at h2
      obtain ⟨⟨s1, i⟩, hsi, hret⟩ := Library.bind_ok_inv h2
      simp only [uncurry_apply_pair] at hret
      obtain ⟨rfl, hrp⟩ := Prod.mk.inj (Library.ok_inj hret)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrp
      obtain ⟨pipeCwnd, hpc, hsi1⟩ := Library.bind_ok_inv hsi
      obtain ⟨pipeWin, hpw, hsi2⟩ := Library.bind_ok_inv hsi1
      simp only [lift, bind_ok] at hsi2
      obtain ⟨pipeRoom, hpr, hsi3⟩ := Library.bind_ok_inv hsi2
      obtain ⟨cwndRoom, hcr, hsi4⟩ := Library.bind_ok_inv hsi3
      obtain ⟨i3, hi3, hsi5⟩ := Library.bind_ok_inv hsi4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hsi5)
      by_cases hfull : cwndRoom < self.incarnation.congestion.mss
      · simp only [hfull, ↓reduceIte, Result.ok.injEq] at hi3
        subst hi3
        exact ⟨rfl, rfl, .sack_cwnd_full hroom hsend hraw hfs hpc hpw hpr hcr hfull⟩
      · simp only [hfull, ↓reduceIte] at hi3
        exact ⟨rfl, rfl, .sack_capped hroom hsend hraw hfs hpc hpw hpr hcr hfull hi3⟩

private theorem textBody_of_run {self : conn.Conn B E} {unsent : U64} {counted : Bool}
    {mss tsRoom text : U64}
    (run : PlanNewTxText iR iM eR eM self unsent counted mss tsRoom text) :
    textBody iR iM eR eM self unsent counted mss tsRoom =
      ok (self.incarnation.send, self.incarnation.congestion.repair, text) := by
  unfold textBody
  have hrep_step : (match self.incarnation.congestion.repair with
      | congestion.Repair.Partial => ok (congestion.Repair.Partial, false)
      | congestion.Repair.Sack => ok (congestion.Repair.Sack, true)) =
      ok (self.incarnation.congestion.repair, planNewTxInSack self) := by
    cases hrp : self.incarnation.congestion.repair <;> simp [planNewTxInSack, hrp]
  match run with
  | .no_room (no_room := hroom) =>
    have hroom' : ((unsent > 0#u64) && (tsRoom > 0#u64)) = false := hroom
    simp only [hroom', Bool.false_eq_true, ↓reduceIte]
  | .direct (has_room := hroom) (sendable_ok := hsend) (raw_ok := hraw)
      (not_fast_sack := hnfs) =>
    have hroom' : ((unsent > 0#u64) && (tsRoom > 0#u64)) = true := hroom
    simp only [hroom', ↓reduceIte]
    rw [hsend, bind_ok, hraw, bind_ok, hrep_step, bind_ok]
    simp only [uncurry_apply_pair]
    simp only [hnfs, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  | .sack_cwnd_full (has_room := hroom) (sendable_ok := hsend) (raw_ok := hraw)
      (fast_sack := hfs) (pipe_cwnd_ok := hpc) (pipe_win_ok := hpw)
      (pipe_room_ok := hpr) (cwnd_room_ok := hcr) (cwnd_full := hfull) =>
    have hroom' : ((unsent > 0#u64) && (tsRoom > 0#u64)) = true := hroom
    simp only [hroom', ↓reduceIte]
    rw [hsend, bind_ok, hraw, bind_ok, hrep_step, bind_ok]
    simp only [uncurry_apply_pair]
    simp only [hfs, ↓reduceIte]
    rw [hpc, bind_ok, hpw, bind_ok]
    simp only [lift, bind_ok]
    rw [hpr, bind_ok, hcr, bind_ok]
    simp only [hfull, ↓reduceIte, bind_ok, uncurry_apply_pair]
  | .sack_capped (has_room := hroom) (sendable_ok := hsend) (raw_ok := hraw)
      (fast_sack := hfs) (pipe_cwnd_ok := hpc) (pipe_win_ok := hpw)
      (pipe_room_ok := hpr) (cwnd_room_ok := hcr) (cwnd_ok := hok)
      (capped_ok := hcap) =>
    have hroom' : ((unsent > 0#u64) && (tsRoom > 0#u64)) = true := hroom
    simp only [hroom', ↓reduceIte]
    rw [hsend, bind_ok, hraw, bind_ok, hrep_step, bind_ok]
    simp only [uncurry_apply_pair]
    simp only [hfs, ↓reduceIte]
    rw [hpc, bind_ok, hpw, bind_ok]
    simp only [lift, bind_ok]
    rw [hpr, bind_ok, hcr, bind_ok]
    simp only [hok, ↓reduceIte]
    rw [hcap, bind_ok, bind_ok]
    simp only [uncurry_apply_pair]

private theorem tailBody_to_run {self : conn.Conn B E} {unsent mss tsRoom : U64}
    {epHolds : Bool} {out : output.Planned}
    (h : tailBody iR iM eR eM self self self.incarnation.send unsent mss tsRoom epHolds = ok out) :
    PlanNewTxTail iR iM eR eM self unsent mss tsRoom epHolds out := by
  unfold tailBody at h
  obtain ⟨persistReached, hper, h1⟩ := Library.bind_ok_inv h
  rw [persistGuard_eq] at h1
  cases hp : planNewTxPersistGuard self unsent mss tsRoom epHolds persistReached with
  | true =>
    simp only [hp, ↓reduceIte] at h1
    obtain ⟨fit, hfit, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨fits, hfits, h3⟩ := Library.bind_ok_inv h2
    simp only [lift, bind_ok] at h3
    by_cases hpos : fits > 0#u64
    · simp only [hpos, ↓reduceIte, Result.ok.injEq] at h3
      subst h3
      simpa [hpos] using PlanNewTxTail.persist_probe hper hp hfit hfits
    · simp only [hpos, ↓reduceIte, Result.ok.injEq] at h3
      subst h3
      simpa [hpos] using PlanNewTxTail.persist_probe hper hp hfit hfits
  | false =>
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at h1
    have hka_step : (match self.incarnation.keep_alive_owed with
        | .No => ok false | .Owed => ok true) =
        ok (match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) := by
      cases self.incarnation.keep_alive_owed <;> rfl
    rw [hka_step, bind_ok, keepAliveGuard_eq] at h1
    cases hka : planNewTxKeepAliveGuard self with
    | true =>
      simp only [hka, ↓reduceIte] at h1
      obtain ⟨kaSeq, hks, hret⟩ := Library.bind_ok_inv h1
      have hout := Library.ok_inj hret
      subst hout
      exact .keep_alive hper hp hka hks
    | false =>
      simp only [hka, Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨o, ho, hret⟩ := Library.bind_ok_inv h1
      cases o with
      | some p =>
        have hout := Library.ok_inj hret
        subst hout
        exact .ack hper hp hka ho
      | none =>
        rw [held_or_nothing_eq, Result.ok.injEq] at hret
        subst hret
        exact .no_ack hper hp hka ho

private theorem tailBody_of_run {self : conn.Conn B E} {unsent mss tsRoom : U64}
    {epHolds : Bool} {out : output.Planned}
    (run : PlanNewTxTail iR iM eR eM self unsent mss tsRoom epHolds out) :
    tailBody iR iM eR eM self self self.incarnation.send unsent mss tsRoom epHolds = ok out := by
  unfold tailBody
  have hka_step : (match self.incarnation.keep_alive_owed with
      | .No => ok false | .Owed => ok true) =
      ok (match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) := by
    cases self.incarnation.keep_alive_owed <;> rfl
  match run with
  | .persist_probe (fits := fits)
      (persist_ok := hper) (persist_guard := hp) (fits_ok := hfit) (min_ok := hfits) =>
    rw [hper, bind_ok, persistGuard_eq]
    simp only [hp, ↓reduceIte]
    rw [hfit, bind_ok, hfits, bind_ok]
    simp only [lift, bind_ok]
    by_cases hpos : fits > 0#u64 <;> simp only [hpos, ↓reduceIte]
  | .keep_alive
      (persist_ok := hper) (no_persist := hp) (ka_guard := hka) (ka_seq := hks) =>
    rw [hper, bind_ok, persistGuard_eq]
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    rw [hka_step, bind_ok, keepAliveGuard_eq]
    simp only [hka, ↓reduceIte]
    rw [hks, bind_ok]
  | .ack
      (persist_ok := hper) (no_persist := hp) (no_ka := hka) (ack_ok := ho) =>
    rw [hper, bind_ok, persistGuard_eq]
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    rw [hka_step, bind_ok, keepAliveGuard_eq]
    simp only [hka, Bool.false_eq_true, ↓reduceIte]
    rw [ho, bind_ok]
  | .no_ack
      (persist_ok := hper) (no_persist := hp) (no_ka := hka) (ack_none := ho) =>
    rw [hper, bind_ok, persistGuard_eq]
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    rw [hka_step, bind_ok, keepAliveGuard_eq]
    simp only [hka, Bool.false_eq_true, ↓reduceIte]
    rw [ho, bind_ok]
    exact held_or_nothing_eq iR iM eR eM self unsent

theorem plan_new_tx_to_run {self : conn.Conn B E} {unsent : U64} {counted : Bool}
    {out : output.Planned}
    (h : output.Conn.plan_new_tx iR iM eR eM self unsent counted = ok out) :
    PlanNewTxRun iR iM eR eM self unsent counted out := by
  rw [plan_new_tx_body] at h
  unfold body at h
  cases hhold : self.incarnation.ecn.timer_hold with
  | true =>
    simp only [hhold, ↓reduceIte] at h
    exact .ecn_hold hhold h
  | false =>
    simp only [hhold, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨mss, hmss, h1⟩ := Library.bind_ok_inv h
    obtain ⟨tsRoom, hts, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨epHolds, heph, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨epRepairing, hepr, h4⟩ := Library.bind_ok_inv h3
    cases hcan : planNewTxCanSend self unsent epHolds epRepairing with
    | false =>
      simp only [hcan, Bool.false_eq_true, ↓reduceIte] at h4
      exact .held_by_ep hhold hmss hts heph hepr hcan (tailBody_to_run iR iM eR eM h4)
    | true =>
      simp only [hcan, ↓reduceIte] at h4
      obtain ⟨⟨s, rp, text⟩, htext_m, h5⟩ := Library.bind_ok_inv h4
      simp only [uncurry_apply_pair] at h5
      obtain ⟨rfl, rfl, htext_run⟩ := textBody_to_run iR iM eR eM htext_m
      simp only [with_send_recovery_repair_eq self self.incarnation.send
        self.incarnation.congestion.recovery self.incarnation.congestion.repair rfl rfl rfl] at h5
      obtain ⟨fin, hfin, h6⟩ := Library.bind_ok_inv h5
      cases hemit : (decide (text > 0#u64) || fin) with
      | true =>
        have hemit' : ((text > 0#u64) || fin) = true := hemit
        simp only [hemit', ↓reduceIte] at h6
        have hfl_step : (if (text > 0#u64) && (text >= unsent) then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) =
            ok (if (text > 0#u64) && (text >= unsent) then arrive.ACK ||| arrive.PSH else arrive.ACK) := by
          split <;> rfl
        rw [hfl_step, bind_ok] at h6
        have hemitProp : text > 0#u64 ∨ fin = true := by
          simpa [Bool.or_eq_true, decide_eq_true_eq] using hemit
        cases fin with
        | true =>
          simp only [↓reduceIte, lift, bind_ok, Result.ok.injEq] at h6
          subst h6
          simpa [planNewTxFlags] using
            PlanNewTxRun.send hhold hmss hts heph hepr hcan htext_run hfin hemitProp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h6
          subst h6
          simpa [planNewTxFlags] using
            PlanNewTxRun.send hhold hmss hts heph hepr hcan htext_run hfin hemitProp
      | false =>
        have hemit' : ((text > 0#u64) || fin) = false := hemit
        simp only [hemit', Bool.false_eq_true, ↓reduceIte] at h6
        obtain ⟨hnotpos, hfinfalse⟩ := Bool.or_eq_false_iff.mp hemit
        rw [decide_eq_false_iff_not] at hnotpos
        rw [hfinfalse] at hfin
        exact .zero_text hhold hmss hts heph hepr hcan htext_run hfin hnotpos
          (tailBody_to_run iR iM eR eM h6)

theorem plan_new_tx_of_run {self : conn.Conn B E} {unsent : U64} {counted : Bool}
    {out : output.Planned}
    (run : PlanNewTxRun iR iM eR eM self unsent counted out) :
    output.Conn.plan_new_tx iR iM eR eM self unsent counted = ok out := by
  rw [plan_new_tx_body]
  unfold body
  match run with
  | .ecn_hold (hold := hhold) (ecn_ok := hecn) =>
    simp only [hhold, ↓reduceIte]
    exact hecn
  | .send (text := text) (fin := fin) (no_hold := hhold) (mss_ok := hmss) (ts_ok := hts)
      (ep_holds_ok := heph) (ep_rep_ok := hepr) (can_send := hcan)
      (text_run := htext_run) (fin_ok := hfin) (emit := hemit) =>
    simp only [hhold, Bool.false_eq_true, ↓reduceIte]
    rw [hmss, bind_ok, hts, bind_ok, heph, bind_ok, hepr, bind_ok]
    simp only [hcan, ↓reduceIte]
    rw [textBody_of_run iR iM eR eM htext_run, bind_ok]
    simp only [uncurry_apply_pair]
    simp only [with_send_recovery_repair_eq self self.incarnation.send
      self.incarnation.congestion.recovery self.incarnation.congestion.repair rfl rfl rfl]
    rw [hfin, bind_ok]
    have hemit' : ((text > 0#u64) || fin) = true := by
      rw [Bool.or_eq_true, decide_eq_true_eq]
      exact hemit
    simp only [hemit', ↓reduceIte]
    have hfl_step : (if (text > 0#u64) && (text >= unsent) then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) =
        ok (if (text > 0#u64) && (text >= unsent) then arrive.ACK ||| arrive.PSH else arrive.ACK) := by
      split <;> rfl
    rw [hfl_step, bind_ok]
    cases fin with
    | true => simp only [↓reduceIte, lift, bind_ok, planNewTxFlags]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, planNewTxFlags]
  | .zero_text (text := text) (no_hold := hhold) (mss_ok := hmss) (ts_ok := hts)
      (ep_holds_ok := heph) (ep_rep_ok := hepr) (can_send := hcan)
      (text_run := htext_run) (fin_ok := hfin) (text_zero := htz) (tail_run := htail) =>
    simp only [hhold, Bool.false_eq_true, ↓reduceIte]
    rw [hmss, bind_ok, hts, bind_ok, heph, bind_ok, hepr, bind_ok]
    simp only [hcan, ↓reduceIte]
    rw [textBody_of_run iR iM eR eM htext_run, bind_ok]
    simp only [uncurry_apply_pair]
    simp only [with_send_recovery_repair_eq self self.incarnation.send
      self.incarnation.congestion.recovery self.incarnation.congestion.repair rfl rfl rfl]
    rw [hfin, bind_ok]
    have hemit' : ((text > 0#u64) || false) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨htz, rfl⟩
    simp only [hemit', Bool.false_eq_true, ↓reduceIte]
    exact tailBody_of_run iR iM eR eM htail
  | .held_by_ep (no_hold := hhold) (mss_ok := hmss) (ts_ok := hts)
      (ep_holds_ok := heph) (ep_rep_ok := hepr) (cannot_send := hcan) (tail_run := htail) =>
    simp only [hhold, Bool.false_eq_true, ↓reduceIte]
    rw [hmss, bind_ok, hts, bind_ok, heph, bind_ok, hepr, bind_ok]
    simp only [hcan, Bool.false_eq_true, ↓reduceIte]
    exact tailBody_of_run iR iM eR eM htail

/-- The effect lemma of `plan_new_tx`, the only proof that unfolds it. -/
theorem plan_new_tx_effect (self : conn.Conn B E) (unsent : U64) (counted : Bool)
    (out : output.Planned) :
    output.Conn.plan_new_tx iR iM eR eM self unsent counted = ok out ↔
      PlanNewTxRun iR iM eR eM self unsent counted out :=
  ⟨plan_new_tx_to_run iR iM eR eM, plan_new_tx_of_run iR iM eR eM⟩

end TcpEffect

import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Alive.HeardOff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGo (tailEcn ecnB tailOwes IdleClauses IdleView heard_on_clauses)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoTailAny

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # The receive tail of a CLOSING or LAST-ACK arrival, any segment past the ACK check (`TcpLayerTopCloseArriveClosingGoTailAny`)

RFC 9293 section 3.10.7.4. `TcpLayerTopCloseArriveClosingGoTail.close_tail_keep` reads the
receive tail of an acceptable segment without a FIN on a row the ACK left in TIME-WAIT. This
module reads the two other cases from the same translated steps:

* a segment outside the window with the zero-window allowance (first check: "If the RCV.WND is
  zero, no segments will be acceptable, but special allowance should be made to accept valid
  ACKs, URGs, and RSTs"): `note_timestamp` and the CE mark are skipped and the row owes an ACK;
* a FIN on a row the ACK just moved to TIME-WAIT (eighth check, TIME-WAIT STATE: "Remain in the
  TIME-WAIT state. Restart the 2 MSL time-wait timeout."): `arrive_fin` re-enters TIME-WAIT at
  the row's clock.

* `TcpLayerTopDataGeneralGo.aogw_go_tail_shape` (in `TcpLayerTopDataGeneralOpenBranch`, below
  the ESTABLISHED slice that also reads it): the final row exact.
* `pre_text_shape_any`: `TcpLayerTopCloseArriveClosingGoTail.pre_text_shape` for any receive test
  result.
* `arrive_text_closing_any`: `TcpLayerTopCloseArriveClosingGoTail.arrive_text_closing` with a FIN
  on a TIME-WAIT row.
* `close_tail_any`: the final row's clock, RTT, retransmission, reopen, send, agreed and idle
  fields and its timers, for every case.
-/

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

private theorem tailEcn_shape (c : conn.Conn B E) (sg : arrive.Seg) :
    tailEcn c sg = { c.ecn with ece_owed := (tailEcn c sg).ece_owed } := by
  unfold tailEcn
  cases (TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) <;> rfl

private theorem ecn_self {x y : conn.EcnState} {b : Bool} (h : x = { y with ece_owed := b }) :
    x = { y with ece_owed := x.ece_owed } := by
  subst h; rfl

private theorem recvCold_self {x y : conn.RecvCold} {t : U64} (h : x = { y with ts_recent_at := t }) :
    x = { y with ts_recent_at := x.ts_recent_at } := by
  subst h; rfl

/-- `TcpLayerTopCloseArriveClosingGoTail.arrive_text_closing` with a FIN on a TIME-WAIT row
too (RFC 9293 section 3.10.7.4, eighth check, TIME-WAIT STATE: "Remain in the TIME-WAIT
state. Restart the 2 MSL time-wait timeout."): `arrive_fin` re-enters TIME-WAIT at the row's
clock and owes an ACK. `arrive_text` on a CLOSING, LAST-ACK or TIME-WAIT row after the peer's FIN
(RFC 9293 section 3.10.7.4, seventh check: "Ignore the segment text"), the
segment without a FIN when the row is in TIME-WAIT: the row as it was, or,
with a FIN (a duplicate of the peer's, eighth check: "Remain in the CLOSING
state", "Remain in the LAST-ACK state"), the row owing an ACK. -/
theorem arrive_text_closing_any (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨
      c.state = .TimeWait)
    (hfin : c.recv.fin = true)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      (final = c ∨ final = { c with incarnation.ack_owed := true } ∨
        (c.state = .TimeWait ∧ ∃ tm : conn.Timers,
          final = { c with
            incarnation.state := .TimeWait, changed := true, incarnation.ack_owed := true,
            incarnation.timers := tm,
            incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
            incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
          tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
          tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
          tm.wake = tm.time_wait)) := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rcases hst with h | h | h | h <;> rw [h]
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨position, lifted, positionValue⟩ := ok_of_spec
    (lift_seq_spec c.recv.next seg.seq (by rw [limit] at bounded; omega))
  have positionBound : position.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨textPosition, added, _⟩ := add_ok position
    (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; rw [limit] at bounded; omega)
  have pending : ∃ next : conn.Conn B E,
      (if (seg.flags &&& arrive.FIN) != 0#u8 then
        if c.recv.fin || (c.recv.next < c.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM c
        else ok { c with incarnation.ack_owed := true }
       else ok c) = ok next ∧ (next = c ∨ next = { c with incarnation.ack_owed := true } ∨
        (c.state = .TimeWait ∧ ∃ tm : conn.Timers,
          next = { c with
            incarnation.state := .TimeWait, changed := true, incarnation.ack_owed := true,
            incarnation.timers := tm,
            incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
            incarnation.tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
          tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
          tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
          tm.wake = tm.time_wait)) := by
    obtain ⟨c', hrun, hdup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · by_cases htw : c.incarnation.state = .TimeWait
      · exact ⟨c', by simp only [fin, hfin, Bool.true_or, ↓reduceIte, hrun],
          Or.inr (Or.inr ⟨htw, (hdup hfin).1 htw⟩)⟩
      · exact ⟨c', by simp only [fin, hfin, Bool.true_or, ↓reduceIte, hrun],
          Or.inr (Or.inl ((hdup hfin).2 htw))⟩
    · exact ⟨c, by simp only [fin, Bool.false_eq_true, ↓reduceIte], Or.inl rfl⟩
  obtain ⟨next, pendingRun, hform⟩ := pending
  have execute : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if next.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM next else ok next) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (c.state, false))).trans ?_
    · exact stateRead
    simp only [bind_ok, uncurry_apply_pair, lifted, TcpLayerTopCloseArriveSpec.arrive_has_spec, lift,
      added, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have unchanged : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := by
      cases c; rfl
    simp only [unchanged, bind_ok, Bool.and_true, pendingRun]
  have hnext : next.recv.next = c.recv.next := by
    rcases hform with h | h | ⟨-, tm, h, -⟩ <;> subst h <;> rfl
  have hnr : ¬ (next.recv.next >= seq.LIMIT) := by
    rw [hnext]; intro h
    have : seq.LIMIT.val ≤ c.recv.next.val := h
    omega
  exact ⟨next, by rw [execute]; simp only [hnr, ↓reduceIte], hform⟩

#print axioms arrive_text_closing_any

/-- The pre-text steps of the `Go` tail (`TcpLayerTopDataGeneralGo.aogw_go_tail`
on an acceptable segment): `heard` on the ACK check's row `c2`, then
`note_timestamp` when Timestamps are on, then the ECN steps (RFC 3168: <CWR>
clears the ECN-Echo debt, an IP CE mark sets it). The row `c5` they leave is
`c2` but for the keep-alive and idle bookkeeping, the timestamp recorded, the
ECN-Echo debt and the cold mask; its retransmission, delayed-ACK, TIME-WAIT and
persist timers are `c2`'s and its wake time is exact or its timers are
`c2`'s; the cold mask stays sound with `c2`'s deferred bit; with idle off the
idle timer, its deadlines and the keep-alive state are `c2`'s, with idle on
the idle-timer clauses hold (`heard_on_clauses`). -/
theorem pre_text_shape_any {c2 c3 c4 c5 : conn.Conn B E} {sg : arrive.Seg} {ce isAcc : Bool}
    (hnext : c2.recv.next.val < seq.LIMIT.val)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : isAcc = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : (isAcc = true → c3.agreed.stamps = .Off) → c4 = c3)
    (hc5a : isAcc = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (isAcc = true → ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
    c5 = { c2 with
      incarnation := { c2.incarnation with
        keep_alive_owed := c5.incarnation.keep_alive_owed
        probes_unanswered := c5.incarnation.probes_unanswered
        last_heard := c5.incarnation.last_heard
        keep_alive_from := c5.incarnation.keep_alive_from
        last_keep_alive := c5.incarnation.last_keep_alive
        timers := c5.incarnation.timers
        keep_alive_at := c5.incarnation.keep_alive_at
        user_timeout_at := c5.incarnation.user_timeout_at
        ts_recent := c5.incarnation.ts_recent
        recv_cold := c5.incarnation.recv_cold
        ecn := c5.incarnation.ecn
        cold_mask := c5.incarnation.cold_mask } } ∧
    c5.recv_cold = { c2.recv_cold with ts_recent_at := c5.recv_cold.ts_recent_at } ∧
    c5.ecn = { c2.ecn with ece_owed := c5.ecn.ece_owed } ∧
    c5.timers.retransmit = c2.timers.retransmit ∧
    c5.timers.ack = c2.timers.ack ∧
    c5.timers.time_wait = c2.timers.time_wait ∧
    c5.timers.persist = c2.timers.persist ∧
    (c5.timers.wake.val = min c5.timers.retransmit.val
      (min c5.timers.ack.val (min c5.timers.time_wait.val
        (min c5.timers.persist.val c5.timers.idle.val))) ∨
     c5.timers = c2.timers) ∧
    (ColdMaskSound c2 → ColdMaskSound c5) ∧
    (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (c2.idle = .Off → c5.timers = c2.timers ∧ c5.keep_alive_at = c2.keep_alive_at ∧
      c5.user_timeout_at = c2.user_timeout_at ∧ c5.keep_alive_owed = c2.keep_alive_owed ∧
      c5.keep_alive_from = c2.keep_alive_from ∧ c5.last_heard = c2.last_heard ∧
      c5.probes_unanswered = c2.probes_unanswered) ∧
    (c2.idle = .On →
      (c2.keep_alive_ms = seq.FAR ∨
        (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4)) →
      (c2.user_timeout_ms = seq.FAR ∨
        (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4)) →
      ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR) →
      c2.send.iss.val ≤ c2.send.una.val → c2.outstanding_since.val ≤ c2.now.val →
      c5.keep_alive_owed = .No ∧ c5.keep_alive_from = c2.now ∧ c5.last_heard = c2.now ∧
      IdleClauses c5) ∧
    c5.ecn.ece_owed =
      (if (isAcc && ce && ecnB c2.agreed.ecn) = true then true else (tailEcn c2 sg).ece_owed) := by
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, h3rt, h3ack, h3tw, h3per, h3wake⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_wake_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have heard_off : c2.idle = .Off → c3 = { c2 with incarnation.last_keep_alive := seq.FAR } := by
    intro hoff
    have h := hc3
    unfold alive.Conn.heard at h
    rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok] at h
    simp only [hoff, Bool.false_eq_true, ↓reduceIte] at h
    rw [TcpLayerAliveHeardOff.off_branch] at h
    exact (TcpLayerArrive.ok_inj h).symm
  obtain ⟨ka3, pu3, lh3, kf3, lk3, tm3, kat3, uat3, hc3e⟩ : ∃ ka3 pu3 lh3 kf3 lk3 tm3 kat3 uat3,
      c3 = { c2 with
        incarnation.keep_alive_owed := ka3
        incarnation.probes_unanswered := pu3
        incarnation.last_heard := lh3
        incarnation.keep_alive_from := kf3
        incarnation.last_keep_alive := lk3
        incarnation.timers := tm3
        incarnation.keep_alive_at := kat3
        incarnation.user_timeout_at := uat3 } :=
    ⟨_, _, _, _, _, _, _, _, hc3eq⟩
  -- `note_timestamp`: the row, or the row with the timestamp it records.
  have h4 : c4 = c3 ∨ ∃ (v : U32) (t : U64),
      c4 = { c3 with
        incarnation.ts_recent := v
        incarnation.recv_cold := { c3.incarnation.recv_cold with ts_recent_at := t } } := by
    by_cases hA : isAcc = true
    · cases hs : c3.agreed.stamps
      · exact Or.inl (hc4b (fun _ => hs))
      · have hnext3 : c3.recv.next.val < seq.LIMIT.val := by
          rw [hc3eq]; exact hnext
        obtain ⟨c4', hc4', hform⟩ :=
          TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
            (eM := eM) c3 sg hnext3
        rw [hc4a hA hs] at hc4'
        obtain rfl := TcpLayerArrive.ok_inj hc4'
        revert hform
        cases sg.stamps with
        | none => intro hform; exact Or.inl hform
        | some q0 =>
          rcases q0 with ⟨v, e⟩
          rintro ⟨pos, -, hform⟩
          rw [hform]
          split
          · exact Or.inr ⟨_, _, rfl⟩
          · exact Or.inl rfl
    · exact Or.inl (hc4b (fun h => absurd h hA))
  -- The ECN steps: the ECN-Echo debt, and the cold mask with it.
  have h5 : (∃ e : conn.EcnState, c5 = { c4 with incarnation.ecn := e }) ∨
      ∃ (e : conn.EcnState) (cm : U8), c5 = { c4 with incarnation.ecn := e, incarnation.cold_mask := cm } ∧
        (cm.val &&& conn.COLD_DEFERRED.val) = (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, hdef, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact Or.inr ⟨_, mask, rfl, hdef⟩
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      exact Or.inl ⟨_, hc5b hoff⟩
  have h5sound : ColdMaskSound c4 → ColdMaskSound c5 := by
    intro h4mask
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -, hmask⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact hmask
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      rw [hc5b hoff]
      unfold tailEcn
      split
      · exact TcpLayerTopCloseArriveSyncSpec.cold_mask_clear_ece h4mask
      · exact h4mask
  have h5def : (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rcases h5 with ⟨e, h⟩ | ⟨e, cm, h, hd⟩
    · rw [h]
    · rw [h]; exact hd
  have h5ecn : ∃ b : Bool, c5.ecn = { c4.ecn with ece_owed := b } := by
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨true, congrArg (fun z : conn.EcnState => { z with ece_owed := true })
        (tailEcn_shape c4 sg)⟩
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨(tailEcn c4 sg).ece_owed, tailEcn_shape c4 sg⟩
  have hcold4 : ∃ t : U64, c4.recv_cold = { c2.recv_cold with ts_recent_at := t } := by
    rcases h4 with h | ⟨v, t, h⟩
    · exact ⟨c2.recv_cold.ts_recent_at, by rw [h, hc3e]⟩
    · exact ⟨t, by rw [h, hc3e]⟩
  have hcold5 : c5.recv_cold = c4.recv_cold := by
    rcases h5 with ⟨e, h⟩ | ⟨e, cm, h, -⟩ <;> rw [h]
  have hecn4 : c4.ecn = c2.ecn := by
    rcases h4 with h | ⟨v, t, h⟩ <;> rw [h] <;> rw [hc3e]
  have htm5 : c5.timers = c3.timers := by
    rcases h5 with ⟨e, h⟩ | ⟨e, cm, h, -⟩ <;> rw [h] <;>
      rcases h4 with h' | ⟨v, t, h'⟩ <;> rw [h']
  have hdef4 : (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rcases h4 with h | ⟨v, t, h⟩ <;> rw [h] <;> rw [hc3e]
  have v35 : IdleView c3 c5 := by
    rcases h5 with ⟨e, h⟩ | ⟨e, cm, h, -⟩ <;> rw [h] <;>
      rcases h4 with h' | ⟨v, t, h'⟩ <;> rw [h'] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases h5 with ⟨e, h'⟩ | ⟨e, cm, h', -⟩ <;> rw [h'] <;>
      rcases h4 with h'' | ⟨v, t, h''⟩ <;> rw [h''] <;> rw [hc3e]
  · obtain ⟨t, ht⟩ := hcold4
    exact recvCold_self (hcold5.trans ht)
  · obtain ⟨b, hb⟩ := h5ecn
    have e : c5.ecn = { c2.ecn with ece_owed := b } := by rw [hb, hecn4]
    exact ecn_self e
  · rw [htm5]; exact h3rt
  · rw [htm5]; exact h3ack
  · rw [htm5]; exact h3tw
  · rw [htm5]; exact h3per
  · rw [htm5]
    rcases h3wake with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro h2mask
    have h3mask : ColdMaskSound c3 := by rw [hc3eq]; exact h2mask
    have h4mask : ColdMaskSound c4 := by
      rcases h4 with h | ⟨v, t, h⟩ <;> rw [h] <;> exact h3mask
    exact h5sound h4mask
  · rw [h5def, hdef4]
  · intro hoff
    have e3 := heard_off hoff
    subst e3
    exact ⟨htm5, v35.keep_alive_at, v35.user_timeout_at, v35.keep_alive_owed,
      v35.keep_alive_from, v35.last_heard, v35.probes_unanswered⟩
  · intro hon hka hut hnb hiss hos
    obtain ⟨k1, k2, k3, hcl⟩ := heard_on_clauses (iR := iR) (iM := iM) (eR := eR) (eM := eM)
      (c2 := c2) (c3 := c3) hka hut hon hnb hiss hos hc3
    exact ⟨v35.keep_alive_owed.trans k1, v35.keep_alive_from.trans k2, v35.last_heard.trans k3,
      hcl.congr v35⟩
  · -- the ECN-Echo debt: set by a CE mark on an acceptable segment with ECN on, else `<CWR>`'s step
    have hagr4 : c4.agreed = c2.agreed := by
      rcases h4 with h | ⟨v, t, h⟩ <;> rw [h] <;> rw [hc3e]
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · have hb : (isAcc && ce && ecnB c2.agreed.ecn) = true := by
        rw [← hagr4, hce.1, hce.2.1, hce.2.2]; rfl
      simp only [hb, ↓reduceIte]
      obtain ⟨mask, hm5, -, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      rfl
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      have hb : (isAcc && ce && ecnB c2.agreed.ecn) = false := by
        cases hA : isAcc
        · rfl
        · cases hc : ce
          · rfl
          · rw [← hagr4, hoff hA hc]; rfl
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [hc5b hoff]
      show (tailEcn c4 sg).ece_owed = (tailEcn c2 sg).ece_owed
      unfold tailEcn
      rw [hagr4, hecn4]

#print axioms pre_text_shape_any

/-- **The checks before the ACK check pass on a CLOSING or LAST-ACK row** for a segment the
receive test accepts or one outside the window with the zero-window allowance (RFC 9293
section 3.10.7.4, first check: "special allowance should be made to accept valid ACKs"): the
segment has its TSopt, PAWS keeps it, and `arrive_open_general_with` goes on to the ACK
check. -/
theorem close_checks_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {s : Segment} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true)))) :
    rxMissing c s = false ∧ rxPawsRej c s = false ∧ missingStamp c sg = false ∧
      ChecksPass iR iM eR eM c sg := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hv : rxVerd c s = .accept ∨ rxVerd c s = .outsideWindow := by
    rcases hverd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr h0.1
  have hmiss : rxMissing c s = false := by
    cases h0 : rxMissing c s
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, hmiss, h0] at hv
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  refine ⟨hmiss, hrej, hm', ⟨hp', fun L W isAcc ls hL hW hacc hls => ?_⟩⟩
  obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  rw [hW] at hW'
  obtain rfl := TcpLayerArrive.ok_inj hW'
  rcases hverd with h0 | ⟨-, hw0, hseq⟩
  · have hin : rxInWin c s = true := by
      cases h1 : rxInWin c s
      · simp [rxVerd, hmiss, hrej, h1] at h0
      · rfl
    left
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  · right
    exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩

#print axioms close_checks_any

structure ClosingReceiveFields {B E : Type} (before after : conn.Conn B E) : Prop where
  state : after.state = before.state
  now : after.now = before.now
  rtt : after.rtt = before.rtt
  retrans : after.retrans = before.retrans
  outstanding_since : after.outstanding_since = before.outstanding_since
  reopen : after.reopen = before.reopen
  send : after.send = before.send
  agreed : after.agreed = before.agreed
  idle : after.idle = before.idle
  keep_alive_ms : after.keep_alive_ms = before.keep_alive_ms
  user_timeout_ms : after.user_timeout_ms = before.user_timeout_ms

theorem ClosingReceiveFields.trans {B E : Type} {before middle after : conn.Conn B E}
    (later : ClosingReceiveFields middle after) (earlier : ClosingReceiveFields before middle) :
    ClosingReceiveFields before after where
  state := later.state.trans earlier.state
  now := later.now.trans earlier.now
  rtt := later.rtt.trans earlier.rtt
  retrans := later.retrans.trans earlier.retrans
  outstanding_since := later.outstanding_since.trans earlier.outstanding_since
  reopen := later.reopen.trans earlier.reopen
  send := later.send.trans earlier.send
  agreed := later.agreed.trans earlier.agreed
  idle := later.idle.trans earlier.idle
  keep_alive_ms := later.keep_alive_ms.trans earlier.keep_alive_ms
  user_timeout_ms := later.user_timeout_ms.trans earlier.user_timeout_ms

end Tail

section CloseWait

/-- **A CLOSE-WAIT row has not sent its FIN**: the row took the peer's FIN
(`rcv_sync`), and its log is neither CLOSING nor LAST-ACK nor TIME-WAIT
(`state_sync`). An active close with the peer's FIN taken is CLOSING or
TIME-WAIT, so there is none, and LAST-ACK false then leaves no FIN of ours in
the log; a sent FIN would be in it (`fin_sent_iff`). -/
theorem closeWait_fin_not_sent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hmatch0 : RowMatchesInc lwB lwE l nm c inc) (hcw : c.state = .CloseWait)
    (hrfin : c.recv.fin = true) :
    ∀ at' : U64, c.send.fin ≠ .Sent at' := by
  intro at' hsf
  have hft : HasFourTuple c.state := by rw [hcw]; trivial
  obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hcw]; intro h; cases h)
  have hpf1 : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
  have hof1 : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) :=
    (hmatch0.fin_sent_iff hft).1 at' hsf
  obtain ⟨htw0, hcl0, hla0, hofa0⟩ := hmatch0.state_sync hft
  rw [hcw] at htw0 hcl0 hla0 hofa0
  cases hac : activeClose inc.agreed inc.proto with
  | true => unfold closing at hcl0; simp [hac, hpf1, hofa0] at hcl0
  | false => unfold lastAck at hla0; simp [hac, hof1, hpf1] at hla0

#print axioms closeWait_fin_not_sent

/-- `closeWait_fin_not_sent` in the form the close-go lemmas take. -/
theorem closeWait_fin_of_match {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hmatch0 : RowMatchesInc lwB lwE l nm c inc) (hrfin : c.recv.fin = true) :
    c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' :=
  fun hcw => closeWait_fin_not_sent hmatch0 hcw hrfin

#print axioms closeWait_fin_of_match

end CloseWait
end TcpLayerTopCloseArriveClosingGoTailAny

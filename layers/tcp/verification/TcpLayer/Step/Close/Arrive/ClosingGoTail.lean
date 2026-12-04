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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Alive.HeardOff

/-! # The receive tail of a CLOSING or LAST-ACK arrival past the ACK check (`TcpLayerTopCloseArriveClosingGoTail`)

RFC 9293 section 3.10.7.4, seventh check (segment text), CLOSE-WAIT, CLOSING,
LAST-ACK and TIME-WAIT STATES: "This should not occur since a FIN has been
received from the remote side. Ignore the segment text." Eighth check (FIN),
CLOSING STATE: "Remain in the CLOSING state", LAST-ACK STATE: "Remain in the
LAST-ACK state".

On a CLOSING or LAST-ACK row whose ACK check (`arrive_ack_with`) answered
`Go` with the row `c2` (CLOSING, LAST-ACK, or TIME-WAIT when the ACK covered
our FIN in CLOSING), the rest of `arrive_open_general_with` on an acceptable
segment (`heard`, `note_timestamp`, the ECN steps, `arrive_text`, which takes
no text, and the final `owes`) writes only the keep-alive and idle
bookkeeping `heard` writes, the timestamp `note_timestamp` records, the
ECN-Echo debt and the cold mask, the ACK owed and `owes`. This is the
counterpart for these states of `TcpLayerTopDataGeneralGoAdvTail.go_tail_keep`
(ESTABLISHED), read from the same translated steps.

* `arrive_text_closing`: `arrive_text` on a CLOSING, LAST-ACK or TIME-WAIT row
  after the peer's FIN, without a FIN on a TIME-WAIT row (that restarts the
  2 MSL timer, `arrive_fin`), leaves the row, or the row owing an ACK when
  the segment carries a FIN (`arrive_fin` on a duplicate FIN).
* `close_tail_keep`: the shape of the final row `c'` against `c2`, the timers
  `c2` had (the wake time exact or the timers as they were), the cold mask
  and its deferred bit, the ACK owed kept, `owes` raised while our FIN is
  queued or sent (always in these states), and, as in `go_tail_keep`, the
  idle clauses with idle off and with idle on.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGo (tailEcn tailOwes IdleClauses IdleView heard_on_clauses aogw_go_tail)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoTail

open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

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

/-- `arrive_text` on a CLOSING, LAST-ACK or TIME-WAIT row after the peer's FIN
(RFC 9293 section 3.10.7.4, seventh check: "Ignore the segment text"), the
segment without a FIN when the row is in TIME-WAIT: the row as it was, or,
with a FIN (a duplicate of the peer's, eighth check: "Remain in the CLOSING
state", "Remain in the LAST-ACK state"), the row owing an ACK. -/
theorem arrive_text_closing (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hst : c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (hfin : c.recv.fin = true)
    (bounded : c.recv.next.val < seq.LIMIT.val)
    (hnotw : (seg.flags &&& arrive.FIN) = 0#u8 ∨ c.state ≠ .TimeWait) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      (final = c ∨ final = { c with incarnation.ack_owed := true }) := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rcases hst with h | h | h <;> rw [h]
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
       else ok c) = ok next ∧ (next = c ∨ next = { c with incarnation.ack_owed := true }) := by
    obtain ⟨c', hrun, hdup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · have htw : c.incarnation.state ≠ .TimeWait := by
        rcases hnotw with h | h
        · rw [h] at fin; simp at fin
        · exact h
      exact ⟨c', by simp only [fin, hfin, Bool.true_or, ↓reduceIte, hrun],
        Or.inr ((hdup hfin).2 htw)⟩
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
    rcases hform with h | h <;> subst h <;> rfl
  have hnr : ¬ (next.recv.next >= seq.LIMIT) := by
    rw [hnext]; intro h
    have : seq.LIMIT.val ≤ c.recv.next.val := h
    omega
  exact ⟨next, by rw [execute]; simp only [hnr, ↓reduceIte], hform⟩

#print axioms arrive_text_closing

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
theorem pre_text_shape {c2 c3 c4 c5 : conn.Conn B E} {sg : arrive.Seg} {ce isAcc : Bool}
    (hA : isAcc = true) (hnext : c2.recv.next.val < seq.LIMIT.val)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : isAcc = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : (isAcc = true → c3.agreed.stamps = .Off) → c4 = c3)
    (hc5a : isAcc = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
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
      IdleClauses c5) := by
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
    cases hs : c3.agreed.stamps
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
  -- The ECN steps: the ECN-Echo debt, and the cold mask with it.
  have h5 : (∃ e : conn.EcnState, c5 = { c4 with incarnation.ecn := e }) ∨
      ∃ (e : conn.EcnState) (cm : U8), c5 = { c4 with incarnation.ecn := e, incarnation.cold_mask := cm } ∧
        (cm.val &&& conn.COLD_DEFERRED.val) = (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, hdef, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact Or.inr ⟨_, mask, rfl, hdef⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      exact Or.inl ⟨_, hc5b hoff⟩
  have h5sound : ColdMaskSound c4 → ColdMaskSound c5 := by
    intro h4mask
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -, hmask⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact hmask
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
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
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨true, congrArg (fun z : conn.EcnState => { z with ece_owed := true })
        (tailEcn_shape c4 sg)⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

#print axioms pre_text_shape

/-- **The receive tail of a CLOSING or LAST-ACK arrival past the ACK check**
(RFC 9293 section 3.10.7.4). On a CLOSING or LAST-ACK row (`OpenEnv`, the
peer's FIN received), a segment without <RST> or <SYN>, with <ACK>, that the
receive test accepts, whose ACK check answered `Go` with the row `c2`, and
without a FIN when `c2` is in TIME-WAIT: no reply, and the final row `c'` is
`c2` but for the keep-alive and idle bookkeeping (`heard`), the timestamp
`note_timestamp` records, the ECN-Echo debt (the rest of the ECN state as
`c2` had it), the cold mask, the ACK owed and `owes`. Its retransmission,
delayed-ACK, TIME-WAIT and persist timers are `c2`'s, and its wake time is
exact or its timers are `c2`'s. The cold mask stays sound with the deferred
bit of `c2`; an ACK owed stays owed; with our FIN queued or sent, `owes` is
raised. With idle off the idle timer, its deadlines and the keep-alive state
are `c2`'s; with idle on the idle-timer clauses hold after `heard`
(`heard_on_clauses`). -/
theorem close_tail_keep (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : s.header.flags.fin = false ∨ c2.state ≠ .TimeWait) :
    reply = .None ∧
    (c2.state = .Closing ∨ c2.state = .LastAck ∨ c2.state = .TimeWait) ∧
    c2.recv = c.recv ∧
    c' = { c2 with
      incarnation := { c2.incarnation with
        keep_alive_owed := c'.incarnation.keep_alive_owed
        probes_unanswered := c'.incarnation.probes_unanswered
        last_heard := c'.incarnation.last_heard
        keep_alive_from := c'.incarnation.keep_alive_from
        last_keep_alive := c'.incarnation.last_keep_alive
        timers := c'.incarnation.timers
        keep_alive_at := c'.incarnation.keep_alive_at
        user_timeout_at := c'.incarnation.user_timeout_at
        ts_recent := c'.incarnation.ts_recent
        recv_cold := c'.incarnation.recv_cold
        ecn := c'.incarnation.ecn
        cold_mask := c'.incarnation.cold_mask
        ack_owed := c'.incarnation.ack_owed }
      owes := c'.owes } ∧
    c'.recv_cold = { c2.recv_cold with ts_recent_at := c'.recv_cold.ts_recent_at } ∧
    c'.ecn = { c2.ecn with ece_owed := c'.ecn.ece_owed } ∧
    c'.timers.retransmit = c2.timers.retransmit ∧
    c'.timers.ack = c2.timers.ack ∧
    c'.timers.time_wait = c2.timers.time_wait ∧
    c'.timers.persist = c2.timers.persist ∧
    (c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∨
     c'.timers = c2.timers) ∧
    ColdMaskSound c' ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (c2.ack_owed = true → c'.ack_owed = true) ∧
    (c2.send.fin ≠ .None → c'.owes = true) ∧
    (c2.idle = .Off → c'.timers = c2.timers ∧ c'.keep_alive_at = c2.keep_alive_at ∧
      c'.user_timeout_at = c2.user_timeout_at ∧ c'.keep_alive_owed = c2.keep_alive_owed ∧
      c'.keep_alive_from = c2.keep_alive_from ∧ c'.last_heard = c2.last_heard ∧
      c'.probes_unanswered = c2.probes_unanswered) ∧
    (c2.idle = .On →
      (c2.keep_alive_ms = seq.FAR ∨
        (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4)) →
      (c2.user_timeout_ms = seq.FAR ∨
        (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4)) →
      ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR) →
      c2.send.iss.val ≤ c2.send.una.val → c2.outstanding_since.val ≤ c2.now.val →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c2.now ∧ c'.last_heard = c2.now ∧
      IdleClauses c') := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c s = false := by
    cases h0 : rxMissing c s
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c s = true := by
    cases h0 : rxInWin c s
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  -- The ACK check: CLOSING or LAST-ACK kept, or CLOSING to TIME-WAIT; the receive side kept.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hstate6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len hstate6 env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  have h2mask : ColdMaskSound c2 := (hin2 hrange).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, hfa⟩ := hin2 hrange
  have hst2 : c2.state = .Closing ∨ c2.state = .LastAck ∨ c2.state = .TimeWait := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => ?_) (fun h => ?_)
    · obtain ⟨-, hs, -⟩ := hfa.1 h
      rw [hs]
      rcases hst with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rcases hst with h' | h'
      · obtain ⟨-, hs, -⟩ := (hfa.2 h).2.1 h'
        exact Or.inr (Or.inr hs)
      · obtain ⟨hdrop, -⟩ := (hfa.2 h).2.2.1 h'
        cases hdrop
  -- `heard`, the Timestamps step and the ECN steps.
  obtain ⟨hc5s, hcold5, hecn5, h5rt, h5ack, h5tw, h5per, h5wake, h5sound, h5def, h5off, h5on⟩ :=
    pre_text_shape (iR := iR) (iM := iM) (eR := eR) (eM := eM) (c2 := c2) hA
      (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a hc5b
  have k5 : c5.state = c2.state ∧ c5.recv = c2.recv ∧ c5.send = c2.send ∧
      c5.ack_owed = c2.ack_owed := by
    rw [hc5s]; exact ⟨rfl, rfl, rfl, rfl⟩
  -- The text stage takes no text.
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 ∨ c5.state ≠ .TimeWait := by
    rcases hnotw with h | h
    · exact Or.inl (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag
        (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact h))
    · exact Or.inr (by rw [k5.1]; exact h)
  obtain ⟨final, hrun6, h6⟩ := arrive_text_closing (iR := iR) (iM := iM) (eR := eR) (eM := eM)
    c5 sg bytes (by rw [k5.1]; exact hst2) (by rw [k5.2.1, hrecv2]; exact hrfin)
    (by rw [k5.2.1, hrecv2]; exact env.next_lim) hfin0
  rw [hc6] at hrun6
  obtain rfl := ok_inj hrun6
  have k6 : c6.state = c2.state ∧ c6.send = c2.send ∧ c6.cold_mask = c5.cold_mask ∧
      c6.ecn = c5.ecn ∧ c6.recv_cold = c5.recv_cold ∧ c6.timers = c5.timers := by
    rcases h6 with h | h <;> rw [h] <;> exact ⟨k5.1, k5.2.2.1, rfl, rfl, rfl, rfl⟩
  have hnc6 : c6.state ≠ .Closed := by
    rw [k6.1]; rcases hst2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hreply, -, hfinal⟩ := htail hA
  obtain ⟨u, -, hc'⟩ := hfinal hnc6
  -- The final row.
  have hc'owes : c'.owes = (c6.owes || tailOwes c6 u) := by rw [hc']
  have hshape : c' = { c2 with
      incarnation := { c2.incarnation with
        keep_alive_owed := c'.incarnation.keep_alive_owed
        probes_unanswered := c'.incarnation.probes_unanswered
        last_heard := c'.incarnation.last_heard
        keep_alive_from := c'.incarnation.keep_alive_from
        last_keep_alive := c'.incarnation.last_keep_alive
        timers := c'.incarnation.timers
        keep_alive_at := c'.incarnation.keep_alive_at
        user_timeout_at := c'.incarnation.user_timeout_at
        ts_recent := c'.incarnation.ts_recent
        recv_cold := c'.incarnation.recv_cold
        ecn := c'.incarnation.ecn
        cold_mask := c'.incarnation.cold_mask
        ack_owed := c'.incarnation.ack_owed }
      owes := c'.owes } := by
    rw [hc']
    rcases h6 with h | h <;> rw [h] <;> rw [hc5s]
  have e'6 : c'.timers = c6.timers ∧ c'.cold_mask = c6.cold_mask ∧ c'.ecn = c6.ecn ∧
      c'.recv_cold = c6.recv_cold ∧ c'.ack_owed = c6.ack_owed := by
    rw [hc']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have htm' : c'.timers = c5.timers := e'6.1.trans k6.2.2.2.2.2
  have v5' : IdleView c5 c' := by
    rw [hc']
    rcases h6 with h | h <;> rw [h] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
  refine ⟨hreply, hst2, hrecv2, hshape, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the receive's cold fields: only the timestamp's time
    exact recvCold_self ((e'6.2.2.2.1.trans k6.2.2.2.2.1).trans hcold5)
  · exact ecn_self ((e'6.2.2.1.trans k6.2.2.2.1).trans hecn5)
  · rw [htm']; exact h5rt
  · rw [htm']; exact h5ack
  · rw [htm']; exact h5tw
  · rw [htm']; exact h5per
  · rw [htm']; exact h5wake
  · -- the cold mask
    have hsound5 := h5sound h2mask
    have hsound6 : ColdMaskSound c6 := by
      rcases h6 with h | h <;> rw [h]
      · exact hsound5
      · exact ⟨fun hc => hsound5.1 hc, hsound5.2⟩
    rw [hc']
    exact ⟨fun hc => hsound6.1 hc, hsound6.2⟩
  · rw [e'6.2.1, k6.2.2.1, h5def]
  · intro hak
    rw [e'6.2.2.2.2]
    rcases h6 with h | h
    · rw [h, k5.2.2.2]; exact hak
    · rw [h]
  · intro hf
    rw [hc'owes]
    have hfin6 : c6.send.fin ≠ .None := by rw [k6.2.1]; exact hf
    unfold tailOwes
    cases h6f : c6.send.fin with
    | None => exact absurd h6f hfin6
    | Queued => simp
    | Sent _ => simp
  · intro hoff
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h5off hoff
    exact ⟨htm'.trans t1, v5'.keep_alive_at.trans t2, v5'.user_timeout_at.trans t3,
      v5'.keep_alive_owed.trans t4, v5'.keep_alive_from.trans t5, v5'.last_heard.trans t6,
      v5'.probes_unanswered.trans t7⟩
  · intro hon hka hut hnb hiss hos
    obtain ⟨k1, k2, k3, hcl⟩ := h5on hon hka hut hnb hiss hos
    exact ⟨v5'.keep_alive_owed.trans k1, v5'.keep_alive_from.trans k2, v5'.last_heard.trans k3,
      hcl.congr v5'⟩

#print axioms close_tail_keep

end Tail

end TcpLayerTopCloseArriveClosingGoTail

import StorageLaws
import TcpLayer.Effect.Ring.Clear
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Tcp.TcpErrorOf
import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Effect.User.AbortRefusal
import TcpLayer.Effect.User.Abort
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Conn.IcmpReportNone
import TcpLayer.Effect.Conn.RefreshHasReport
import TcpLayer.Effect.Conn.ResetTsval
import TcpLayer.Effect.Conn.TakeReport
import TcpLayer.Effect.Conn.TimeWaitDue
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Effect.Output.Tick

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseSpec

section conn
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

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

/-- Whether a row's pending reset is owed to the host (`Reset::Owed`). -/
def resetOwes : conn.Reset → Bool
  | .None => false
  | .Owed .. => true

/-- Pure `conn.ReopenState` value of `conn.ReopenState.NONE`. -/
def reopenStateNoneVal : conn.ReopenState :=
  { from_tw := false, prev_max := seq.CYCLE }

/-- The closed row retains the application's settings and backing storage. -/
abbrev closedRow (c : conn.Conn B E) : conn.Conn B E :=
  { c with
    owes := resetOwes c.reset,
    changed := true,
    reopen := reopenStateNoneVal,
    flight := TcpEffect.flightCleared c.flight,
    incarnation := { c.incarnation with
      state := conn.State.Closed,
      ack_owed := false,
      cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
      timers := conn.Timers.NONE,
      send := { c.send with fin := conn.Fin.None },
      retrans := { c.incarnation.retrans with first_handoff := .None },
      keep_alive_at := seq.FAR,
      user_timeout_at := seq.FAR,
      keep_alive_owed := conn.KeepAlive.No,
      tw_at_far := false,
      wait_v6 := 0#u64 } }

/-- The row an ABORT leaves: closed, the FIN it had received forgotten with the
octets. -/
abbrev abortedRow (c : conn.Conn B E) : conn.Conn B E :=
  { closedRow c with
    incarnation := { (closedRow c).incarnation with recv := { c.incarnation.recv with fin := false } } }

/-- `Conn::close_row` closes the incarnation and stops its timers. A pending
reset still leaves output owed. -/
theorem close_row_spec (c : conn.Conn B E) :
    arrive.Conn.close_row iR iM eR eM c = ok (closedRow c) := by
  rw [TcpEffect.close_row_eq]
  cases h : c.reset <;> simp [closedRow, reopenStateNoneVal, h, resetOwes, TcpEffect.closeRowOwes]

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

/-- The text of row `c` not yet sent: `Conn::unsent`. -/
def unsentNat (c : conn.Conn B E) : Nat :=
  c.send_buffer.len.val - (c.send.next.val - c.send.una.val)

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
  · have h8 : conn.COLD_IW = 8#u8 := by rewrite [conn.COLD_IW_eq]; rfl
    have hn : (~~~(8#u8) : U8) = 247#u8 := by decide
    rw [h8, hn, UScalar.val_and, Nat.and_assoc]
    have h247 : (247#u8 : U8).val = 247 := rfl
    rw [h247]
    rcases hk with rfl | rfl | rfl
    · have : (247 &&& conn.COLD_TX.val) = conn.COLD_TX.val := by rewrite [conn.COLD_TX_eq]; decide
      rw [this]
    · have : (247 &&& conn.COLD_RX.val) = conn.COLD_RX.val := by rewrite [conn.COLD_RX_eq]; decide
      rw [this]
    · have : (247 &&& conn.COLD_DEFERRED.val) = conn.COLD_DEFERRED.val := by
        rewrite [conn.COLD_DEFERRED_eq]; decide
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
  rewrite [conn.Conn.unsent_eq]; unfold unsentNat
  obtain ⟨sent, hsent, hsentv⟩ :=
    TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.sub0_spec c.send.next c.send.una)
  obtain ⟨u, hu, huv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.sub0_spec (UScalar.cast .U64 c.send_buffer.len) sent)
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
          { c with changed := true, incarnation := { c.incarnation with cold_mask := i2 } })
      else ok (core.result.Result.Ok (), { c with changed := true })) =
    ok (core.result.Result.Ok (), { c with
      changed := true
      incarnation := { c.incarnation with cold_mask := closeIwMask c } }) := by
  obtain ⟨u, hu, huv⟩ := unsent_spec iR iM eR eM c
  rw [hu, bind_ok]
  unfold closeIwMask
  by_cases h0 : unsentNat c = 0
  · have hu0 : u = 0#u64 := UScalar.eq_of_val_eq (by rw [huv, h0]; rfl)
    simp only [hu0, h0, ↓reduceIte, lift, bind_ok]
  · have hu0 : u ≠ 0#u64 := fun h => h0 (by rw [← huv, h]; rfl)
    simp only [hu0, h0, ↓reduceIte]

/-- A record update that sets `ecn` to the value it has changes nothing. -/
theorem agreed_ecn_eta (a : conn.Agreed) (e : conn.Ecn) (h : a.ecn = e) :
    ({ a with ecn := e } : conn.Agreed) = a := by
  subst h; rfl

/-- The states in which ABORT owes `<SEQ=SND.NXT><CTL=RST>` (RFC 9293 section
3.10.5): SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and CLOSE-WAIT. -/
def AbortSends : conn.State → Prop
  | .SynReceived | .Established | .FinWait1 | .FinWait2 | .CloseWait => True
  | _ => False

/-- A connection's timestamp clock, reduced to the wire width. -/
def txTimestampValue (c : conn.Conn B E) : U32 :=
  let time := UInt32.ofNat c.now.val + UInt32.ofNat c.send_cold.ts_offset.val
  UScalar.ofNatCore time.toNat (by
    rw [UScalarTy.U32_numBits_eq]
    exact time.toNat_lt)

theorem tx_tsval_value (c : conn.Conn B E) :
    conn.Conn.tx_tsval iR iM eR eM c = ok (txTimestampValue c) := by
  obtain ⟨tv, htv, hclock⟩ := tx_tsval_spec iR iM eR eM c
  have hval := congrArg UInt32.toNat hclock
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show tv.val < 4294967296 from tv.hBounds)] at hval
  have same : tv = txTimestampValue c := by
    apply UScalar.eq_of_val_eq
    simpa only [txTimestampValue, UScalar.ofNatCore_val_eq] using hval
  rw [htv, same]

/-- The clock value in a reset from a row using Timestamps. -/
def negotiatedResetTimestampValue (c : conn.Conn B E) : U32 :=
  match c.incarnation.agreed.stamps with
  | .Off => 0#u32
  | .On => txTimestampValue c

theorem reset_tsval_spec (c : conn.Conn B E) :
    conn.Conn.reset_tsval iR iM eR eM c = ok (negotiatedResetTimestampValue c) := by
  have same (s : conn.Stamps) (h : c.incarnation.agreed.stamps = s) :
      { c with incarnation.agreed.stamps := s } = c := by rw [← h]
  rewrite [conn.Conn.reset_tsval_eq]; unfold negotiatedResetTimestampValue
  cases h : c.incarnation.agreed.stamps
  · simp only [h, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, bind_ok, uncurry_apply_pair, ↓reduceIte, same _ h, tx_tsval_value]

/-- Resets outside a connection use zero. -/
def resetTimestampValue (c : conn.Conn B E) : U32 :=
  match c.incarnation.state with
  | .Closed | .Listen => 0#u32
  | _ => negotiatedResetTimestampValue c

/-- The exact active reset shared by application abort and a keep-alive timeout. -/
theorem queue_active_reset_spec (row : conn.Conn B E) :
    ∃ w tv : U32,
      w.val = (if row.send.iss.val < row.send.max.val then (TcpEffect.emptySeqOf row.send).val % 4294967296 else 0) ∧
      UInt32.ofNat tv.val = UInt32.ofNat row.now.val + UInt32.ofNat row.send_cold.ts_offset.val ∧
      user.Conn.queue_active_reset iR iM eR eM row = ok { row with
        reset := conn.Reset.Owed row.ends w (row.settings.tos &&& 252#u8) row.settings.hop_limit
          (match row.agreed.stamps with | .On => true | .Off => false)
          (match row.agreed.stamps with | .On => tv | .Off => 0#u32) 0#u32 } := by
  obtain ⟨w0, hw0, hw0v⟩ := TcpLayerArrive.wire_val (TcpEffect.emptySeqOf row.incarnation.send)
  obtain ⟨tv, htv, htvv⟩ := tx_tsval_spec iR iM eR eM row
  have htv_on :
      conn.Conn.tx_tsval iR iM eR eM { row with incarnation.agreed.stamps := .On } = ok tv := by
    rw [conn.Conn.tx_tsval_eq] at htv ⊢
    exact htv
  let w : U32 := if row.incarnation.send.iss.val < row.incarnation.send.max.val then w0 else 0#u32
  have hwv : w.val = (if row.incarnation.send.iss.val < row.incarnation.send.max.val
      then (TcpEffect.emptySeqOf row.incarnation.send).val % 4294967296 else 0) := by
    dsimp only [w]; split_ifs <;> [exact hw0v; rfl]
  let rst : conn.Reset := conn.Reset.Owed row.incarnation.ends w (row.settings.tos &&& 252#u8)
    row.settings.hop_limit
    (match row.incarnation.agreed.stamps with | .On => true | .Off => false)
    (match row.incarnation.agreed.stamps with | .On => tv | .Off => 0#u32)
    0#u32
  let queued : conn.Conn B E := { row with reset := rst }
  have hq : user.Conn.queue_active_reset iR iM eR eM row = ok queued := by
    have hgt : (row.incarnation.send.max > row.incarnation.send.iss) ↔
        row.incarnation.send.iss.val < row.incarnation.send.max.val := by
      simp [gt_iff_lt, UScalar.lt_equiv]
    cases hs : row.incarnation.agreed.stamps with
    | Off =>
      rw [TcpEffect.queue_active_reset_off_eq iR iM eR eM row hs]
      have hag : ({ row.incarnation.agreed with stamps := conn.Stamps.Off } : conn.Agreed) =
          row.incarnation.agreed := by rw [← hs]
      have hinc : ({ row.incarnation with agreed := row.incarnation.agreed } : conn.Incarnation) =
          row.incarnation := by cases row.incarnation; rfl
      by_cases hcmp : row.incarnation.send.max > row.incarnation.send.iss
      · have hcmpv : row.incarnation.send.iss.val < row.incarnation.send.max.val := hgt.mp hcmp
        simp only [lift, bind_ok, hcmp, ↓reduceIte, hw0, hag, hinc]
        simp [queued, rst, w, hcmpv, hs]
      · have hcmpv : ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val := fun h => hcmp (hgt.mpr h)
        simp only [lift, bind_ok, hcmp, ↓reduceIte, hag, hinc]
        simp [queued, rst, w, hcmpv, hs]
    | On =>
      rw [TcpEffect.queue_active_reset_on_eq iR iM eR eM row hs]
      have hag : ({ row.incarnation.agreed with stamps := conn.Stamps.On } : conn.Agreed) =
          row.incarnation.agreed := by rw [← hs]
      have hinc : ({ row.incarnation with agreed := row.incarnation.agreed } : conn.Incarnation) =
          row.incarnation := by cases row.incarnation; rfl
      rw [htv_on]
      by_cases hcmp : row.incarnation.send.max > row.incarnation.send.iss
      · have hcmpv : row.incarnation.send.iss.val < row.incarnation.send.max.val := hgt.mp hcmp
        simp only [lift, bind_ok, hcmp, ↓reduceIte, hw0, hag, hinc]
        simp [queued, rst, w, hcmpv, hs]
      · have hcmpv : ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val := fun h => hcmp (hgt.mpr h)
        simp only [lift, bind_ok, hcmp, ↓reduceIte, hag, hinc]
        simp [queued, rst, w, hcmpv, hs]
  exact ⟨w, tv, hwv, htvv, hq⟩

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
        c' = { abortedRow { c with reset := c'.reset } with
          send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
          recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
          early := { c.early with len := 0#usize, dropped := 0#u64 } } ∧
        (AbortSends c.state → ∃ w tv : U32,
          w.val = (if c.send.iss.val < c.send.max.val then (TcpEffect.emptySeqOf c.send).val % 4294967296 else 0) ∧
          UInt32.ofNat tv.val = UInt32.ofNat c.now.val + UInt32.ofNat c.send_cold.ts_offset.val ∧
          c'.reset = conn.Reset.Owed c.ends w (c.tos &&& 252#u8) c.hop_limit
            (match c.agreed.stamps with | .On => true | .Off => false)
            (match c.agreed.stamps with | .On => tv | .Off => 0#u32)
            0#u32) ∧
        (¬ AbortSends c.state → c'.reset = c.reset)) := by
  cases hs : c.state with
  | Closed =>
    refine ⟨.Err user.CallError.ConnectionDoesNotExist, c, ?_, fun _ => ⟨rfl, rfl⟩,
      fun h => absurd rfl h⟩
    simp only [TcpEffect.abort_eq, TcpEffect.abortPayload, TcpEffect.abortSendsReset, TcpEffect.abortPrepared]; simp only [TcpEffect.abort_refusal_eq, TcpEffect.abortRefusal]
    simp [hs]
  | Listen | SynSent | Closing | LastAck | TimeWait =>
    let c' : conn.Conn B E := { abortedRow c with
      send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
      recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
      early := { c.early with len := 0#usize, dropped := 0#u64 } }
    refine ⟨.Ok (), c', ?_, (fun h => by cases h), fun _ =>
      ⟨rfl, rfl, (fun h => by exact False.elim h), fun _ => rfl⟩⟩
    simp only [TcpEffect.abort_eq, TcpEffect.abortPayload, TcpEffect.abortSendsReset, TcpEffect.abortPrepared]; simp only [TcpEffect.abort_refusal_eq, TcpEffect.abortRefusal]
    simp only [hs, bind_ok, Bool.false_eq_true, ↓reduceIte, close_row_spec,
      TcpEffect.ring_clear_eq, TcpEffect.runs_clear_eq, c']
    rfl
  | SynReceived | Established | FinWait1 | FinWait2 | CloseWait =>
    obtain ⟨w, tv, hw, ht, queue⟩ := queue_active_reset_spec iR iM eR eM c
    let reset := conn.Reset.Owed c.ends w (c.tos &&& 252#u8) c.hop_limit
      (match c.agreed.stamps with | .On => true | .Off => false)
      (match c.agreed.stamps with | .On => tv | .Off => 0#u32) 0#u32
    let closed := { abortedRow { c with reset } with
      send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
      recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
      early := { c.early with len := 0#usize, dropped := 0#u64 } }
    refine ⟨.Ok (), closed, ?_, (fun h => by cases h), fun _ =>
      ⟨rfl, rfl, (fun _ => ⟨w, tv, hw, ht, rfl⟩), fun h => absurd trivial h⟩⟩
    simp only [TcpEffect.abort_eq, TcpEffect.abortPayload, TcpEffect.abortSendsReset,
      TcpEffect.abortPrepared, TcpEffect.abort_refusal_eq, TcpEffect.abortRefusal, hs, ↓reduceIte,
      queue, bind_ok, close_row_spec, TcpEffect.ring_clear_eq, TcpEffect.runs_clear_eq]
    rfl

/-- How many reports a row holds: the close report, the urgent report, the
ICMP report, the R1 report and the abandoned-SEND notice. -/
def reportCount (r : conn.Reports) : Nat :=
  (match r.close with | .None => 0 | _ => 1) +
  (if r.urgent then 1 else 0) + (if r.icmp.active then 1 else 0) + (if r.r1 then 1 else 0) +
  (if 0 < r.abandoned.val then 1 else 0)

/-- An R1 report queued with an abort comes first. Otherwise the close,
urgent, ICMP and R1 reports and the abandoned-SEND notice are read in that
order. -/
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
    else if 0 < r.abandoned.val then some (.Abandoned r.abandoned)
    else none

/-- Pure Boolean mirror of `conn.Conn.time_wait_due`. -/
def isTimeWaitDue {B E : Type} (c : conn.Conn B E) (now : U64) : Bool :=
  (match c.state with | .TimeWait => true | _ => false) &&
    ((decide (c.timers.time_wait.val < seq.FAR.val) && decide (c.timers.time_wait.val ≤ now.val)) ||
     (decide (now = seq.FAR) && c.tw_at_far))

theorem isTimeWaitDue_eq_true_iff {B E : Type} (c : conn.Conn B E) (now : U64) :
    isTimeWaitDue c now = true ↔
      c.state = conn.State.TimeWait ∧
      ((c.timers.time_wait.val < seq.FAR.val ∧ c.timers.time_wait.val ≤ now.val) ∨
       (now = seq.FAR ∧ c.tw_at_far = true)) := by
  unfold isTimeWaitDue
  cases hst : c.state <;> simp [hst]

/-- `Conn::time_wait_due` equals `ok (isTimeWaitDue c now)`. -/
theorem time_wait_due_spec (c : conn.Conn B E) (now : U64) :
    conn.Conn.time_wait_due iR iM eR eM c now = ok (isTimeWaitDue c now) := by
  rewrite [conn.Conn.time_wait_due_eq]; unfold isTimeWaitDue; simp only [TcpLayerTier1.reached_eq_le_lt]
  cases hst : c.state <;> simp [hst]
  by_cases hlt : c.timers.time_wait < seq.FAR
  · by_cases hle : now ≥ c.timers.time_wait
    · have h1 : c.timers.time_wait.val < seq.FAR.val := hlt
      have h2 : c.timers.time_wait.val ≤ now.val := hle
      simp [hlt, hle, h1, h2]
    · have h2 : ¬ (c.timers.time_wait.val ≤ now.val) := hle
      by_cases hf : now = seq.FAR
      · exfalso; have h1 : c.timers.time_wait.val < seq.FAR.val := hlt; subst hf; omega
      · cases htw : c.tw_at_far <;> simp [hlt, hle, h2, hf, htw]
  · have h1 : ¬ (c.timers.time_wait.val < seq.FAR.val) := hlt
    by_cases hf : now = seq.FAR <;> cases htw : c.tw_at_far <;> simp [hlt, h1, hf, htw]

/-- `output.Conn.tick` when `time_wait_due` holds at `now`: sets `CloseReport.Normal`
with `pending := true`, runs `close_row`, and updates `now` to `max c.now now`. -/
theorem tick_time_wait_due_spec (c : conn.Conn B E) (now : U64)
    (hdue : conn.Conn.time_wait_due iR iM eR eM
      { c with now := if c.now.val < now.val then now else c.now } now = ok true) :
    output.Conn.tick iR iM eR eM c now =
      ok (closedRow { c with
        now := if c.now.val < now.val then now else c.now,
        reports := { c.reports with close := conn.CloseReport.Normal, pending := true } }) := by
  have hnow : TcpEffect.tickClock c now = if c.now.val < now.val then now else c.now := by
    unfold TcpEffect.tickClock
    by_cases h : c.now.val < now.val
    · have h' : now > c.now := h; simp [h, h']
    · have h' : ¬ (now > c.now) := h; simp [h, h']
  have hdue' : conn.Conn.time_wait_due iR iM eR eM (TcpEffect.tickClocked c now) now = ok true := by
    unfold TcpEffect.tickClocked
    rw [hnow]
    exact hdue
  obtain ⟨b, hb⟩ : ∃ b, seq.reached c.timers.wake now = ok b :=
    TcpLayerTier1.reached_ok _ _
  have hclose : arrive.Conn.close_row iR iM eR eM (TcpEffect.tickTwCloseRow c now) =
      ok (closedRow { c with
        now := if c.now.val < now.val then now else c.now,
        reports := { c.reports with close := conn.CloseReport.Normal, pending := true } }) := by
    rw [close_row_spec]
    simp [closedRow, TcpEffect.tickTwCloseRow, hnow]
  exact (TcpEffect.tick_effect iR iM eR eM c now _).mpr (.time_wait_close hdue' hb hclose)

/-- `Conn::take_report`: only the row's reports change. With no report
pending nothing changes. With one pending, the first report (`firstReport`)
is taken, one fewer report is held, and `pending` says whether any is left;
when none was held, `pending` is cleared. -/
theorem take_report_spec (c : conn.Conn B E) :
    ∃ o rs, conn.Conn.take_report iR iM eR eM c = ok (o, { c with reports := rs }) ∧
      (c.reports.pending = false → o = none ∧ rs = c.reports) ∧
      (c.reports.pending = true →
        o = firstReport c.reports ∧
        (o = none → reportCount c.reports = 0 ∧ rs = { c.reports with pending := false }) ∧
        (o ≠ none → reportCount rs + 1 = reportCount c.reports ∧
          rs.pending = decide (reportCount rs ≠ 0))) := by
  cases hp : c.reports.pending
  · exact ⟨none, c.reports, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
      (.idle (by simp [reportNext, hp])), fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  · cases hc : c.reports.close <;> cases hu : c.reports.urgent <;>
      cases hi : c.reports.icmp.active <;> cases hr : c.reports.r1 <;>
      by_cases ha : 0 < c.reports.abandoned.val
    all_goals
      have hn := (rfl : reportNext c.reports = reportNext c.reports)
      conv at hn => rhs; simp [reportNext, hp, hc, hu, hi, hr, ha]
      first
      | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
          (.clearPending hn), ?_⟩
      | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
          (.r1BeforeAbort hn), ?_⟩
      | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
          (.close hn
            (by simp [conn.Conn.refresh_has_report_eq]; exact rfl)), ?_⟩
      | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
          (.urgent hn
            (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
      | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
          (.icmp hn
            (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
      | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
          (.r1 hn
            (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
      | refine ⟨_, _, (conn.Conn.take_report_effect iR iM eR eM c _ _).mpr
          (.abandoned hn
            (by simp [conn.Conn.refresh_has_report_eq, hc]; exact rfl)), ?_⟩
      simp [hp, hc, hu, hi, hr, ha, firstReport, reportCount, conn.IcmpReport.NONE_eq]

end conn

section host
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The row a host call runs on, after the call: the rows store `t'` holds
`c'` at slot `i` and every other slot as `t` did. -/
def RowSet (t t' : Rw) (i : Usize) (c' : conn.Conn Bf Rn) : Prop :=
  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t ∧
  ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
    if j = i then ok (some c') else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j

/-- `Tcp::host_abort` (RFC 9293 section 3.10.5 at the host): a name whose
slot holds no row or no longer belongs to the application is refused with
"connection does not exist" and the rows read as before; otherwise the row's
clock moves to `now` if later; if `time_wait_due` holds at `now`, `tick` first
closes the expired `TIME-WAIT` row with `CloseReport.Normal` so `abort` refuses
with `ConnectionDoesNotExist` and sets `reports_owed = true`; otherwise
`Conn::abort` runs directly on the clock-bumped row (`abort_spec`). Only `rows`
and `reports_owed` change. -/
theorem host_abort_spec (hR : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ ans t b, Tcp.host_abort mem s now nm = ok (ans, { s with rows := t, reports_owed := b }) ∧
      ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok o ∧
      (o = none → ans = .Refused .ConnectionDoesNotExist ∧ t = s.rows ∧ b = s.reports_owed) ∧
      (∀ r, o = some r → ¬ TcpEffect.ownsName r nm.generation →
        ans = .Refused .ConnectionDoesNotExist ∧ b = s.reports_owed ∧ RowSet mem s.rows t nm.row r) ∧
      (∀ r, o = some r → TcpEffect.ownsName r nm.generation →
        let r0 := { r with now := if r.now.val < now.val then now else r.now }
        (isTimeWaitDue r now = true →
          let r1 := closedRow { r0 with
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
  simp only [TcpEffect.Tcp.host_abort_eq]
  rw [hmut]
  cases o with
  | none =>
    have hb := hR.2.2.2 s.rows nm.row back hmut
    refine ⟨_, _, _, ?_, none, hrow, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · simp [hb]
    · intro r h; cases h
    · intro r h; cases h
  | some r =>
    simp only [bind_ok, uncurry_apply_pair, conn.Conn.matches_name_eq]
    have hguard := TcpEffect.matchesName_iff r nm.generation
    by_cases hg : TcpEffect.ownsName r nm.generation
    · let r0 := { r with now := if r.now.val < now.val then now else r.now }
      have current := hguard.mpr hg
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
              simp [current, hn, htw', hc]
              cases r1.reports.pending <;> simp
            · have hr0_eq : r = r0 := by simp [r0, hn]
              rw [← hr0_eq] at htw' hc
              simp [current, hn, htw', hc]
              cases r1.reports.pending <;> simp
          · intro h; cases h
          · intro r' h hne; cases h; exact absurd hg hne
          · intro r' h _
            cases h
            refine ⟨(fun h => by rw [hdue] at h; cases h), fun _ =>
              ⟨.Ok u, r1, hc, hset, rfl, fun _ => rfl, fun _ h => by cases h⟩⟩
        | Err e =>
          obtain ⟨te, hte⟩ : ∃ te, tcp_error_of e = ok te := by cases e <;> simp [TcpEffect.tcp_error_of_eq]
          refine ⟨.Refused te, back (some r1), r1.reports.pending || s.reports_owed, ?_, some r, hrow,
            ?_, ?_, ?_⟩
          · by_cases hn : r.now.val < now.val
            · have hr0_eq : { r with now := now } = r0 := by simp [r0, hn]
              rw [← hr0_eq] at htw' hc
              simp [current, hn, htw', hc, hte]
              cases r1.reports.pending <;> simp
            · have hr0_eq : r = r0 := by simp [r0, hn]
              rw [← hr0_eq] at htw' hc
              simp [current, hn, htw', hc, hte]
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
        let r1 := closedRow { r0 with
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
            simp [current, hn, htw', htick_eq, hab1, r1, TcpEffect.tcp_error_of_eq]
          · have hr0_eq : r = r0 := by simp [r0, hn]
            rw [← hr0_eq] at htw' htick_eq
            simp [current, hn, htw', htick_eq, hab1, r1, TcpEffect.tcp_error_of_eq]
        · intro h; cases h
        · intro r' h hne; cases h; exact absurd hg hne
        · intro r' h _
          cases h
          refine ⟨fun _ => ⟨rfl, hset, rfl⟩, (fun h => by rw [hdue] at h; cases h)⟩
    · have hset := hR.2.1 s.rows nm.row r back hmut r
      have stale := Bool.eq_false_of_not_eq_true (fun h => hg (hguard.mp h))
      refine ⟨.Refused .ConnectionDoesNotExist, back (some r), s.reports_owed, ?_, some r, hrow,
        ?_, ?_, ?_⟩
      · simp [stale]
      · intro h; cases h
      · intro r' h _
        cases h
        exact ⟨rfl, rfl, hset⟩
      · intro r' h he
        cases h
        exact absurd he hg

end host
end TcpLayerTopCloseSpec

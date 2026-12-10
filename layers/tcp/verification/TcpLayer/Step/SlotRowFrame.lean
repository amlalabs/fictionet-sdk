import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Host.Due.Clauses.Same
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # Clause frame for the per-row clauses of `SlotInv` and `RowsInv`

Many `SlotInv` / `RowsInv` fields read only the row: its state and a few of its
fields, never the host clock, the call log or the records. This module states
each such field as one clause (`SClause`), lists the row parts it reads
(`SPart`: a `Part`, a `TPart`, or a field neither covers), and proves the frame
in the style of `ReopenSeatIss.frame` and `rowMatchesInc_frame`: a step that
keeps what a clause reads keeps the clause, so a producer proves only the
clauses that read what it changes.

* `SClause.holds`: each clause, word for word as the `SlotInv` field.
* `SClause.reads`, `SPart.Same`: what it reads, and a step keeping a part.
* `SClause.frame`: one clause kept when its reads are kept.
* `SClause.keep`: the frame with the step's changed parts (`changed`, the
  others kept); an untouched clause (`SClause.Touched changed c = false`,
  decided) is kept.
* `SClause.ofSlotInv`, `SClause.ofRowsInv`: the clauses of a slot before the
  step (`RowsInv` carries the clauses with `SClause.inRows`).

Use at a producer: `live_no_reset := SClause.keep (c := .liveNoReset)
  (SClause.ofSlotInv h _) changed hrow (by decide)`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Part)
open TcpLayerTopFrameHostDue (TPart)

namespace TcpLayerTopSlotRowFrame

variable {cookieKey : Option TcpCookieKey}

/-- A row field read by a clause: a `Part` of `RowMatchesInc`, a `TPart` of the
timer clauses, or one neither lists. -/
inductive SPart where
  | p (q : Part) | t (q : TPart) | closeReport | r2Syn | nextRttConfig
  deriving DecidableEq, Repr

/-- `row'` keeps part `q` of `row`. -/
def SPart.Same {Bf Rn : Type} : SPart → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop
  | .p q, r, r' => q.Same r r'
  | .t q, r, r' => q.Same r r'
  | .closeReport, r, r' => r'.reports.close = r.reports.close
  | .r2Syn, r, r' => r'.retrans.r2_syn_ms = r.retrans.r2_syn_ms
  | .nextRttConfig, r, r' => r'.next_rtt_config = r.next_rtt_config

/-- The per-row clauses of `SlotInv` that read only the row. -/
inductive SClause where
  | liveNoReset | liveNoCloseReport | estFinNone | estRecvFin | retransLimits | nextRttDefault | synUnaIss
  | preSyncClean | sendMaxLeBuf | timeWaitOnly | userTimeoutValid | rttMinFloor | timersWake
  deriving DecidableEq, Repr

/-- Each clause, word for word as the `SlotInv` field of the same name. -/
def SClause.holds {Bf Rn : Type} (config : memory.Config) (row : conn.Conn Bf Rn) :
    SClause → Prop
  | .liveNoReset => row.state ≠ .Closed → row.reset = conn.Reset.None
  | .liveNoCloseReport => row.state ≠ .Closed → row.reports.close = conn.CloseReport.None
  | .estFinNone => row.state = .Established → row.send.fin = .None
  | .estRecvFin => row.state = .Established → row.recv.fin = false
  | .retransLimits => row.retrans.r2_syn_ms = 180000#u64
  | .nextRttDefault => row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  | .synUnaIss => HasFourTuple row.state →
    ((row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss) ∧
    (row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing)
  | .preSyncClean =>
    (row.state = .Closed →
      row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
    (row.state = .Listen →
      row.send.fin = conn.Fin.None ∧ row.recv.fin = false ∧
      row.recv_buffer.len = 0#usize ∧
      row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
    (row.state = .SynSent →
      row.recv.fin = false ∧ row.recv_buffer.len = 0#usize ∧
      row.send.max.val ≤ row.send.iss.val + 1 ∧
      row.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      row.early.len = 0#usize)
  | .sendMaxLeBuf => HasFourTuple row.state →
    row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0)
  | .timeWaitOnly => ClosingTimerInactive row →
    row.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = false
  | .userTimeoutValid => row.user_timeout_at ≠ seq.FAR →
    row.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row.state ∧
    (row.send.una.val < row.send.max.val ∨
     (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))
  | .rttMinFloor =>
    1000 ≤ row.rtt_config.minimum.val ∧
    row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  | .timersWake =>
    row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val)))

/-- The row parts clause `c` reads. -/
def SClause.reads : SClause → List SPart
  | .liveNoReset => [.p .state, .t .reset]
  | .liveNoCloseReport => [.p .state, .closeReport]
  | .estFinNone => [.p .state, .p .sendFin]
  | .estRecvFin => [.p .state, .p .recvFin]
  | .retransLimits => [.r2Syn]
  | .nextRttDefault => [.nextRttConfig]
  | .synUnaIss => [.p .state, .p .sendUna, .p .sendIss]
  | .preSyncClean =>
    [.p .state, .p .recvEdge, .p .recvNext, .p .sendFin, .p .recvFin, .p .recvBuffer,
      .p .sendMax, .p .sendIss, .p .agreed, .p .recvEarly]
  | .sendMaxLeBuf => [.p .state, .p .sendMax, .p .sendUna, .p .sendIss, .p .sendBuffer, .p .sendFin]
  | .timeWaitOnly => [.p .state, .p .orphaned, .t .timeWait]
  | .userTimeoutValid =>
    [.t .userTimeoutAt, .p .userTimeoutMs, .p .state, .p .sendUna, .p .sendMax, .p .keepAliveMs,
      .p .probesUnanswered]
  | .rttMinFloor => [.t .rttConfig]
  | .timersWake =>
    [.t .wake, .p .timersRetransmit, .p .timersAck, .t .timeWait, .t .persist, .t .idleTimer]

/-- The clauses `RowsInv` carries for every occupied slot (the others are
`SlotInv` only). -/
def SClause.inRows : SClause → Bool
  | .timeWaitOnly | .userTimeoutValid | .rttMinFloor | .timersWake => false
  | _ => true

/-- One clause is kept by a step that keeps every part it reads. -/
theorem SClause.frame {Bf Rn : Type} {config : memory.Config} {row row' : conn.Conn Bf Rn}
    (c : SClause) (hs : ∀ q ∈ c.reads, q.Same row row') (h : c.holds config row) :
    c.holds config row' := by
  cases c
  case liveNoReset =>
    have e1 : row'.state = row.state := hs (.p .state) (by decide)
    have e2 : row'.reset = row.reset := hs (.t .reset) (by decide)
    show row'.state ≠ .Closed → row'.reset = conn.Reset.None
    rw [e1, e2]; exact h
  case liveNoCloseReport =>
    have e1 : row'.state = row.state := hs (.p .state) (by decide)
    have e2 : row'.reports.close = row.reports.close := hs .closeReport (by decide)
    show row'.state ≠ .Closed → row'.reports.close = conn.CloseReport.None
    rw [e1, e2]; exact h
  case estFinNone =>
    have e1 : row'.state = row.state := hs (.p .state) (by decide)
    have e2 : row'.send.fin = row.send.fin := hs (.p .sendFin) (by decide)
    show row'.state = .Established → row'.send.fin = .None
    rw [e1, e2]; exact h
  case estRecvFin =>
    have e1 : row'.state = row.state := hs (.p .state) (by decide)
    have e2 : row'.recv.fin = row.recv.fin := hs (.p .recvFin) (by decide)
    show row'.state = .Established → row'.recv.fin = false
    rw [e1, e2]; exact h
  case retransLimits =>
    have e1 : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms := hs .r2Syn (by decide)
    show row'.retrans.r2_syn_ms = 180000#u64
    rw [e1]; exact h
  case nextRttDefault =>
    have e1 : row'.next_rtt_config = row.next_rtt_config := hs .nextRttConfig (by decide)
    show row'.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
    rw [e1]; exact h
  case synUnaIss =>
    have e1 : row'.state = row.state := hs (.p .state) (by decide)
    have e2 : row'.send.una = row.send.una := hs (.p .sendUna) (by decide)
    have e3 : row'.send.iss = row.send.iss := hs (.p .sendIss) (by decide)
    show HasFourTuple row'.state →
      ((row'.state = .SynSent ∨ row'.state = .SynReceived) → row'.send.una = row'.send.iss) ∧
      (row'.send.una = row'.send.iss →
        row'.state = .SynSent ∨ row'.state = .SynReceived ∨ row'.state = .FinWait1 ∨
          row'.state = .Closing)
    rw [e1, e2, e3]; exact h
  case preSyncClean =>
    have e1 : row'.state = row.state := hs (.p .state) (by decide)
    have e2 : row'.recv.edge = row.recv.edge := hs (.p .recvEdge) (by decide)
    have e3 : row'.recv.next = row.recv.next := hs (.p .recvNext) (by decide)
    have e4 : row'.send.fin = row.send.fin := hs (.p .sendFin) (by decide)
    have e5 : row'.recv.fin = row.recv.fin := hs (.p .recvFin) (by decide)
    have e6 : row'.recv_buffer = row.recv_buffer := hs (.p .recvBuffer) (by decide)
    have e7 : row'.send.max = row.send.max := hs (.p .sendMax) (by decide)
    have e8 : row'.send.iss = row.send.iss := hs (.p .sendIss) (by decide)
    have e9 : row'.agreed = row.agreed := hs (.p .agreed) (by decide)
    have e10 : row'.early = row.early := hs (.p .recvEarly) (by decide)
    show (row'.state = .Closed →
        row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
      (row'.state = .Listen →
        row'.send.fin = conn.Fin.None ∧ row'.recv.fin = false ∧
        row'.recv_buffer.len = 0#usize ∧
        row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
      (row'.state = .SynSent →
        row'.recv.fin = false ∧ row'.recv_buffer.len = 0#usize ∧
        row'.send.max.val ≤ row'.send.iss.val + 1 ∧
        row'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        row'.early.len = 0#usize)
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]; exact h
  case sendMaxLeBuf =>
    have e1 : row'.state = row.state := hs (.p .state) (by decide)
    have e2 : row'.send.max = row.send.max := hs (.p .sendMax) (by decide)
    have e3 : row'.send.una = row.send.una := hs (.p .sendUna) (by decide)
    have e4 : row'.send.iss = row.send.iss := hs (.p .sendIss) (by decide)
    have e5 : row'.send_buffer = row.send_buffer := hs (.p .sendBuffer) (by decide)
    have e6 : row'.send.fin = row.send.fin := hs (.p .sendFin) (by decide)
    have et : textStart row' = textStart row := by unfold textStart; rw [e3, e4]
    show HasFourTuple row'.state →
      row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
        (match row'.send.fin with
          | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)
    rw [e1, e2, e3, e5, e6, et]; exact h
  case timeWaitOnly =>
    have e1 : row'.state = row.state := hs (.p .state) (by decide)
    have e2 : row'.timers.time_wait = row.timers.time_wait ∧ row'.tw_at_far = row.tw_at_far :=
      hs (.t .timeWait) (by decide)
    have e3 : row'.incarnation.tw_at_far = row.incarnation.tw_at_far := e2.2
    have owner : row'.orphaned = row.orphaned := hs (.p .orphaned) (by decide)
    show ClosingTimerInactive row' →
      row'.timers.time_wait = seq.FAR ∧ row'.incarnation.tw_at_far = false
    unfold ClosingTimerInactive
    rw [e1, owner, e2.1, e3]
    exact h
  case userTimeoutValid =>
    have e1 : row'.user_timeout_at = row.user_timeout_at := hs (.t .userTimeoutAt) (by decide)
    have e2 : row'.user_timeout_ms = row.user_timeout_ms := hs (.p .userTimeoutMs) (by decide)
    have e3 : row'.state = row.state := hs (.p .state) (by decide)
    have e4 : row'.send.una = row.send.una := hs (.p .sendUna) (by decide)
    have e5 : row'.send.max = row.send.max := hs (.p .sendMax) (by decide)
    have e6 : row'.keep_alive_ms = row.keep_alive_ms := hs (.p .keepAliveMs) (by decide)
    have e7 : row'.probes_unanswered = row.probes_unanswered :=
      hs (.p .probesUnanswered) (by decide)
    show row'.user_timeout_at ≠ seq.FAR →
      row'.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple row'.state ∧
      (row'.send.una.val < row'.send.max.val ∨
       (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val))
    rw [e1, e2, e3, e4, e5, e6, e7]; exact h
  case rttMinFloor =>
    have e1 : row'.rtt_config = row.rtt_config := hs (.t .rttConfig) (by decide)
    show 1000 ≤ row'.rtt_config.minimum.val ∧
      row'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 }
    rw [e1]; exact h
  case timersWake =>
    have e1 : row'.timers.wake = row.timers.wake := hs (.t .wake) (by decide)
    have e2 : row'.timers.retransmit = row.timers.retransmit :=
      hs (.p .timersRetransmit) (by decide)
    have e3 : row'.timers.ack = row.timers.ack := hs (.p .timersAck) (by decide)
    have e4 : row'.timers.time_wait = row.timers.time_wait ∧ row'.tw_at_far = row.tw_at_far :=
      hs (.t .timeWait) (by decide)
    have e5 : row'.timers.persist = row.timers.persist := hs (.t .persist) (by decide)
    have e6 : row'.timers.idle = row.timers.idle := hs (.t .idleTimer) (by decide)
    show row'.timers.wake.val =
      min row'.timers.retransmit.val
        (min row'.timers.ack.val
          (min row'.timers.time_wait.val
            (min row'.timers.persist.val row'.timers.idle.val)))
    rw [e1, e2, e3, e4.1, e5, e6]; exact h

/-- Whether a step changing the parts in `changed` touches clause `c`. -/
def SClause.Touched (changed : List SPart) (c : SClause) : Bool :=
  c.reads.any (fun q => decide (q ∈ changed))

/-- The frame with the step's changed parts: every part outside `changed` is
kept, so a clause reading none of them is kept. -/
theorem SClause.keep {Bf Rn : Type} {config : memory.Config} {row row' : conn.Conn Bf Rn}
    {c : SClause} (h : c.holds config row) (changed : List SPart)
    (hrow : ∀ q, q ∉ changed → q.Same row row') (hu : c.Touched changed = false) :
    c.holds config row' := by
  refine c.frame (fun q hq => hrow q fun hc => ?_) h
  simp only [SClause.Touched, List.any_eq_false, decide_eq_true_eq] at hu
  exact hu q hq hc

variable {M Bf Rn Rw Ow : Type}

/-- The clauses of a slot under `SlotInv`. -/
theorem SClause.ofSlotInv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {clk : U64} {ro ao : Bool}
    {i : Usize} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey cs l clk ro ao i row) (c : SClause) :
    c.holds config row := by
  cases c
  case liveNoReset => exact h.live_no_reset
  case liveNoCloseReport => exact h.live_no_close_report
  case estFinNone => exact h.est_fin_none
  case estRecvFin => exact h.est_recv_fin
  case retransLimits => exact h.retrans_limits_wf
  case nextRttDefault => exact h.next_rtt_default
  case synUnaIss => exact h.syn_una_iss_sync
  case preSyncClean => exact h.pre_sync_clean
  case sendMaxLeBuf => exact h.send_max_le_buf
  case timeWaitOnly => exact h.time_wait_only
  case userTimeoutValid => exact h.user_timeout_valid
  case rttMinFloor => exact h.rtt_min_floor
  case timersWake => exact h.timers_wake_eq

/-- The clauses `RowsInv` carries for an occupied slot. -/
theorem SClause.ofRowsInv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (h : RowsInv mem laws config key cookieKey s cs l) (slot : SlotSome mem s i row) (c : SClause)
    (hc : c.inRows = true) : c.holds config row := by
  cases c
  case liveNoReset => exact h.live_no_reset i row slot
  case liveNoCloseReport => exact h.live_no_close_report i row slot
  case estFinNone => exact h.est_fin_none i row slot
  case estRecvFin => exact h.est_recv_fin i row slot
  case retransLimits => exact h.retrans_limits_wf i row slot
  case nextRttDefault => exact h.next_rtt_default i row slot
  case synUnaIss => exact h.syn_una_iss_sync i row slot
  case preSyncClean => exact h.pre_sync_clean i row slot
  case sendMaxLeBuf => exact h.send_max_le_buf i row slot
  all_goals exact absurd hc (by decide)

end TcpLayerTopSlotRowFrame

#print axioms TcpLayerTopSlotRowFrame.SClause.frame
#print axioms TcpLayerTopSlotRowFrame.SClause.keep
#print axioms TcpLayerTopSlotRowFrame.SClause.ofSlotInv
#print axioms TcpLayerTopSlotRowFrame.SClause.ofRowsInv

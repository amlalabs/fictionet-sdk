import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Walk
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveTextReturnsWithHeldFin
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants

/-! # Phase 1 (`Handshake`): `arrive_open_with` on a `SYN-RECEIVED` row

Per-function `*_spec` lemmas taking a `SYN-RECEIVED` row's arrival from
`arrive_open_with` down to `arrive_open_general_with` (RFC 9293 §3.10.7.4):

* `wire_ok`: `seq.wire` is total.
* `can_reopen_time_wait_not_tw_spec`: only a `TIME-WAIT` row reopens.
* `arrive_open_synReceived_spec`: `arrive_open` on a `SYN-RECEIVED` row never
  takes the header-predicted path (it needs `ESTABLISHED`): `arrive_open_general`.
* `arrive_open_with_synReceived_spec`: `arrive_open_with` on a `SYN-RECEIVED`
  row is `arrive_open_general_with`, with the segment's SACK blocks and CE
  mark or none of them.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvOpen

theorem wire_ok (x : U64) : ∃ w, seq.wire x = ok w := by
  unfold seq.wire; simp only [lift, bind_ok]; exact ⟨_, rfl⟩

theorem can_reopen_time_wait_not_tw_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (h : c.incarnation.state ≠ .TimeWait) :
    arrive.Conn.can_reopen_time_wait bR bM eR eM c sg = ok false := by
  unfold arrive.Conn.can_reopen_time_wait arrive.Conn.time_wait_syn_freshness
  cases hs : c.incarnation.state <;> first | exact absurd hs h | simp [hs]

private theorem rebind_self {B E : Type} (c : conn.Conn B E) (S : conn.State) (I : conn.Idle)
    (T : conn.Stamps) (F : conn.Fin)
    (h1 : c.incarnation.state = S) (h2 : c.incarnation.idle = I) (h3 : c.incarnation.agreed.stamps = T) (h4 : c.incarnation.send.fin = F) :
    ({ c with incarnation.state := S, incarnation.idle := I, incarnation.agreed := { c.incarnation.agreed with stamps := T },
              incarnation.send := { c.incarnation.send with fin := F } } : conn.Conn B E) = c := by
  subst h1 h2 h3 h4; rfl

/-- `arrive_open` on a `SYN-RECEIVED` row: the header-predicted path
needs `ESTABLISHED`, so the segment takes `arrive_open_general`. -/
theorem arrive_open_synReceived_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8) (h : c.incarnation.state = .SynReceived) :
    arrive.Conn.arrive_open bR bM eR eM c sg bytes =
      arrive.Conn.arrive_open_general bR bM eR eM c sg bytes := by
  obtain ⟨w, hw⟩ := wire_ok c.incarnation.recv.next
  have hbp := TcpLayerArrive.paws_rejects_fields_eq bR bM eR eM c sg.flags sg.stamps
  unfold arrive.Conn.arrive_open
  simp only [lift, bind_ok]
  rw [hw]
  simp only [h]
  cases hf : c.incarnation.send.fin <;> cases hi : c.incarnation.idle <;> cases ht : c.incarnation.agreed.stamps <;>
    simp only [bind_ok, uncurry_apply_pair] <;>
    simp only [← h, ← hi, ← ht, ← hf] <;>
    rw [hbp, bind_ok] <;>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The selected receive and the following crossing option write on a SYN-RECEIVED row. -/
theorem arrive_open_with_synReceived_run {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hsr : c.incarnation.state = .SynReceived) :
    ∃ (sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool),
      arrive.Conn.arrive_open_with bR bM eR eM c decoded sg bytes ends ce now =
        (do
          let (reply, row) ← arrive.Conn.arrive_open_general_with bR bM eR eM c sg bytes sack sackLen ce'
          match c.incarnation.send_cold.crossing with
          | .Awaited =>
            let next ← arrive.Conn.crossing_syn_ack bR bM eR eM row sg
            ok (reply, next)
          | .Settled => ok (reply, row)
          | .Arrived => ok (reply, row)) ∧
      (ce' = true → ce = true) ∧ (c.incarnation.agreed.ecn = .On → ce' = ce) := by
  unfold arrive.Conn.arrive_open_with
  have absent : arrive.Conn.time_wait_syn_freshness bR bM eR eM c sg = ok none := by
    simp [arrive.Conn.time_wait_syn_freshness, hsr]
  rw [absent, bind_ok, TcpLayerTopDataGeneralRowWith.crossing_awaited_read, hsr, bind_ok]
  obtain ⟨ha, hha⟩ : ∃ ha, arrive.has sg.flags arrive.ACK = ok ha := by
    unfold arrive.has; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  rw [hha, bind_ok]
  have hag : ∀ (e : conn.Ecn) (k : conn.Sack), c.incarnation.agreed.ecn = e → c.incarnation.agreed.sack = k →
      ({ c with incarnation.agreed := { c.incarnation.agreed with sack := k, ecn := e } } : conn.Conn B E) = c := by
    intro e k h1 h2; subst h1 h2; rfl
  have repack (run : Result (arrive.Reply × conn.Conn B E)) :
      (do
        let (row, reply) ← (do let (reply, row) ← run; ok (row, reply))
        if (match conn.State.SynReceived, c.incarnation.send_cold.crossing with
            | .SynReceived, .Awaited => true
            | _, _ => false) then
          let next ← arrive.Conn.crossing_syn_ack bR bM eR eM row sg
          ok (reply, next)
        else ok (reply, row)) =
      (do
        let (reply, row) ← run
        match c.incarnation.send_cold.crossing with
        | .Awaited =>
          let next ← arrive.Conn.crossing_syn_ack bR bM eR eM row sg
          ok (reply, next)
        | .Settled => ok (reply, row)
        | .Arrived => ok (reply, row)) := by
    simp only [bind_tc_eq, Std.bind_assoc]
    congr 1
    funext pair
    rcases pair with ⟨reply, row⟩
    cases c.incarnation.send_cold.crossing <;>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  cases he : c.incarnation.agreed.ecn <;> cases hk : c.incarnation.agreed.sack <;>
    simp only [bind_ok, uncurry_apply_pair, hag _ _ he hk] <;>
    split
  all_goals
    first
    | exact ⟨decoded.options.sack, decoded.options.sack_len, ce, repack _, id, fun _ => rfl⟩
    | (simp only [arrive_open_synReceived_spec bR bM eR eM c sg bytes hsr,
         arrive.Conn.arrive_open_general]
       -- Not taken: the selection test failed, so with ECN on the segment carried no CE mark.
       exact ⟨Array.repeat 4#usize { left := 0#u32, right := 0#u32 }, 0#u8, false,
         repack _, (fun h => nomatch h), fun hOn => by clear repack hag; cases ce <;> simp_all⟩)

/-- Outside an awaited crossing the receive result already is the final row. -/
theorem arrive_open_with_synReceived_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hsr : c.incarnation.state = .SynReceived)
    (inactive : c.incarnation.send_cold.crossing ≠ .Awaited) :
    ∃ (sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool),
      arrive.Conn.arrive_open_with bR bM eR eM c decoded sg bytes ends ce now =
        arrive.Conn.arrive_open_general_with bR bM eR eM c sg bytes sack sackLen ce' ∧
      (ce' = true → ce = true) ∧ (c.incarnation.agreed.ecn = .On → ce' = ce) := by
  obtain ⟨sack, len, mark, run, readMark⟩ :=
    arrive_open_with_synReceived_run bR bM eR eM c decoded sg bytes ends ce now hsr
  refine ⟨sack, len, mark, ?_, readMark⟩
  rw [run]
  cases tag : c.incarnation.send_cold.crossing
  case Awaited => exact (inactive tag).elim
  all_goals
    calc
      _ = Std.bind _ Result.ok := by rfl
      _ = _ := Std.bind_pure _

section controls

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem crossing_options_total (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (sg : arrive.Seg) (windowScale : Option U8) :
    ∃ row, arrive.Conn.crossing_syn_ack bR bM eR eM c sg = ok row := by
  by_cases marked : c.incarnation.send_cold.crossing = .Arrived
  · have hasRun (bit : U8) : arrive.has sg.flags bit = ok ((sg.flags &&& bit) != 0#u8) := by
      unfold arrive.has; simp only [lift, bind_ok]
    have capacity : ring.Ring.capacity bR bM c.recv_buffer = ok (lw.view c.recv_buffer.storage).len := by
      unfold ring.Ring.capacity
      rw [lw.as_ref, bind_ok]
    obtain ⟨shift, shiftRun, _⟩ := TcpLayerTopHandshakeConnSpecs.shift_for_spec
      (lw.view c.recv_buffer.storage).len
    have clamp (shift : U8) :
        (if shift > 14#u8 then ok 14#u8 else ok shift) =
          (ok (if shift > 14#u8 then 14#u8 else shift) : Result U8) := by
      split <;> rfl
    have refreshed (x : conn.Conn B E) :
        ∃ row, conn.Conn.refresh_cold_mask bR bM eR eM x = ok row := by
      obtain ⟨_, run, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM x
      exact ⟨_, run⟩
    unfold arrive.Conn.crossing_syn_ack
    simp only [marked, bind_ok, uncurry_apply_pair, ↓reduceIte, hasRun]
    split <;> cases scale : c.incarnation.agreed.scaling <;> cases windowScale <;>
      simp only [scale, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        capacity, shiftRun, clamp] <;>
      exact refreshed _
  · exact ⟨c, TcpLayerArrive.crossing_syn_ack_inactive bR bM eR eM c sg marked⟩

private theorem has_saved_readback (state : conn.ReopenState) :
    conn.ReopenState.has_saved state = ok state.saved.isSome := by
  cases h : state.saved <;> simp [conn.ReopenState.has_saved, h]

private theorem rebind_state (c : conn.Conn B E) (state : c.incarnation.state = .SynReceived) :
    ({ c with incarnation.state := .SynReceived } : conn.Conn B E) = c := by
  rw [← state]

private theorem rebind_opened (c : conn.Conn B E) (state : c.incarnation.state = .SynReceived)
    (opened : conn.Opened) (same : c.incarnation.opened = opened) :
    ({ c with incarnation.state := .SynReceived, incarnation.opened := opened } : conn.Conn B E) = c := by
  rw [← state, ← same]

/-- The SYN control transition returns after restoring a saved connection,
returning a passive connection to LISTEN, or applying its challenge bucket. -/
theorem arrive_open_syn_received_total (c : conn.Conn B E) (seg : arrive.Seg)
    (state : c.incarnation.state = .SynReceived) (issBound : c.incarnation.send.iss.val < 2 ^ 62) :
    ∃ row, arrive.Conn.arrive_open_syn bR bM eR eM c seg = ok row := by
  unfold arrive.Conn.arrive_open_syn
  simp only [bind_ok, state, uncurry_apply_pair, ↓reduceIte, has_saved_readback]
  by_cases restore : (c.reopen.from_tw && c.reopen.saved.isSome) = true
  · simp only [restore, ↓reduceIte, rebind_state _ state]
    cases saved : c.reopen.saved with
    | none => simp [saved] at restore
    | some prev =>
      obtain ⟨_, run, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec bR bM eR eM c prev saved
      obtain ⟨_, checked, _⟩ :=
        TcpLayerTopTimersTickRto.restore_time_wait_at_spec bR bM eR eM c _ c.now prev saved run
      exact ⟨_, checked⟩
  · simp only [restore, Bool.false_eq_true, ↓reduceIte]
    cases opened : c.incarnation.opened with
    | Active =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        rebind_opened c state .Active opened]
      obtain ⟨row1, run1, frame, _⟩ := TcpLayerTopDataArriveAck.conn_owe_challenge_ack_spec bR bM eR eM c
      rw [run1, bind_ok]
      split
      · rw [TcpLayerArrive.has_ack, bind_ok]
        split
        · have bound : row1.incarnation.send.iss.val < 2 ^ 62 := by rw [frame]; exact issBound
          obtain ⟨row, run, _⟩ := TcpLayerArrive.crossing_arrived_run bR bM eR eM row1 seg bound
          rw [run, bind_ok]
          exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    | Passive =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, rebind_opened c state .Passive opened]
      obtain ⟨_, row, _, run, _⟩ := TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM c
      exact ⟨row, run⟩

private theorem reset_syn_received_total (c : conn.Conn B E)
    (state : c.incarnation.state = .SynReceived) :
    ∃ row, arrive.Conn.reset bR bM eR eM c = ok row := by
  unfold arrive.Conn.reset
  simp only [state, bind_ok, uncurry_apply_pair, has_saved_readback, Bool.true_and]
  by_cases restore : (c.reopen.from_tw && c.reopen.saved.isSome) = true
  · simp only [restore, ↓reduceIte, rebind_state _ state]
    cases saved : c.reopen.saved with
    | none => simp [saved] at restore
    | some prev =>
      obtain ⟨_, run, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec bR bM eR eM c prev saved
      obtain ⟨_, checked, _⟩ :=
        TcpLayerTopTimersTickRto.restore_time_wait_at_spec bR bM eR eM c _ c.now prev saved run
      exact ⟨_, checked⟩
  · simp only [restore, ↓reduceIte, bind_ok]
    cases opened : c.incarnation.opened with
    | Passive =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, rebind_opened c state .Passive opened]
      obtain ⟨_, heard, _, run, _⟩ := TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM c
      have refreshed (x : conn.Conn B E) (g : conn.Conn B E → conn.Conn B E) :
          ∃ row, (do let y ← conn.Conn.refresh_cold_mask bR bM eR eM x; ok (g y)) = ok row := by
        obtain ⟨mask, finish, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM x
        exact ⟨_, by rw [finish, bind_ok]⟩
      simp only [run, lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
      by_cases queued : UScalar.cast .U64 c.send_buffer.len > 0#u64
      · simp only [queued, ↓reduceIte, bind_ok]
        exact refreshed _ _
      · simp only [queued, ↓reduceIte, bind_ok]
        exact refreshed _ _
    | Active =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      let reported := { c with reports := { c.reports with close := conn.CloseReport.Refused, pending := true } }
      have rebind :
          ({ c with
            incarnation := { c.incarnation with state := .SynReceived, opened := .Active }
            reports := { c.reports with close := conn.CloseReport.Refused, pending := true } } :
            conn.Conn B E) = reported := by
        rw [← state, ← opened]
      have closed : ∃ row, arrive.Conn.close_row bR bM eR eM reported = ok row := by
        unfold arrive.Conn.close_row
        simp only [lift, bind_ok]
        cases reported.reset <;> simp only [bind_ok, uncurry_apply_pair] <;> exact ⟨_, rfl⟩
      obtain ⟨next, closeRun⟩ := closed
      rw [rebind, closeRun, bind_ok]
      simp only [ring.Ring.clear, assemble.Runs.clear, lift, bind_ok]
      let drained := { next with
        send_buffer := { next.send_buffer with start := 0#usize, len := 0#usize },
        recv_buffer := { next.recv_buffer with start := 0#usize, len := 0#usize },
        early := { next.early with len := 0#usize, dropped := 0#u64 }, sacked := { next.sacked with len := 0#usize, dropped := 0#u64 } }
      obtain ⟨mask, drainedRun, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM drained
      refine ⟨{ drained with incarnation.cold_mask := mask, changed := true }, ?_⟩
      change Std.bind (conn.Conn.refresh_cold_mask bR bM eR eM drained)
        (fun row => ok { row with changed := true }) = _
      rw [drainedRun, bind_ok]

/-- A SYN-RECEIVED row returns when it receives a reset at, outside,
or elsewhere inside its receive window. -/
theorem arrive_reset_syn_received_total (c : conn.Conn B E) (sequence : U32)
    (state : c.incarnation.state = .SynReceived) (bounded : c.incarnation.recv.next.val < 2 ^ 62) :
    ∃ row, arrive.Conn.arrive_reset bR bM eR eM c sequence = ok row := by
  obtain ⟨pos, posRun, _⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.incarnation.recv.next sequence bounded)
  unfold arrive.Conn.arrive_reset
  rw [posRun, bind_ok]
  split
  · exact reset_syn_received_total bR bM eR eM c state
  · unfold conn.Conn.receive_window
    obtain ⟨wnd, wndRun, wndVal⟩ := TcpLayerScoreboard.ok_of_spec
      (TcpLayerAcceptable.sub0_spec c.incarnation.recv.edge c.incarnation.recv.next)
    have bound : c.incarnation.recv.next.val + wnd.val < 2 ^ 64 := by
      have nextBound : c.incarnation.recv.next.val < 2 ^ 64 := by scalar_tac
      have edgeBound : c.incarnation.recv.edge.val < 2 ^ 64 := by scalar_tac
      omega
    obtain ⟨inside, inRun, _⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.in_window_spec c.incarnation.recv.next wnd pos bound)
    rw [wndRun, bind_ok, inRun, bind_ok]
    split
    · obtain ⟨row, run, _, _⟩ := TcpLayerTopDataArriveAck.conn_owe_challenge_ack_spec bR bM eR eM c
      rw [run, bind_ok]
      split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

end controls

#print axioms arrive_open_syn_received_total
#print axioms arrive_reset_syn_received_total

end TcpLayerTopHandshakeSynRecvOpen

namespace TcpLayerTopHandshakeSynRecvClassifyAck

variable {B E : Type}

/-- Whether no FIN was queued or sent. -/
def finNone : conn.Fin → Bool
  | .None => true
  | _ => false

/-- The row `arrive_ack_with` makes of a `SYN-RECEIVED` row whose ACK passes
SND.UNA (RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE):
ESTABLISHED, or FIN-WAIT-1 when a CLOSE queued a FIN (section 3.10.4); the
send window `w`, MAX.SND.WND `mw`, SND.WL1 `wl1` and SND.WL2 `wl2` taken, and the cold
mask `cm` refreshed. -/
def synAckedRow (c : conn.Conn B E) (w mw wl1 wl2 : U64) (cm : U8) : conn.Conn B E :=
  { c with
    incarnation.state := if finNone c.incarnation.send.fin then .Established else .FinWait1,
    changed := true,
    incarnation.cold_mask := cm,
    incarnation.send := { c.incarnation.send with window := w, wl1 := wl1, wl2 := wl2, max_window := mw } }

theorem synAckedRow_state (c : conn.Conn B E) (w mw wl1 wl2 : U64) (cm : U8) :
    (synAckedRow c w mw wl1 wl2 cm).state = .Established ∨
      (synAckedRow c w mw wl1 wl2 cm).state = .FinWait1 := by
  unfold synAckedRow
  cases finNone c.incarnation.send.fin
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The advancing handshake ACK opens ESTABLISHED only without a queued or sent FIN. -/
theorem synAckedRow_established_fin_none (c : conn.Conn B E) (w mw wl1 wl2 : U64) (cm : U8)
    (established : (synAckedRow c w mw wl1 wl2 cm).state = .Established) :
    (synAckedRow c w mw wl1 wl2 cm).send.fin = .None := by
  cases fin : c.incarnation.send.fin <;> simp [synAckedRow, finNone, fin] at established ⊢

#print axioms synAckedRow_established_fin_none

end TcpLayerTopHandshakeSynRecvClassifyAck

namespace TcpLayerTopHandshakeSynRecvOpen

open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow finNone)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec sub0_spec)

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `arrive_ack_with` on a `SYN-RECEIVED` row with an acceptable ACK of new data: the
ordinary ACK handler on the row `ack_of_syn` leaves, whose cold mask keeps the deferred and
Limited Transmit bits (`refresh_cold_mask`). -/
theorem arrive_ack_syn_received_accept (c : conn.Conn B E) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hst : c.incarnation.state = .SynReceived)
    (hR2 : c.incarnation.recv.next.val < 2 ^ 62) (hsh : c.incarnation.agreed.send_shift.val ≤ 14)
    (ack : U64) (hack : seq.lift_seq c.incarnation.send.una sg.ack = ok ack)
    (hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val)
    (hin2 : ack.val ≤ c.incarnation.send.max.val)
    (hlt : c.incarnation.send.una.val < ack.val) :
    ∃ (w mw wl1 : U64) (cm : U8),
      w.val = sg.window.val * 2 ^ c.incarnation.agreed.send_shift.val ∧
      mw.val = max c.incarnation.send.max_window.val w.val ∧
      seq.lift_seq c.incarnation.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      cm.val &&& conn.COLD_LIMITED.val = c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val ∧
      TcpLayerTopInv.ColdMaskSound (synAckedRow c w mw wl1 ack cm) ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
        arrive.Conn.accept_ack iR iM eR eM (synAckedRow c w mw wl1 ack cm) sg sack sack_len ack := by
  obtain ⟨low, hlow, hlowv⟩ := ok_of_spec (sub0_spec c.incarnation.send.una c.incarnation.send.max_window)
  obtain ⟨w, hw, hw_eq⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec sg.window c.incarnation.agreed.send_shift hsh
  obtain ⟨wl1, hwl1, -⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sg.seq hR2)
  have hrange : ((ack < low) || (ack > c.incarnation.send.max)) = false := by
    have lower : ¬ ack < low := by
      intro h
      have : ack.val < low.val := h
      omega
    have upper : ¬ ack > c.incarnation.send.max := by
      intro h
      exact Nat.not_lt_of_ge hin2 h
    simp [lower, upper]
  obtain ⟨mw, cm, maxEq, hcm, hdef, hsound, heq⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_syn_recv_accept_spec iR iM eR eM c sg
      sack sack_len ack low w wl1 hack hlow hrange hst hlt hwl1 hw
  have rowEq : synAckedRow c w mw wl1 ack cm =
      { c with
        incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1
        changed := true
        incarnation.cold_mask := cm
        incarnation.send := { c.incarnation.send with window := w, max_window := mw, wl1 := wl1, wl2 := ack } } := by
    unfold synAckedRow finNone
    cases c.incarnation.send.fin <;> rfl
  refine ⟨w, mw, wl1, cm, hw_eq, ?_, hwl1, hdef,
    (by have l := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_lim iR iM eR eM _ _ hcm; exact l), ?_, ?_⟩
  · rw [maxEq]; exact TcpLayerTopCloseArriveAckOfSynSpec.max_if_val w _
  · rw [rowEq]; exact hsound
  · rw [rowEq]; exact heq

#print axioms arrive_ack_syn_received_accept

/-- `arrive_ack_with` on a `SYN-RECEIVED` row. `ack` is SEG.ACK lifted near
SND.UNA. -/
theorem arrive_ack_syn_received_stage (c : conn.Conn B E) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hst : c.incarnation.state = .SynReceived) (hU2 : c.incarnation.send.una.val < 2 ^ 62)
    (hR2 : c.incarnation.recv.next.val < 2 ^ 62) (hsh : c.incarnation.agreed.send_shift.val ≤ 14) :
    ∃ ack : U64, seq.lift_seq c.incarnation.send.una sg.ack = ok ack ∧
      ((ack.val < c.incarnation.send.una.val - c.incarnation.send.max_window.val ∨ c.incarnation.send.max.val < ack.val) →
        arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
          ok (.Drop, { c with incarnation.ack_owed := true })) ∧
      (c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val → ack.val ≤ c.incarnation.send.max.val →
        ack.val ≤ c.incarnation.send.una.val →
        arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
          ok (.Reset (.Reset sg.ack), c)) ∧
      (c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val → ack.val ≤ c.incarnation.send.max.val →
        c.incarnation.send.una.val < ack.val →
        ∃ (w mw wl1 : U64) (cm : U8),
          w.val = sg.window.val * 2 ^ c.incarnation.agreed.send_shift.val ∧
          mw.val = max c.incarnation.send.max_window.val w.val ∧
          seq.lift_seq c.incarnation.recv.next sg.seq = ok wl1 ∧
          (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          TcpLayerTopInv.ColdMaskSound (synAckedRow c w mw wl1 ack cm) ∧
          arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len =
            arrive.Conn.accept_ack iR iM eR eM (synAckedRow c w mw wl1 ack cm) sg sack sack_len ack) := by
  obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.una sg.ack hU2)
  obtain ⟨low, hlow, hlowv⟩ := ok_of_spec (sub0_spec c.incarnation.send.una c.incarnation.send.max_window)
  refine ⟨ack, hack, fun hout => ?_, fun hin1 hin2 hle => ?_, fun hin1 hin2 hlt => ?_⟩
  · have hc : ((decide (ack < low)) || (decide (ack > c.incarnation.send.max))) = true := by
      rcases hout with h | h
      · have h' : ack < low := by show ack.val < low.val; omega
        simp [h']
      · have h' : ack > c.incarnation.send.max := by show c.incarnation.send.max.val < ack.val; exact h
        simp [h']
    unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    simp only [hc, ↓reduceIte]
  · have hc : ((decide (ack < low)) || (decide (ack > c.incarnation.send.max))) = false := by
      have h1 : ¬ (ack < low) := fun h => by have : ack.val < low.val := h; omega
      have h2 : ¬ (ack > c.incarnation.send.max) := fun h => by have : c.incarnation.send.max.val < ack.val := h; omega
      simp [h1, h2]
    unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    have hle' : ack ≤ c.incarnation.send.una := hle
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hst, bind_ok, uncurry_apply_pair, hle',
      decide_true, Bool.and_self, rebind_state c hst]
  · obtain ⟨w, mw, wl1, cm, a1, a2, a3, a4, -, a5, a6⟩ :=
      arrive_ack_syn_received_accept iR iM eR eM c sg sack sack_len hst hR2 hsh ack hack hin1 hin2 hlt
    exact ⟨w, mw, wl1, cm, a1, a2, a3, a4, a5, a6⟩

#print axioms arrive_ack_syn_received_stage

/-- The SYN-RECEIVED dispatcher handles rejecting ACKs itself. For a
valid advancing ACK it passes the exact row after ACK-of-SYN to the ordinary
ACK handler. Its successful text continuation is total for the real row. -/
theorem arrive_open_syn_received_returns_of_accept_ack
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (state : c.incarnation.state = .SynReceived)
    (rcvLow : 4294967296 ≤ c.incarnation.recv.next.val)
    (rcvHi : c.incarnation.recv.next.val < seq.LIMIT.val)
    (sndHi : c.incarnation.send.iss.val < seq.LIMIT.val) (unaHi : c.incarnation.send.una.val < seq.LIMIT.val)
    (shift : c.incarnation.agreed.send_shift.val ≤ 14)
    (win : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (edge : c.incarnation.recv.edge.val < seq.LIMIT.val)
    (ordered : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (ring : TcpLayerTopInv.RingWf lwB c.recv_buffer)
    (early : TcpLayerSackInv.RunsInv lwE c.early c.incarnation.recv.next.val
      (c.incarnation.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)))
    (fit : seg.at.val + seg.text.val ≤ bytes.length) (text : seg.text.val ≤ 65535)
    (accept :
      ∀ (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8)
        (w mw wl1 ack : U64) (cm : U8),
        w.val = seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val →
        mw.val = max c.incarnation.send.max_window.val w.val →
        c.incarnation.send.una.val < ack.val → ack.val ≤ c.incarnation.send.max.val →
        TcpLayerTopInv.ColdMaskSound (synAckedRow c w mw wl1 ack cm) →
        ∃ step next,
          arrive.Conn.accept_ack iR iM eR eM (synAckedRow c w mw wl1 ack cm) seg sack len ack =
            ok (step, next) ∧
          (step = .Go → TcpLayerTopInv.ColdMaskSound next ∧
            next.incarnation.recv = c.incarnation.recv ∧ next.incarnation.state ≠ .SynReceived)) :
    ∃ reply next, arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now = ok (reply, next) := by
  obtain ⟨sack, len, mark, select, _⟩ :=
    arrive_open_with_synReceived_run iR iM eR eM c decoded seg bytes ends ce now state
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have rcv : c.incarnation.recv.next.val < 2 ^ 62 := by rwa [← limit]
  have una : c.incarnation.send.una.val < 2 ^ 62 := by rwa [← limit]
  have receives : ∃ reply next,
      arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack len mark =
        ok (reply, next) := by
    apply TcpLayerTopCloseArriveWalk.arrive_open_general_with_total_of_branches
      iR iM eR eM c seg bytes sack len mark rcvLow rcvHi win text sndHi
      (arrive_reset_syn_received_total iR iM eR eM c seg.seq state rcv)
      (arrive_open_syn_received_total iR iM eR eM c seg state (by rwa [← limit]))
    obtain ⟨ack, _, drop, reject, advance⟩ :=
      arrive_ack_syn_received_stage iR iM eR eM c seg sack len state una rcv shift
    by_cases range : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val ∧
        ack.val ≤ c.incarnation.send.max.val
    · by_cases advancing : c.incarnation.send.una.val < ack.val
      · obtain ⟨w, mw, wl1, cm, window, maxWindow, _, _, mask, stage⟩ :=
          advance range.1 range.2 advancing
        obtain ⟨step, next, run, go⟩ :=
          accept sack len w mw wl1 ack cm window maxWindow advancing range.2 mask
        have taken := stage.trans run
        refine ⟨step, next, taken, fun hgo => ?_⟩
        obtain ⟨sound, rx, nextState⟩ := go hgo
        have ackGo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack len = ok (.Go, next) := by
          rw [hgo] at taken; exact taken
        obtain ⟨nextBuffer, nextEarly⟩ :=
          TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM c next seg sack len ackGo
        refine ⟨by rw [rx]; exact rcvHi, sound, fun row sameState sameRecv sameBuf sameEarly _ _ => ?_⟩
        have recv : row.recv = c.recv := sameRecv.trans rx
        have stateFrame : row.state = next.state := sameState
        have buffer := sameBuf.trans nextBuffer
        have held := sameEarly.trans nextEarly
        exact TcpLayerTopDataArriveText.arrive_text_returns_with_held_fin lwB lwE row seg bytes
          (by rw [stateFrame]; exact nextState) (by rw [recv]; exact edge) (by rw [buffer]; exact ring)
          (by rw [recv, buffer, held]; exact early) (by rw [recv]; exact ordered) fit (by omega)
      · exact ⟨.Reset (.Reset seg.ack), c, reject range.1 range.2 (by omega), fun h => by cases h⟩
    · exact ⟨.Drop, { c with incarnation.ack_owed := true }, drop (by omega), fun h => by cases h⟩
  obtain ⟨reply, row, run⟩ := receives
  rw [select, run, bind_ok, uncurry_apply_pair]
  cases crossing : c.incarnation.send_cold.crossing
  · exact ⟨reply, row, rfl⟩
  · obtain ⟨next, options⟩ := crossing_options_total iR iM eR eM lwB row seg decoded.options.window_scale
    rw [options, bind_ok]
    exact ⟨reply, next, rfl⟩
  · exact ⟨reply, row, rfl⟩

#print axioms arrive_open_syn_received_returns_of_accept_ack

end TcpLayerTopHandshakeSynRecvOpen

import TcpLayerArrive
import TcpLayerTopDataArriveAck
import TcpLayerTopTimersRtoSpecs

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

/-- `arrive_open_with` on a `SYN-RECEIVED` row:
`arrive_open_general_with` on the row, with the segment's SACK blocks and its
CE mark (when SACK blocks came with an ACK and SACK is on, or CE came and ECN
is on), else with none (`arrive_open_general`). -/
theorem arrive_open_with_synReceived_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hsr : c.incarnation.state = .SynReceived) :
    ∃ (sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool),
      arrive.Conn.arrive_open_with bR bM eR eM c decoded sg bytes ends ce now =
        arrive.Conn.arrive_open_general_with bR bM eR eM c sg bytes sack sackLen ce' ∧
      (ce' = true → ce = true) := by
  unfold arrive.Conn.arrive_open_with
  have absent : arrive.Conn.time_wait_syn_freshness bR bM eR eM c sg = ok none := by
    simp [arrive.Conn.time_wait_syn_freshness, hsr]
  rw [absent, bind_ok]
  obtain ⟨ha, hha⟩ : ∃ ha, arrive.has sg.flags arrive.ACK = ok ha := by
    unfold arrive.has; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  rw [hha, bind_ok]
  have hag : ∀ (e : conn.Ecn) (k : conn.Sack), c.incarnation.agreed.ecn = e → c.incarnation.agreed.sack = k →
      ({ c with incarnation.agreed := { c.incarnation.agreed with sack := k, ecn := e } } : conn.Conn B E) = c := by
    intro e k h1 h2; subst h1 h2; rfl
  cases he : c.incarnation.agreed.ecn <;> cases hk : c.incarnation.agreed.sack <;>
    simp only [bind_ok, uncurry_apply_pair] <;>
    rw [hag _ _ he hk] <;>
    split <;>
    first
    | exact ⟨_, _, _, rfl, fun h => h⟩
    | exact ⟨_, _, _, by rw [arrive_open_synReceived_spec bR bM eR eM c sg bytes hsr]; rfl,
        fun h => by cases h⟩

section controls

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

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
    (state : c.incarnation.state = .SynReceived) (bounded : c.incarnation.recv.next.val < 2 ^ 62) :
    ∃ handled row, arrive.Conn.arrive_open_syn bR bM eR eM c seg = ok (handled, row) ∧
      (handled = false → row = c) := by
  obtain ⟨pos, posRun, _⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.incarnation.recv.next seg.seq bounded)
  unfold arrive.Conn.arrive_open_syn
  simp only [posRun, bind_ok, state, uncurry_apply_pair, ↓reduceIte, has_saved_readback]
  by_cases restore : (c.reopen.from_tw && c.reopen.saved.isSome) = true
  · simp only [restore, ↓reduceIte, rebind_state _ state]
    by_cases ahead : c.incarnation.recv.next ≤ pos
    · cases saved : c.reopen.saved with
      | none => simp [saved] at restore
      | some prev =>
        obtain ⟨mask, run, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec bR bM eR eM c prev saved
        obtain ⟨row, ready⟩ : ∃ row, arrive.Conn.restore_time_wait bR bM eR eM c = ok row := ⟨_, run⟩
        exact ⟨true, row, by simp [ahead, ready, bind_ok], fun eq => nomatch eq⟩
    · exact ⟨false, c, by simp [ahead], fun _ => rfl⟩
  · simp only [restore, ↓reduceIte]
    cases opened : c.incarnation.opened with
    | Active =>
      obtain ⟨row, run, _, _⟩ := TcpLayerTopDataArriveAck.conn_owe_challenge_ack_spec bR bM eR eM c
      refine ⟨true, if row.incarnation.ack_owed then { row with owes := true } else row, ?_, fun eq => nomatch eq⟩
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        rebind_opened c state .Active opened, run]
      split <;> rfl
    | Passive =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, rebind_opened c state .Passive opened]
      by_cases ahead : c.incarnation.recv.next ≤ pos
      · obtain ⟨_, row, _, run, _⟩ := TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM c
        exact ⟨true, row, by simp [ahead, run, bind_ok], fun eq => nomatch eq⟩
      · exact ⟨false, c, by simp [ahead], fun _ => rfl⟩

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
      exact ⟨_, run⟩
  · simp only [restore, ↓reduceIte, bind_ok]
    cases opened : c.incarnation.opened with
    | Passive =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, rebind_opened c state .Passive opened]
      obtain ⟨_, heard, _, run, _⟩ := TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM c
      obtain ⟨mask, finish, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM heard
      refine ⟨{ heard with incarnation.cold_mask := mask, changed := true }, ?_⟩
      rw [run, bind_ok, finish]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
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
        early := { next.early with len := 0#usize }, sacked := { next.sacked with len := 0#usize } }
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

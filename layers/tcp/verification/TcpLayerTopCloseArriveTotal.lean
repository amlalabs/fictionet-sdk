import TcpLayerTopCloseArriveTextSpec
import TcpLayerTopDataTake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseArriveSyncSpec
open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveTextSpec

set_option autoImplicit false

namespace TcpLayerTopCloseArriveTotal

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- States routed through the ordinary synchronized ACK stage. -/
def SyncState (state : conn.State) : Prop :=
  state = .Established ∨ state = .FinWait1 ∨ state = .FinWait2 ∨
  state = .CloseWait ∨ state = .Closing ∨ state = .LastAck

/-- States that still receive text before the peer FIN. -/
def TextReceiving (state : conn.State) : Prop :=
  state = .Established ∨ state = .FinWait1 ∨ state = .FinWait2

/-- The backward distance from the native serial lift fits the text index. -/
theorem lift_skip_fits (base : U64) (wire : U32) (pos : U64)
    (bounded : base.val < seq.LIMIT.val) (lifted : seq.lift_seq base wire = ok pos) :
    base.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  rw [limit] at bounded
  obtain ⟨actual, run, eq⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec base wire bounded)
  rw [lifted] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  rw [eq, UScalarTy.Usize_numBits_eq]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> split <;> omega

/-- The text call also returns when the row already records the peer FIN.
The urgent branch is bypassed and a duplicate FIN keeps the receive cursor. -/
theorem arrive_text_after_peer_fin_total
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (state : TextReceiving c.state) (peerFin : c.recv.fin = true)
    (sound : ColdMaskSound c) (ring : RingWf lwB c.recv.buffer)
    (early : TcpLayerSackInv.RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (nextLe : c.recv.next.val ≤ c.recv.edge.val)
    (edge : c.recv.edge.val < seq.LIMIT.val) (fit : seg.at.val + seg.text.val ≤ bytes.length) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final := by
  have bounded := Nat.lt_of_le_of_lt nextLe edge
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨pos, liftRun, lifted⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next seg.seq (by rwa [← limit]))
  have posBound : pos.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [lifted]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  let syn := core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)
  have synBound : syn.val ≤ 1 := by
    dsimp only [syn]
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  have max64 : UScalar.max .U64 = 18446744073709551615 := by
    rw [UScalar.max_def]
    simp [UScalarTy.numBits]
  obtain ⟨textStart, addRun, textStartVal⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := pos) (y := syn) (by rw [max64]; rw [limit] at bounded; omega))
  have textStage : ∃ next whole,
      (if true && (seg.text > 0#usize) then do
        let win ← conn.Conn.receive_window iR iM eR eM c
        if win > 0#u64 then do
          let (all, after) ← arrive.Conn.take_text iR iM eR eM c seg bytes textStart
          ok (after, all)
        else ok (c, false)
      else do
        let (owed, all) ← if textStart = c.recv.next then ok (c.ack_owed, true)
          else do
            let hasFin ← arrive.has seg.flags arrive.FIN
            let debt ← if hasFin && (textStart > c.recv.next) then ok true else ok c.ack_owed
            ok (debt, false)
        ok ({ c with ack_owed := owed }, all)) = ok (next, whole) ∧
      next.state = c.state ∧ next.recv.fin = true ∧ next.recv.next.val < seq.LIMIT.val := by
    by_cases haveText : true && (seg.text > 0#usize)
    · obtain ⟨win, winRun, _⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      by_cases room : win > 0#u64
      · have skip := lift_skip_fits c.recv.next seg.seq pos bounded liftRun
        have fitsIndex : c.recv.next.val - textStart.val < 2 ^ UScalarTy.Usize.numBits := by
          rw [textStartVal]
          omega
        obtain ⟨whole, owed, changed, mask, timers, next, buffer, unacked, held, cold,
          run, _, nextEdge, _⟩ :=
          take_text_total_spec iR iM eR eM lwB lwE c seg bytes textStart
            sound ring early nextLe (Nat.le_of_lt edge) fit fitsIndex
        refine ⟨{ c with
          ack_owed := owed
          changed := changed
          cold_mask := mask
          timers := timers
          recv := { c.recv with next := next, buffer := buffer, unacknowledged := unacked, early := held }
          recv_cold := cold }, whole, ?_, rfl, peerFin, Nat.lt_of_le_of_lt nextEdge edge⟩
        simp only [haveText, ↓reduceIte, winRun, bind_ok, room, run, uncurry_apply_pair]
      · exact ⟨c, false, by simp only [haveText, ↓reduceIte, winRun, bind_ok, room],
          rfl, peerFin, bounded⟩
    · by_cases exactPos : textStart = c.recv.next
      · exact ⟨{ c with ack_owed := c.ack_owed }, true,
          by simp only [haveText, Bool.false_eq_true, ↓reduceIte, exactPos, bind_ok, uncurry_apply_pair],
          rfl, peerFin, bounded⟩
      · by_cases owes : ((seg.flags &&& arrive.FIN) != 0#u8) && (textStart > c.recv.next)
        · exact ⟨{ c with ack_owed := true }, false,
            by simp only [haveText, Bool.false_eq_true, ↓reduceIte, exactPos, TcpLayerTopCloseArriveSpec.arrive_has_spec,
              bind_ok, uncurry_apply_pair, owes], rfl, peerFin, bounded⟩
        · exact ⟨{ c with ack_owed := c.ack_owed }, false,
            by simp only [haveText, Bool.false_eq_true, ↓reduceIte, exactPos, TcpLayerTopCloseArriveSpec.arrive_has_spec,
              bind_ok, uncurry_apply_pair, owes], rfl, peerFin, bounded⟩
  obtain ⟨next, whole, took, nextState, finKept, nextBound⟩ := textStage
  have notTimeWait : next.state ≠ .TimeWait := by
    rw [nextState]
    rcases state with st | st | st <;> simp [st]
  have finStage : ∃ after,
      (if ((seg.flags &&& arrive.FIN) != 0#u8) && whole then
        if next.recv.fin || (next.recv.next < next.recv.edge) then
          arrive.Conn.arrive_fin iR iM eR eM next
        else ok { next with ack_owed := true }
      else ok next) = ok after ∧ after.recv.next.val < seq.LIMIT.val := by
    by_cases incoming : ((seg.flags &&& arrive.FIN) != 0#u8) && whole
    · obtain ⟨after, run, onFin, _⟩ :=
        TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM next nextBound
      exact ⟨after, by simp only [incoming, ↓reduceIte, finKept, Bool.true_or, run],
        by rw [(onFin finKept).2 notTimeWait]; exact nextBound⟩
    · exact ⟨next, by simp only [incoming, Bool.false_eq_true, ↓reduceIte], nextBound⟩
  obtain ⟨after, finished, afterBound⟩ := finStage
  refine ⟨after, ?_⟩
  unfold arrive.Conn.arrive_text
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.state, true))).trans ?_
  · rcases state with st | st | st <;> rw [st]
  have noUrgent : (((seg.flags &&& arrive.URG) != 0#u8) && true &&
      decide (¬ c.recv.fin = true)) = false := by simp [peerFin]
  dsimp only [syn] at addRun
  simp only [bind_ok, uncurry_apply_pair, liftRun, TcpLayerTopCloseArriveSpec.arrive_has_spec,
    lift, addRun, noUrgent, Bool.false_eq_true, ↓reduceIte]
  refine (congrArg (fun x => Std.bind x _) (by simpa only
    [TcpLayerTopCloseArriveSpec.arrive_has_spec, bind_ok] using took)).trans ?_
  simp only [bind_ok, uncurry_apply_pair]
  refine (congrArg (fun x => Std.bind x _) finished).trans ?_
  have below : ¬ (after.recv.next >= seq.LIMIT) := Nat.not_le_of_lt afterBound
  simp only [bind_ok, below, ↓reduceIte]

#print axioms arrive_text_after_peer_fin_total

/-- On Go the ACK step keeps the receive buffer and a sound cold mask.
It can stay in place, finish the local FIN, or enter TIME-WAIT. -/
theorem sync_ack_text_input
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (state : SyncState c.state)
    (wf : TcpLayerTopDataTake.OpenRowWf lwB lwE { c with state := .Established })
    (sound : ColdMaskSound c) :
    ∃ step next, arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (step, next) ∧
      (∀ reply, step ≠ .Reset reply) ∧
      (step = .Go → ColdMaskSound next ∧ next.recv = c.recv ∧
        ((TextReceiving next.state ∧ TextReceiving c.state) ∨
          next.state = .CloseWait ∨ next.state = .Closing ∨ next.state = .LastAck ∨
          next.state = .TimeWait)) := by
  have unaMax := Nat.le_trans wf.send_una_nxt wf.send_nxt_max
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    have span := wf.send_span
    change c.send.max.val - c.send.una.val ≤ 1073741826 at span
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have unaLim := Nat.lt_of_le_of_lt unaMax wf.send_max_lim
  have issLim := Nat.lt_of_le_of_lt wf.send_iss_una unaLim
  obtain ⟨ack, step, next, run, _, outside, inside⟩ :=
    arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE c seg sack sackLen state
      sound wf.wf_tx wf.sack_inv wf.send_cycle issLim wf.send_iss_una unaMax
      (Nat.le_of_lt wf.send_max_lim) unaLim wf.recv_nxt_lim wf.send_shift
      wf.cong_wf wf.rtt_cfg wf.rtt_b flight
  refine ⟨step, next, run, ?_⟩
  by_cases range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val
  · rcases inside range with ⟨cold, _, _, _, _, _, _, _, _, _, _, _, _, _, recv, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, transition⟩
    dsimp only at transition
    cases fin : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
    · obtain ⟨go, same, _⟩ := transition.1 fin
      rw [go]
      refine ⟨fun _ => arrive.Step.noConfusion, fun _ => ⟨cold, recv, ?_⟩⟩
      rw [same]
      rcases state with st | st | st | st | st | st <;> simp [TextReceiving, st]
    · obtain ⟨wait, closing, last, other⟩ := transition.2 fin
      have stay := fun (notWait : c.state ≠ .FinWait1) (notClosing : c.state ≠ .Closing)
          (notLast : c.state ≠ .LastAck) =>
        let result := other notWait notClosing notLast
        And.intro result.1 result.2.1
      rcases state with st | st | st | st | st | st
      · obtain ⟨go, same⟩ := stay (by simp [st]) (by simp [st]) (by simp [st])
        rw [go]
        exact ⟨fun _ => arrive.Step.noConfusion,
          fun _ => ⟨cold, recv, by simp [TextReceiving, st, same]⟩⟩
      · obtain ⟨go, nextState, _⟩ := wait st
        rw [go]
        exact ⟨fun _ => arrive.Step.noConfusion,
          fun _ => ⟨cold, recv, by simp [TextReceiving, st, nextState]⟩⟩
      · obtain ⟨go, same⟩ := stay (by simp [st]) (by simp [st]) (by simp [st])
        rw [go]
        exact ⟨fun _ => arrive.Step.noConfusion,
          fun _ => ⟨cold, recv, by simp [TextReceiving, st, same]⟩⟩
      · obtain ⟨go, same⟩ := stay (by simp [st]) (by simp [st]) (by simp [st])
        rw [go]
        exact ⟨fun _ => arrive.Step.noConfusion,
          fun _ => ⟨cold, recv, by simp [TextReceiving, st, same]⟩⟩
      · obtain ⟨go, nextState, _⟩ := closing st
        rw [go]
        exact ⟨fun _ => arrive.Step.noConfusion, fun _ => ⟨cold, recv, by simp [nextState]⟩⟩
      · rw [(last st).1]
        exact ⟨fun _ => arrive.Step.noConfusion, fun h => arrive.Step.noConfusion h⟩
  · have drop := (outside (by omega)).1
    constructor
    · intro reply reset
      rw [drop] at reset
      cases reset
    · intro go
      rw [drop] at go
      cases go

/-- The general receive path completes on a synchronized row for a decoded
segment whose payload fits the supplied bytes, including segments with FIN. -/
theorem arrive_open_general_with_sync_total_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool)
    (state : SyncState c.state)
    (wf : TcpLayerTopDataTake.OpenRowWf lwB lwE { c with state := .Established })
    (sound : ColdMaskSound c) (beforeFin : TextReceiving c.state → c.recv.fin = false)
    (edge : c.recv.edge.val < seq.LIMIT.val) (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (text : seg.text.val ≤ 65535) :
    ∃ next, arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sackLen ce =
      ok (.None, next) := by
  have cyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
  have recvLo : 4294967296 ≤ c.recv.next.val := by
    rw [← cyc]
    exact Nat.le_trans wf.recv_cycle wf.recv_irs_nxt
  have notSyn : c.state ≠ .SynReceived := by
    rcases state with st | st | st | st | st | st <;> simp [st]
  obtain ⟨_, _, next, receive, _⟩ :=
    arrive_open_general_with_sync_spec iR iM eR eM c seg bytes sack sackLen ce
      notSyn recvLo wf.recv_nxt_lim wf.recv_win text (by
        intro _ _ _ _
        obtain ⟨step, ackRow, ack, noReset, onGo⟩ :=
          sync_ack_text_input lwB lwE c seg sack sackLen state wf sound
        refine ⟨step, ackRow, ack, noReset _, noReset, ?_⟩
        intro go
        obtain ⟨ackSound, ackRecv, phase⟩ := onGo go
        refine ⟨by rw [ackRecv]; exact wf.recv_nxt_lim, ?_⟩
        intro row rowState rowRecv _ _ _ _ rowSound
        have recv : row.recv = c.recv := rowRecv.trans ackRecv
        rcases phase with ⟨receiving, wasReceiving⟩ | quiet
        · obtain ⟨final, finished, _⟩ := arrive_text_open_total_spec iR iM eR eM
            lwB lwE row seg bytes (by rw [rowState]; exact receiving)
            (by rw [recv]; exact beforeFin wasReceiving) (rowSound ackSound)
            (by rw [recv]; exact wf.wf_rx) (by rw [recv]; exact wf.early_inv)
            (by rw [recv]; exact wf.recv_nxt_edge) (by rw [recv]; exact wf.recv_nxt_lim)
            (by rw [recv]; exact edge) fit (fun pos hp =>
              lift_skip_fits row.recv.next seg.seq pos (by rw [recv]; exact wf.recv_nxt_lim) hp)
          exact ⟨final, finished⟩
        · obtain ⟨final, finished, _⟩ := arrive_text_nonreceiving_frame_spec iR iM eR eM
            row seg bytes (by rw [rowState]; exact quiet) (by rw [recv]; exact wf.recv_nxt_lim)
          exact ⟨final, finished⟩)
  exact ⟨next, receive⟩

#print axioms arrive_open_general_with_sync_total_spec

/-- The actual open receive entry point completes on an established row.
The no-FIN result covers header prediction. A FIN always uses the general path. -/
theorem arrive_open_with_established_total_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (state : c.state = .Established) (wf : TcpLayerTopDataTake.OpenRowWf lwB lwE c)
    (sound : ColdMaskSound c) (beforeFin : c.recv.fin = false)
    (edge : c.recv.edge.val < seq.LIMIT.val) (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (text : seg.text.val ≤ 65535) :
    ∃ next, arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      ok (.None, next) := by
  by_cases fin : (seg.flags &&& arrive.FIN) = 0#u8
  · obtain ⟨next, run, _⟩ :=
      TcpLayerTopDataTake.arrive_open_with_nofin_spec lwB lwE c decoded seg bytes ends
        ce now wf fin fit text
    exact ⟨next, run⟩
  · have route := arrive_open_with_reduce_spec iR iM eR eM c decoded seg bytes ends ce now
      (by simp only [TcpLayerTopCloseArriveSpec.canReopenTw, state, Bool.false_and])
      (Or.inr (bne_iff_ne.mpr fin))
    dsimp only at route
    rw [route]
    exact arrive_open_general_with_sync_total_spec lwB lwE c seg bytes
      _ _ _ (Or.inl state) (by simpa [← state] using wf) sound (fun _ => beforeFin) edge fit text

#print axioms arrive_open_with_established_total_spec

/-- Outside ESTABLISHED, the synchronized receive entry point uses the general path. -/
theorem arrive_open_with_other_sync_total_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (state : SyncState c.state) (notEstablished : c.state ≠ .Established)
    (wf : TcpLayerTopDataTake.OpenRowWf lwB lwE { c with state := .Established })
    (sound : ColdMaskSound c) (beforeFin : TextReceiving c.state → c.recv.fin = false)
    (edge : c.recv.edge.val < seq.LIMIT.val) (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (text : seg.text.val ≤ 65535) :
    ∃ next, arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      ok (.None, next) := by
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases state with st | st | st | st | st | st <;> simp [st]
  have noReopen : TcpLayerTopCloseArriveSpec.canReopenTw c seg = false := by
    cases st : c.state <;> simp [TcpLayerTopCloseArriveSpec.canReopenTw, st] at notTimeWait ⊢
  have route := arrive_open_with_reduce_spec iR iM eR eM c decoded seg bytes ends ce now
    noReopen (Or.inl notEstablished)
  dsimp only at route
  rw [route]
  exact arrive_open_general_with_sync_total_spec lwB lwE c seg bytes
    _ _ _ state wf sound beforeFin edge fit text

#print axioms arrive_open_with_other_sync_total_spec

end TcpLayerTopCloseArriveTotal

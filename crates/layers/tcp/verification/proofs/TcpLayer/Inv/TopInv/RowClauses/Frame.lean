import TcpLayer.Inv.TopInv.RowsInv

/-! # The frame of `RowClauses`

`RowClauses` reads a few fields of one row. `RowPart` names them and
`RowPart.Same` says a row keeps one; `RowFld.reads` lists the parts each
clause reads. `RowClauses.frame` then gives the clauses of the row after a
step from the clauses before it, the parts the step keeps, and a proof of
only the clauses that read a part the step changes (`RowFld.Touched`).

Use: `refine h.frame [changed parts] ?_ ?_`, then `row_same`, which leaves
one goal per kept part it cannot close (`case ends => ...`), and `row_rest`,
which leaves one goal per touched clause (`case tsOffsetSync => ...`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The row fields `RowClauses` reads. `coldTx` and `coldRx` are the cold
conditions the cold mask must cover. -/
inductive RowPart where
  | coldMask | coldTx | coldRx | state | reset | closeReport
  | sendFin | sendUna | sendIss | sendMax | sendLen
  | recvFin | recvNext | recvEdge | recvSize | recvLen
  | r2Syn | nextRttConfig | ends | tsOffset | receiveShift | scaling | earlyLen
  | offerTimestamps | activeTsOffer | stamps
  deriving DecidableEq

/-- The clauses of `RowClauses`, named as its fields. -/
inductive RowFld where
  | coldMaskSound | liveNoReset | liveNoCloseReport | estFinNone | estRecvFin
  | closedFinNone | issLt
  | rxShiftEq | retransLimitsWf | nextRttDefault | synUnaIssSync | tsOffsetSync | receiveShiftSync
  | preSyncClean | sendMaxLeBuf
  deriving DecidableEq

section
variable {Bf Rn : Type}

/-- Row `row'` keeps part `p` of row `row`. -/
def RowPart.Same (row row' : conn.Conn Bf Rn) : RowPart → Prop
  | .coldMask => row'.cold_mask = row.cold_mask
  | .coldTx => TcpLayerTopInv.coldTx row' = TcpLayerTopInv.coldTx row
  | .coldRx => TcpLayerTopInv.coldRx row' = TcpLayerTopInv.coldRx row
  | .state => row'.state = row.state
  | .reset => row'.reset = row.reset
  | .closeReport => row'.reports.close = row.reports.close
  | .sendFin => row'.send.fin = row.send.fin
  | .sendUna => row'.send.una = row.send.una
  | .sendIss => row'.send.iss = row.send.iss
  | .sendMax => row'.send.max = row.send.max
  | .sendLen => row'.send_buffer.len = row.send_buffer.len
  | .recvFin => row'.recv.fin = row.recv.fin
  | .recvNext => row'.recv.next = row.recv.next
  | .recvEdge => row'.recv.edge = row.recv.edge
  | .recvSize => row'.recv_buffer.size = row.recv_buffer.size
  | .recvLen => row'.recv_buffer.len = row.recv_buffer.len
  | .r2Syn => row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms
  | .nextRttConfig => row'.next_rtt_config = row.next_rtt_config
  | .ends => row'.ends = row.ends
  | .tsOffset => row'.send_cold.ts_offset = row.send_cold.ts_offset
  | .receiveShift => row'.agreed.receive_shift = row.agreed.receive_shift
  | .scaling => row'.agreed.scaling = row.agreed.scaling
  | .earlyLen => row'.early.len = row.early.len
  | .offerTimestamps => row'.settings.offer_timestamps = row.settings.offer_timestamps
  | .activeTsOffer => row'.send_cold.active_ts_offer = row.send_cold.active_ts_offer
  | .stamps => row'.agreed.stamps = row.agreed.stamps

/-- The parts clause `f` reads. -/
def RowFld.reads : RowFld → List RowPart
  | .coldMaskSound => [.coldMask, .coldTx, .coldRx]
  | .liveNoReset => [.state, .reset]
  | .liveNoCloseReport => [.state, .closeReport]
  | .estFinNone => [.state, .sendFin]
  | .estRecvFin => [.state, .recvFin]
  | .closedFinNone => [.state, .sendFin]
  | .issLt => [.sendIss]
  | .rxShiftEq => [.recvSize]
  | .retransLimitsWf => [.r2Syn]
  | .nextRttDefault => [.nextRttConfig]
  | .synUnaIssSync => [.state, .sendUna, .sendIss]
  | .tsOffsetSync => [.state, .ends, .tsOffset, .stamps, .offerTimestamps, .activeTsOffer]
  | .receiveShiftSync => [.state, .receiveShift, .scaling]
  | .preSyncClean =>
    [.state, .recvEdge, .recvNext, .sendFin, .recvFin, .recvLen, .sendMax, .sendIss,
      .receiveShift, .earlyLen]
  | .sendMaxLeBuf => [.state, .sendMax, .sendUna, .sendIss, .sendLen, .sendFin]

variable (config : RowPlaces) (key : Std.Array U8 32#usize)

/-- Clause `f` of `RowClauses` for row `row`, word for word. -/
def RowFld.holds (row : conn.Conn Bf Rn) : RowFld → Prop
  | .coldMaskSound => ColdMaskSound row
  | .liveNoReset => row.state ≠ .Closed → row.reset = conn.Reset.None
  | .liveNoCloseReport => row.state ≠ .Closed → row.reports.close = conn.CloseReport.None
  | .estFinNone => row.state = .Established → row.send.fin = .None
  | .estRecvFin => row.state = .Established → row.recv.fin = false
  | .closedFinNone => row.state = .Closed → row.send.fin = .None
  | .issLt => row.send.iss.val < 2 * seq.CYCLE.val
  | .rxShiftEq =>
    tcpShiftFor row.recv_buffer.size.val =
      tcpShiftFor config.receive_bytes.val
  | .retransLimitsWf => row.retrans.r2_syn_ms = conn.r2SynMs
  | .nextRttDefault => row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  | .synUnaIssSync => HasFourTuple row.state →
    ((row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss) ∧
    (row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing)
  | .tsOffsetSync => TsOffsetSync key row
  | .receiveShiftSync => HasFourTuple row.state →
    row.agreed.receive_shift.val =
      (match row.state, row.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0)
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
      (match row.send.fin with
       | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0
       | _ => 0)

end

/-- Clause `f` reads a part in `changed`. -/
def RowFld.Touched (f : RowFld) (changed : List RowPart) : Bool :=
  f.reads.any (fun p => decide (p ∈ changed))

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}
  {row row' : conn.Conn Bf Rn}

theorem RowClauses.field (h : RowClauses laws config key row) :
    ∀ f : RowFld, f.holds config key row
  | .coldMaskSound => h.cold_mask_sound
  | .liveNoReset => h.live_no_reset
  | .liveNoCloseReport => h.live_no_close_report
  | .estFinNone => h.est_fin_none
  | .estRecvFin => h.est_recv_fin
  | .closedFinNone => h.closed_fin_none
  | .issLt => h.iss_lt
  | .rxShiftEq => h.rx_shift_eq
  | .retransLimitsWf => h.retrans_limits_wf
  | .nextRttDefault => h.next_rtt_default
  | .synUnaIssSync => h.syn_una_iss_sync
  | .tsOffsetSync => h.ts_offset_sync
  | .receiveShiftSync => h.receive_shift_sync
  | .preSyncClean => h.pre_sync_clean
  | .sendMaxLeBuf => h.send_max_le_buf

theorem RowClauses.ofFields (h : ∀ f : RowFld, f.holds config key row) :
    RowClauses laws config key row where
  cold_mask_sound := h .coldMaskSound
  live_no_reset := h .liveNoReset
  live_no_close_report := h .liveNoCloseReport
  est_fin_none := h .estFinNone
  est_recv_fin := h .estRecvFin
  closed_fin_none := h .closedFinNone
  iss_lt := h .issLt
  rx_shift_eq := h .rxShiftEq
  retrans_limits_wf := h .retransLimitsWf
  next_rtt_default := h .nextRttDefault
  syn_una_iss_sync := h .synUnaIssSync
  ts_offset_sync := h .tsOffsetSync
  receive_shift_sync := h .receiveShiftSync
  pre_sync_clean := h .preSyncClean
  send_max_le_buf := h .sendMaxLeBuf

/-- `RowClauses` holds exactly when every clause holds. -/
theorem rowClauses_iff :
    RowClauses laws config key row ↔ ∀ f : RowFld, f.holds config key row :=
  ⟨RowClauses.field, RowClauses.ofFields⟩

/-- A clause holds after a step that keeps every part it reads. -/
theorem RowFld.frame (f : RowFld) (hs : ∀ p ∈ f.reads, p.Same row row')
    (h : f.holds config key row) : f.holds config key row' := by
  cases f <;> simp only [RowFld.reads, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, RowPart.Same] at hs <;> dsimp only [RowFld.holds] at h ⊢
  case coldMaskSound =>
    obtain ⟨mask, tx, rx⟩ := hs
    unfold ColdMaskSound at h ⊢; rw [mask, tx, rx]; exact h
  case liveNoReset => rw [hs.1, hs.2]; exact h
  case liveNoCloseReport => rw [hs.1, hs.2]; exact h
  case estFinNone => rw [hs.1, hs.2]; exact h
  case estRecvFin => rw [hs.1, hs.2]; exact h
  case closedFinNone => rw [hs.1, hs.2]; exact h
  case issLt => rw [hs]; exact h
  case rxShiftEq => rw [hs]; exact h
  case retransLimitsWf => rw [hs]; exact h
  case nextRttDefault => rw [hs]; exact h
  case synUnaIssSync => obtain ⟨st, una, iss⟩ := hs; rw [st, una, iss]; exact h
  case tsOffsetSync =>
    obtain ⟨st, ends, off, stamps, offer, active⟩ := hs
    exact h.frame (fun hft => st ▸ hft)
      (fun hmay => hmay.of_eq stamps (fun hss => ⟨st ▸ hss, connSynTimestampOffer_eq active offer⟩))
      ends off
  case receiveShiftSync => obtain ⟨st, shift, scaling⟩ := hs; rw [st, shift, scaling]; exact h
  case preSyncClean =>
    obtain ⟨st, edge, next, sfin, rfin, rlen, smax, iss, shift, early⟩ := hs
    rw [st, edge, next, sfin, rfin, rlen, smax, iss, shift, early]; exact h
  case sendMaxLeBuf =>
    obtain ⟨st, smax, una, iss, slen, sfin⟩ := hs
    have start : textStart row' = textStart row := by simp only [textStart, una, iss]
    rw [st, smax, start, slen, sfin, una]; exact h

/-- The frame theorem: a step that changes only the parts in `changed` keeps
every clause of `RowClauses` that reads none of them; the step proves the
touched clauses. -/
theorem RowClauses.frame (h : RowClauses laws config key row) (changed : List RowPart)
    (hsame : ∀ p, p ∉ changed → p.Same row row')
    (hrest : ∀ f : RowFld, f.Touched changed = true → f.holds config key row') :
    RowClauses laws config key row' := by
  refine RowClauses.ofFields fun f => ?_
  cases ht : f.Touched changed with
  | true => exact hrest f ht
  | false =>
    refine f.frame (fun p hp => hsame p fun hc => ?_) (h.field f)
    simp only [RowFld.Touched, List.any_eq_false, decide_eq_true_eq] at ht
    exact ht p hp hc

/-- The clauses of a CLOSED row for memory of another size, the receive buffer's number with it. -/
theorem RowClauses.resized (h : RowClauses laws config key row) (closed : row.state = .Closed) (places : RowPlaces) :
    RowClauses laws places key { row with recv_buffer.size := places.receive_bytes } :=
  { h with
    rx_shift_eq := rfl
    receive_shift_sync := fun four => by rw [closed] at four; exact four.elim
    pre_sync_clean := ⟨h.pre_sync_clean.1, h.pre_sync_clean.2.1, fun sent => by rw [closed] at sent; cases sent⟩ }

end

/-- After `refine h.frame changed ?_ ?_`, on the first goal: the kept parts
that hold by `rfl` or by a hypothesis are closed; one goal is left per other
kept part, named by the part, stated as `RowPart.Same` unfolded. -/
macro "row_same" : tactic =>
  `(tactic| (intro p hp; cases p <;>
    first
    | exact absurd hp (by decide)
    | (clear hp; dsimp only [RowPart.Same]; try with_reducible (first | rfl | assumption))))

/-- After `refine h.frame changed ?_ ?_`, on the second goal: one goal per
touched clause, named by the clause, stated as `RowFld.holds` unfolded. -/
macro "row_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;>
    first | exact absurd hf (by decide) | (clear hf; dsimp only [RowFld.holds])))

end TcpLayerTopInv

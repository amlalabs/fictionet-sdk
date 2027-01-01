import TcpLayer.Lemmas.PureAck.Statement
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # Every live row of a reachable host is well formed and keeps its send checksum and segment length

The host's storage is any that keeps its laws, so this covers heap and fixed memory. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerPureAck

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The clauses of the reachable invariant that `WellFormedRow` reads. -/
theorem WellFormedRow.of_slot {laws : TcpStorageLaws mem} {config : RowPlaces} {matched : Prop}
    {key : Std.Array U8 32#usize} {row : conn.Conn Bf Rn} (slot : RowSlotWfWith laws config matched row)
    (clauses : RowClauses laws config key row)
    (peerFinFresh : (row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .FinWait1 ∨
      row.state = .FinWait2) → row.recv.fin = false)
    (ourFinAcked : (row.state = .FinWait2 ∨ row.state = .TimeWait) →
      ∃ at_, row.send.fin = .Sent at_ ∧ at_.val < row.send.una.val)
    (cap : row.congestion.cwnd.val ≤ 1073725440 ∧ row.congestion.ssthresh.val ≤ 1073725440) (live : HasFourTuple row.state)
    (held : ¬ LetGo row) : WellFormedRow laws row := by
  have c := slot.connected live
  have synAcked : (row.state = .Established ∨ row.state = .FinWait2 ∨ row.state = .CloseWait ∨
      row.state = .LastAck ∨ row.state = .TimeWait) → row.send.iss.val < row.send.una.val := by
    intro s
    rcases Nat.lt_or_eq_of_le c.iss_le_una with lt | eq
    · exact lt
    · have same : row.send.una = row.send.iss := UScalar.eq_of_val_eq eq.symm
      rcases (clauses.syn_una_iss_sync live).2 same with h | h | h | h <;>
        rcases s with s | s | s | s | s <;> rw [h] at s <;> cases s
  exact {
    mask := clauses.cold_mask_sound, sendRing := slot.send_wf held, flight := slot.flight.planning
    sacked := slot.sack_board
    issMin := c.iss_min, issUna := c.iss_le_una
    unaMax := Nat.le_trans c.una_le_next c.next_le_max, maxLimit := c.max_lt_limit
    recvLimit := by have := c.next_le_edge; have := c.edge_lt_limit; omega
    shift := c.send_shift_le, congestion := c.congestion_wf, windowCap := cap,
    sendRoom := Nat.le_trans (Nat.le_add_right _ _) c.send_room.1
    rttConfig := c.config_valid, rtt := c.estimate_bounded
    recvRing := slot.recv_wf held, edgeLimit := by have := c.edge_lt_limit; omega
    synAcked, finState := clauses.est_fin_none, peerFinFresh
    unaNext := c.una_le_next, finSent := c.fin_sent, ourFinAcked }

theorem wellFormed_of_reachable {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (reachable : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (live : HasFourTuple row.state)
    (held : ¬ LetGo row) : WellFormedRow laws row := by
  obtain ⟨cs, reads, rows, _⟩ := reachable.witness
  obtain ⟨inc, last, matched, _⟩ := ((rows.rows.slot_wf i row slot).connected live).matched
  have cap := (rows.reads slot last).cwnd_le_largest live
  have record := (reads.1 (slotRecordId i row) matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
  have fresh : (row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .FinWait1 ∨
      row.state = .FinWait2) → row.recv.fin = false := by
    rintro (synReceived | text)
    · obtain ⟨_, -, -, trace⟩ := record
      exact TcpLayerTopRowPeerFinSynAcked.synRecv_recv_fin_false (bufLaw laws) (runsLaw laws)
        trace.events_ok matched synReceived (by rw [matched.phase_eq]; unfold rowPhase; rw [synReceived])
    · exact TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin rows.rows slot matched
        (rows.reads slot last).recv_fin_state text
  exact .of_slot (rows.rows.slot_wf i row slot) (rows.rows.rows i row slot) fresh
    (fun acked => (TcpLayerTopDataGeneralGoTakesText.finAcked_una_eq_max_of_wf record (rows.rows.slot_wf i row slot)
      (rows.rows.rows i row slot) matched acked).2.2) cap live held

#print axioms wellFormed_of_reachable

theorem tx_of_reachable {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (reachable : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (live : HasFourTuple row.state) :
    TxChecksumAndMtuOk row := by
  obtain ⟨cs, _, rows, _⟩ := reachable.witness
  exact ((rows.rows.slot_wf i row slot).connected live).tx_checksum_mtu

#print axioms tx_of_reachable

/-- No live row of a reachable host is ahead of the host clock, on any lawful storage. -/
theorem clock_of_reachable {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (reachable : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∀ j r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) →
      r.now.val ≤ s.clock.val :=
  fun j r read => reachable.clock_inv.row_now_le j r
    (TcpLayerTopCloseStale.slot_of_row reachable.toRel read)

#print axioms clock_of_reachable

end TcpLayerPureAck

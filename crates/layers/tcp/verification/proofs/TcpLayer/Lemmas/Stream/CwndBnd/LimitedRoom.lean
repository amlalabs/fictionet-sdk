import TcpLayer.Effect.Output.LimitedTransmitRoom
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Stream.Retx.Lost
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpProtoSpec.SendStream

/-! # Limited Transmit's room in the pipe

`limitedTransmitRoom_of_run`: where the stack finds a whole segment's room between the pipe and the
congestion window, RFC 6675 section 5 step 3.3 finds it on the log. The stack leaves out of its pipe
only octets the log's SACK history has SACKed or lost, so the log's pipe is no larger. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpProtoSpec.SackRecovery (sacked)
set_option autoImplicit false

namespace TcpLayerTopStreamCwndBnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- An octet from a block's left edge to before its right edge is one the block reports. -/
theorem holds_of_between {block : SackBlock} {y : UInt32} (left : le32 block.left y = true)
    (right : lt32 y block.right = true) : block.holds y = true := by
  rw [SackBlock.holds, TcpProtoSpec.SendStream.inRange32_toNat, decide_eq_true_eq]
  rw [TcpLayerArrive.le32_nat, decide_eq_true_eq] at left
  rw [TcpProtoSpec.SendStream.lt32_toNat, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at right
  rw [UInt32.toNat_sub] at right ⊢
  rw [UInt32.toNat_sub]
  have := block.left.toNat_lt
  have := block.right.toNat_lt
  have := y.toNat_lt
  omega

/-- The log's pipe is at most the stack's. -/
theorem limitedTransmitPipe_le {nm : Nat} {edge pipe : U64}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state)
    (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (est : established inc.agreed inc.proto = true)
    (sent : row.send.iss.val < row.send.max.val)
    (edgeRun : assemble.lost_edge ((runsLaw laws).view row.sacked.rows) row.sacked.len
      row.incarnation.congestion.mss row.sacked.dropped = ok edge)
    (pipeRun : assemble.pipe ((runsLaw laws).view row.sacked.rows) row.sacked.len
      row.incarnation.send.una row.incarnation.send.max edge row.incarnation.send.una = ok pipe) :
    limitedTransmitPipe inc.agreed (entries inc.log) ≤ pipe.val := by
  have board := (rows.slot_wf at_ row slot).sack_board
  have connected := (rows.slot_wf at_ row slot).connected four
  have span := span_of_room connected.send_room
  obtain ⟨-, una, nxt, -⟩ := matched.snd_sync four sent
  rw [TcpLayerScoreboard.pipe_ok (lost := fun octet => decide (octet < edge.val)) board.apart board.runs.within
    (fun _ _ => decide_eq_true_iff.symm) (TcpLayerScoreboard.pipe_val _ _ _
      (TcpLayerScoreboard.board_length_le _ _) (TcpLayerScoreboard.board_get _ _) _ _ _ _ _ pipeRun),
    TcpLayerScoreboard.pipeWith_una]
  have count : ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat =
      row.incarnation.send.max.val - row.incarnation.send.una.val := by
    rw [una, nxt]
    exact TcpProtoSpec.SendStream.u32_ofNat_sub_ofNat
      (Nat.le_trans connected.una_le_next connected.next_le_max) (by omega)
  unfold limitedTransmitPipe
  change ((List.range ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat).filter
    fun i => !(sackedBlocksSinceRto inc.agreed (entries inc.log)).any
      (·.holds ((sndState inc.agreed inc.proto).una + UInt32.ofNat i)) &&
        !sackIsLost inc.agreed (entries inc.log) ((sndState inc.agreed inc.proto).una + UInt32.ofNat i)).length ≤ _
  rw [count, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun i _ counted => ?_
  rw [una, ← UInt32.ofNat_add, Bool.and_eq_true, Bool.not_eq_true',
    Bool.not_eq_true', List.any_eq_false] at counted
  obtain ⟨unheld, kept⟩ := counted
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · -- an octet on the board is reported by a block of the history
    rw [sacked, List.any_eq_false]
    intro run member on
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at on
    obtain ⟨block, reported, left, right⟩ := sackRow.sack_board four run member _ on.1 on.2
    exact unheld block reported (holds_of_between left right)
  · intro below
    rw [TcpLayerTopStreamRetxLost.lost_below_edge rows slot four sackRow matched est edgeRun
      (Nat.le_add_right _ _) below] at kept
    cases kept

/-- **RFC 6675 section 5 step 3.3 at a Limited Transmit send.** -/
theorem limitedTransmitRoom_of_run {nm : Nat} {source : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (est : established inc.agreed inc.proto = true)
    (sent : row.send.iss.val < row.send.max.val)
    (sourceEq : ({ source with incarnation.congestion.cwnd := row.incarnation.congestion.cwnd, incarnation.cc := row.incarnation.cc, now := row.now } : conn.Conn Bf Rn) = row)
    (sourceCwnd : source.incarnation.congestion.cwnd.val = row.incarnation.congestion.cwnd.val)
    (run : TcpEffect.LimitedTransmitRoomRun mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst source true) :
    limitedTransmitRoom inc.agreed (entries inc.log) = true := by
  replace run := run.at_clock row.incarnation.cc row.now
  rw [show ({ source with incarnation.cc := row.incarnation.cc, now := row.now } : conn.Conn Bf Rn) = row by
    rw [← UScalar.eq_of_val_eq sourceCwnd] at sourceEq; exact sourceEq] at run
  obtain ⟨permitted, -⟩ := matched.agreed_sack_sync four
    (TcpLayerTopTimersTickRecordInputs.not_synSent_of_established matched est) live
  rw [limitedTransmitRoom, Bool.or_eq_true]
  generalize found : true = answer at run
  cases run with
  | no_sack off =>
    left
    rw [Bool.not_eq_true', sackAgreed, Bool.and_eq_false_iff]
    right
    rw [Bool.eq_false_iff]
    intro peer
    have on := permitted.mpr peer
    rw [show row.agreed.sack = .Off from off] at on
    cases on
  | pipe _ edgeRun pipeRun roomRun =>
    right
    rw [TcpLayerScoreboard.runs_lost_edge_eq _ _ (runsLaw laws)] at edgeRun
    rw [TcpLayerScoreboard.runs_pipe_eq _ _ (runsLaw laws)] at pipeRun
    have bound := limitedTransmitPipe_le rows slot four sackRow matched est sent edgeRun pipeRun
    have room := TcpEffect.sub0_val roomRun
    have whole : row.incarnation.congestion.mss.val ≤ _ := of_decide_eq_true found.symm
    obtain ⟨⟨seen, recorded, cwnd, _, smss⟩, _⟩ := matched.cong_sync four est
    rw [recorded, Option.any_some, ← found, decide_eq_true_eq, smss, cwnd]
    change row.incarnation.congestion.mss.val ≤ row.incarnation.congestion.cwnd.val - _
    omega

end TcpLayerTopStreamCwndBnd

#print axioms TcpLayerTopStreamCwndBnd.limitedTransmitRoom_of_run

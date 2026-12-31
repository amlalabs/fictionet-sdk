import TcpLayer.Inv.TopInv.RowDefs.TextKept
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Timers.OfferRow.SentOctetsNilOfSentNewZero
import TcpLayer.Lemmas.Timers.Plan.HeldTextFull
import TcpLayer.Lemmas.Timers.Plan.StampSpent
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Wake

/-! # A row the offer holds keeps `TextKept`

The planner answered `Held`, so text that may go waits only because this millisecond has no octet left for
Timestamps, and `hold` has set the persist timer to the next one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersPlan (PassedBy)
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt)

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {clock : U64} {reports advice : Bool}

/-- The log of an open row whose SYN is acknowledged is established. -/
theorem established_of_open {inc : Inc Msg} (four : HasFourTuple row.state)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (acked : row.send.iss.val < row.send.una.val) (ordered : row.send.una.val ≤ row.send.max.val)
    (notSyn : row.state ≠ .SynSent) (notReceived : row.state ≠ .SynReceived)
    (notTimeWait : row.state ≠ .TimeWait) : established inc.agreed inc.proto = true := by
  have sync : phase inc.agreed inc.proto = .synchronized := by
    rw [matched.phase_eq]
    cases state : row.state with
    | Closed | Listen => rw [state] at four; exact absurd four (by simp [HasFourTuple])
    | SynSent => exact (notSyn state).elim
    | SynReceived => exact (notReceived state).elim
    | TimeWait => exact (notTimeWait state).elim
    | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck => simp [rowPhase, state]
  have ours := (matched.snd_sync four (by omega)).2.2.2.1
  unfold established
  rw [TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ sync, ours]
  simp [acked]

/-- With nothing in flight an established row is outside fast recovery. -/
theorem notFast_of_idle {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey)) (last : (cs (slotRecordId i row)).getLast? = some inc)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (four : HasFourTuple row.state) {P : Prop} (wf : ConnectedRowWfWith laws P row)
    (una : row.send.una = row.send.max) (stands : established inc.agreed inc.proto = true) :
    row.congestion.recovery ≠ .Fast := by
  obtain ⟨net, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
  have clean := TcpLayerTopTimersTickEcnShape.cong_clean_of_row matched wf.iss_le_una una wf.max_window_limit
    trace four stands
  obtain ⟨_, _, _, _, _, fastRel, _⟩ := matched.cong_sync four stands
  intro fast
  rcases fastRel.mp fast with recovery | episode
  · rw [clean.2.1] at recovery; cases recovery
  · rw [clean.2.2] at episode; cases episode

/-- With nothing in flight a row whose plan passes by what waits stands established, outside fast recovery. -/
theorem rest_of_passed {inc : Inc Msg} {out : output.Planned}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (slot : SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clock reports advice i row)
    (active : ActiveAt deviceMtu laws cs l i row inc) (passed : PassedBy row out)
    (run : TcpLayerTopTimersWake.planOf mem row = ok out)
    (acked : row.send.iss.val < row.send.una.val) (una : row.send.una = row.send.max) :
    established inc.agreed inc.proto = true ∧ row.congestion.recovery ≠ .Fast := by
  obtain ⟨four, notSyn, notReceived, notTimeWait⟩ := passed.states run
  obtain ⟨_, last, matched⟩ := active
  have stands := established_of_open four matched acked (congrArg UScalar.val una).le notSyn notReceived notTimeWait
  exact ⟨stands, notFast_of_idle reads last matched four (slot.slot_wf.connected four) una stands⟩

/-- A row whose text may go, and is passed by, has used up this millisecond's octets for Timestamps. -/
theorem stampSpent_of_passed {inc : Inc Msg} {out : output.Planned}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (slot : SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clock reports advice i row)
    (active : ActiveAt deviceMtu laws cs l i row inc)
    (floor : TcpLayerTopRowReads.CwndFloor row) (mssPos : TcpLayerTopRowReads.MssPos row)
    (passed : PassedBy row out) (run : TcpLayerTopTimersWake.planOf mem row = ok out)
    (acked : row.send.iss.val < row.send.una.val) (una : row.send.una = row.send.max)
    (text : 0 < row.send_buffer.len.val) (window : ¬ WindowShut row.send)
    (noHold : row.ecn.timer_hold = false) (mayGo : TextMayGo row) :
    TcpLayerTopTimersPlan.StampSpent row := by
  have four := (passed.states run).1
  obtain ⟨stands, notFast⟩ := rest_of_passed reads slot active passed run acked una
  have matched := active.2.2
  have wf := slot.slot_wf.connected four
  have unaMax := congrArg UScalar.val una
  have low := wf.una_le_next
  have high := wf.next_le_max
  have sendLe := (matched.cong_sync four stands).2.1
  have cwnd := (floor four).2 notFast
  have retry : row.flight.retry_end.val ≤ row.send.max.val := slot.slot_wf.flight.bounds.retry_end_le
  exact TcpLayerTopTimersPlan.passed_text_full
    { una := una
      next := UScalar.eq_of_val_eq (by change row.send.next.val = row.send.una.val; omega)
      text := text
      window := Nat.pos_of_ne_zero fun zero => window (.inl zero)
      before := Nat.lt_of_not_le fun past => window (.inr past)
      noHold := noHold
      notFast := notFast
      mssPos := (mssPos four).trans_le (matched.smss_le_send_mss four)
      cwnd := sendLe.trans cwnd
      initial := slot.slot_wf.initial_none
      mayGo := mayGo }
    (runsLaw laws) slot.slot_wf.sack_board wf.congestion_wf.1 retry passed run

/-- **`hold` keeps the clause on text that may go.** -/
theorem textKept_held {persist wake : U64} {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (slot : SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clock reports advice i row)
    (active : ActiveAt deviceMtu laws cs l i row inc)
    (floor : TcpLayerTopRowReads.CwndFloor row) (mssPos : TcpLayerTopRowReads.MssPos row)
    (held : TcpLayerTopTimersWake.planOf mem row = ok .Held) (atTime : row.now = clock)
    (wakes : TcpLayerTopTimersPlan.StampSpent row → persist.val ≤ clock.val + 1) :
    TextKept { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } :=
  fun _ acked una text window noHold mayGo =>
    have spent := stampSpent_of_passed reads slot active floor mssPos .held held acked una text window noHold mayGo
    .inr ⟨spent.full.1, spent.full.2.2, (wakes spent).trans
      (Nat.add_le_add_right (atTime ▸ spent.full.2.1) 1)⟩

end TcpLayerTopTimersOfferRow


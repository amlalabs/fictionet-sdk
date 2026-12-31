import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Wf
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.UserTimeoutSeat

/-! # The row of a listener that took a SYN, its number chosen

`NumberedSynRow`: what `seat_syn_iss` leaves of `AcceptedSynRowFacts`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopHandshakeArriveListenSyn (AcceptedSynRowFacts AcceptedSynTimers)
open TcpLayerScoreboard (ok_inj)
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpDeviceMtu

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : RowPlaces}

/-- `seated` is the row that the listener `row` became at a SYN, `taken` its row before the number was chosen. -/
structure NumberedSynRow (key : Std.Array U8 32#usize) (row taken seated : conn.Conn Bf Rn) (ends : conn.Ends)
    (clock : U64) : Prop where
  state : seated.state = .SynReceived
  generation : seated.generation = row.generation
  reset : seated.reset = .None
  reports : seated.reports = row.reports
  owes : seated.owes = true
  notDeferred : (seated.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  noAdvice : seated.retrans.negative_advice_owed = false
  timers : AcceptedSynTimers seated
  agreed : seated.agreed = taken.agreed
  ends_eq : seated.ends = ends
  now_eq : seated.now = clock
  una_max : seated.send.una = seated.send.max
  ecnHoldOff : seated.ecn.timer_hold = false
  fresh : FreshIsnClock key seated clock

theorem numbered_syn_row {key : Std.Array U8 32#usize} {row taken seated : conn.Conn Bf Rn} {ends : conn.Ends}
    {micros clock : U64} {offset : U32} (facts : AcceptedSynRowFacts laws config row taken ends clock)
    (run : seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { taken with incarnation.send_cold.ts_offset := offset } key micros clock = ok seated) :
    NumberedSynRow key row taken seated ends clock := by
  have fresh := fun ordinary => (TcpLayerTopTimersEmitRow.freshIssSelected_of_seat _ _ _ _ ordinary run).1
  obtain ⟨_, start, _, ran, _, _, _, _, _, shape⟩ :=
    TcpLayerTopTimersEmitRow.seat_syn_iss_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { taken with incarnation.send_cold.ts_offset := offset } key micros clock
  obtain rfl := ok_inj (run.symm.trans ran)
  subst shape
  obtain ⟨-, -, unaNext, nextMax, -⟩ := facts.liveBounds
  have nextIss : taken.send.next = taken.send.iss := UScalar.eq_of_val_eq (Nat.le_antisymm
    (nextMax.trans_eq (congrArg UScalar.val facts.max_iss)) ((congrArg UScalar.val facts.una_iss).symm.trans_le unaNext))
  obtain ⟨retransmit, persist, timeWait, ack, idle, keepAlive, userTimeout, keepAliveOwed, atFar, fromTimeWait, -,
    deadline, rest⟩ := facts.timers
  exact
    { state := facts.state, generation := facts.generation, reset := facts.reset, reports := facts.reports
      owes := facts.owes, notDeferred := facts.notDeferred, noAdvice := facts.noAdvice
      timers := ⟨retransmit, persist, timeWait, ack, idle, keepAlive, userTimeout, keepAliveOwed, atFar, fromTimeWait,
        by simp [keepAliveDeadline, show taken.incarnation.state = .SynReceived from facts.state],
        (userTimeoutDeadline_seatedAt facts.una_iss nextIss facts.max_iss start).trans deadline, rest⟩
      agreed := rfl, ends_eq := facts.ends_eq, now_eq := facts.now_eq, una_max := rfl, ecnHoldOff := facts.ecnHoldOff
      fresh := fun ordinary _ _ => ⟨fresh ordinary, TcpEffect.isnTime_ms ..⟩ }

end TcpDeviceMtu

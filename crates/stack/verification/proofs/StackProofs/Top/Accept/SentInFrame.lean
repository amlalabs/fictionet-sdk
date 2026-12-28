import StackProofs.Top.Accept.QuietSends
import StackProofs.Top.Accept.SegmentInFrame
import StackProofs.Top.Accept.StepsWrote
import StackProofs.Top.Accept.TcpUnits
import StackProofs.Top.Accept.WrotePacket
import StackProofs.Top.Glue.PollNetTraceHandsUp
import StackProofs.Top.Glue.PollNetTraceWriteProducerUnits

/-! # What came of a segment that a call put on TCP's record

A unit that TCP hands down in a call is one of those that IP had in it (`tcp_units`), and each of those has the step of
the call that wrote it. So its packet is in a frame that the device was given in that very call (`frame_of_unit`).

TCP puts a segment on record that never went too: one that IP refused, and a reset that it owes (`HeldBack`). So a segment
that a call puts on the record of a connection is in a frame of that call, or it was held back (`went_of_sent`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project LayerEvSettle TcpSettleEv)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- The event puts `tx` on the record of `nm`, and no unit of it went: IP refused it, or it is a reset that TCP owes. -/
def HeldBack {Message : Type} (nm : Nat) (pair : Lookup.Pair HostForm.Address) (tx : Tx) : CallsEv Message → Prop
  | .connRstOwe _ nm' pair' _ _ tx' _ | .abortOwe _ nm' pair' tx' _ => nm' = nm ∧ pair' = pair ∧ tx' = tx
  | .keepAliveAbortOwe t nm' pair' tx' _ => nm' = nm ∧ pair' = pair ∧ { tx' with t } = tx
  | .unsentSeg nm' pair' tx' _ _ lost | .pathLimited nm' pair' _ _ tx' _ lost =>
    nm' = nm ∧ pair' = pair ∧ tx' = tx ∧ lost = true
  | _ => False

/-- TCP has the segment `tx` of the connection `nm` as sent, and held it back. -/
def Withheld (nm : Nat) (pair : Lookup.Pair HostForm.Address) (tx : Tx) (log : List TcpSettleEv) : Prop :=
  ∃ e ∈ project log, HeldBack nm pair tx e

theorem Withheld.mono {nm : Nat} {pair : Lookup.Pair HostForm.Address} {tx : Tx} {log log' : List TcpSettleEv}
    (held : Withheld nm pair tx log) (logged : log ⊆ log') : Withheld nm pair tx log' := by
  obtain ⟨e, inside, back⟩ := held
  obtain ⟨step, among, gives⟩ := List.mem_flatMap.mp inside
  exact ⟨e, List.mem_flatMap.mpr ⟨step, logged among, gives⟩, back⟩

/-- What came of the segment `tx` of `nm` between the sockets of `pair`, by the frames that went out and TCP's log: a
frame has its unit, or it was withheld. -/
inductive SegmentWent (medium : fictionet_layer_link.Medium) (nm : Nat) (pair : Lookup.Pair HostForm.Address) (tx : Tx)
    (frames : List (List U8)) (log : List TcpSettleEv) : Prop
  | framed {frame : List U8} (wrote : frame ∈ frames) {request : IpSend U32 Unit} {octets : List U8}
      (unit : UnitOf pair request octets tx.bytes) (carries : CarriesUnit medium request octets frame)
  | withheld (why : Withheld nm pair tx log)

/-- It stays so when more goes out and is logged. -/
theorem SegmentWent.mono {medium : fictionet_layer_link.Medium} {nm : Nat} {pair : Lookup.Pair HostForm.Address}
    {tx : Tx} {frames frames' : List (List U8)} {log log' : List TcpSettleEv} (went : SegmentWent medium nm pair tx frames log)
    (more : frames ⊆ frames') (logged : log ⊆ log') : SegmentWent medium nm pair tx frames' log' := by
  cases went with
  | framed wrote unit carries => exact .framed (more wrote) unit carries
  | withheld why => exact .withheld (why.mono logged)

/-- The step that put a segment on record is the one that sent it, or held it back. -/
private theorem sent_or_held {Message : Type} {log : List (CallsEv Message)} {nm : Nat} {x : Tagged Message} {tx : Tx}
    {more : SendMore} {pair : Lookup.Pair HostForm.Address} (entry : .conn nm x ∈ toHostLog log)
    (sent : x.ev = .entry (.sent tx more)) (named : x.pair = some pair) :
    .host (.conn nm x) ∈ log ∨ ∃ e ∈ log, HeldBack nm pair tx e := by
  induction log with
  | nil => cases entry
  | cons e rest ih =>
    by_cases later : .conn nm x ∈ toHostLog rest
    · exact (ih later).imp (.tail _) fun ⟨e, mem, held⟩ => ⟨e, .tail _ mem, held⟩
    obtain ⟨_, _, ev⟩ := x
    cases sent; cases named
    cases e with
    | host e => obtain rfl := (List.mem_cons.mp entry).resolve_right later; exact .inl (.head _)
    | _ =>
      refine .inr ⟨_, .head _, ?_⟩
      simp only [toHostLog, List.mem_cons, List.mem_append, later, or_false, HostEv.conn.injEq, reduceCtorEq] at entry
      all_goals grind [HeldBack]

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
  {step : Step}

/-- **A unit that TCP hands down in a call is in a frame that the device was given in it.** -/
theorem frame_of_unit (reached : PublicReached p before m) (there : PublicReached p after next)
    (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step) {request : IpSend U32 Unit}
    {octets : List U8} (gave : .unit request octets ∈ downs (PublicObservation.tcps seen)) :
    ∃ frame ∈ step.wrote, CarriesUnit m.base.medium request octets frame := by
  obtain ⟨rows, listed, steps⟩ := ordered.valid.ipSteps
  have new : (request, octets) ∈ ipCallsUnits (ipCallsOf (rows.map (·.step))) := by
    have is := tcp_units there.crossed
    rw [ordered.valid.follows.tcpEvents, writtenUnitsDown_append, steps.ends.units, List.filter_append,
      tcp_units reached.crossed] at is
    exact List.mem_of_mem_filter (List.append_cancel_left is ▸ mem_writtenUnits.mpr gave)
  rw [units_of_writing] at new
  obtain ⟨⟨kind, made⟩, writing, gives⟩ := List.mem_filterMap.mp new
  obtain ⟨_, wrote, _, _, by_, rfl⟩ := LinkMtu.forall₂_mem_left (steps_wrote listed ran) writing
  obtain ⟨row, inside, rfl, -⟩ := row_of_writing writing
  obtain ⟨stands, _, _, -, first, -⟩ := rows_stand steps.models row inside
  obtain ⟨turn, kind⟩ := by_.transport gives
  obtain ⟨_, _, _, _, unit, -, frame⟩ := stands.frame kind by_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (gives.symm.trans unit))
  obtain ⟨_, at_⟩ := stands.starts turn (IpStepKind.states_of_turn kind)
  rw [← first.base, ← at_.lower.medium]
  exact ⟨_, wrote, frame.framed.carries frame.header frame.holds⟩

/-- A framed segment came from the host event that records its transmission. -/
theorem went_of_sent_event (reached : PublicReached p before m) (there : PublicReached p after next)
    (saw : call.Saw m next seen) (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step) {nm : Nat}
    {x : Tagged fictionet_interface_datagrams.IcmpMessage} {tx : Tx} {more : SendMore}
    {pair : Lookup.Pair HostForm.Address}
    (entry : .conn nm x ∈ toHostLog (project (PublicObservation.tcpSteps seen)))
    (sent : x.ev = .entry (.sent tx more)) (ends : x.pair = some pair) :
    (TcpSettleEv.base (.host (.conn nm x)) ∈ PublicObservation.tcpSteps seen ∧ call.handsUp = true ∧
      ∃ frame ∈ step.wrote, ∃ request octets, UnitOf pair request octets tx.bytes ∧
        CarriesUnit m.base.medium request octets frame) ∨
      Withheld nm pair tx (PublicObservation.tcpSteps seen) := by
  rcases sent_or_held entry sent ends with here | back
  · have event : TcpSettleEv.base (.host (.conn nm x)) ∈ PublicObservation.tcpSteps seen := by
      obtain ⟨step, there, projected⟩ := List.mem_flatMap.mp here
      cases step <;> simp_all [TcpSettleEv.toBase]
    obtain ⟨_, _, ev⟩ := x
    cases sent; cases ends
    cases up : call.handsUp with
    | false => exact nomatch saw.onlyAborts up _ here
    | true =>
      obtain ⟨request, octets, crossed, source, destination, protocol, -, -, -, -, -, octets⟩ :=
        (saw.handed_up up).1.placed.gave _ here _ (List.mem_singleton_self _)
      obtain ⟨frame, wrote, carries⟩ := frame_of_unit reached there ordered ran crossed
      exact .inl ⟨event, rfl, frame, wrote, request, _, ⟨protocol, source, destination, octets⟩, carries⟩
  · exact .inr back

/-- **What came of a segment that a call put on the record of a connection.** -/
theorem went_of_sent (reached : PublicReached p before m) (there : PublicReached p after next)
    (saw : call.Saw m next seen) (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step) {nm : Nat}
    {x : Tagged fictionet_interface_datagrams.IcmpMessage} {tx : Tx} {more : SendMore}
    {pair : Lookup.Pair HostForm.Address}
    (entry : .conn nm x ∈ toHostLog (project (PublicObservation.tcpSteps seen)))
    (sent : x.ev = .entry (.sent tx more)) (ends : x.pair = some pair) :
    SegmentWent m.base.medium nm pair tx step.wrote (PublicObservation.tcpSteps seen) := by
  rcases went_of_sent_event reached there saw ordered ran entry sent ends with
    ⟨_, _, _, wrote, _, _, unit, carries⟩ | back
  · exact .framed wrote unit carries
  · exact .withheld back

#print axioms went_of_sent

end StackAccept

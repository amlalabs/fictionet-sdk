import StackProofs.Top.Accept.IpHeld
import StackProofs.Top.Accept.QuietSends
import StackProofs.Top.Accept.SegmentInFrame
import StackProofs.Top.Accept.StepsWrote
import StackProofs.Top.Accept.TcpUnits
import StackProofs.Top.Accept.WrotePacket
import StackProofs.Top.Glue.PollNetTraceHandsUp
import StackProofs.Top.Glue.PollNetTraceStepRowAt
import StackProofs.Top.Glue.PollNetTraceWriteProducerUnits

/-! # What came of a segment that a call put on TCP's record

A unit that TCP hands down in a call is one of those that IP had in it (`tcp_units`), and each of those has its step in the
call. So its packet is in a frame that the device was given in that very call, or IP sent that packet to the host itself in it
(`unit_went`).

TCP puts a segment on record that never went too: one that IP refused, and a reset that it owes (`HeldBack`). So a segment
that a call puts on the record of a connection went in that call, or it was held back (`went_of_sent`). -/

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

/-- Where the unit of `request` with these octets went: into one of `frames`, or into a packet that IP sent the host itself,
among `events`. -/
inductive UnitWent (medium : fictionet_layer_link.Medium) (frames : List (List U8))
    (events : List IpLayerTop.IpNativeRoutedEv) (request : IpSend U32 fictionet_interface_datagrams.Leading) (octets : List U8) : Prop
  | framed {frame : List U8} (wrote : frame ∈ frames) (carries : CarriesUnit medium request octets frame)
  | inside {clock : U64} {packet : List U8} (went : StackGlue.Poll.WentInside events clock request octets packet)
      (carries : CarriesUnit .Ip request octets packet)

/-- What came of the segment `tx` of `nm` between the sockets of `pair`, by the frames that went out, IP's log and TCP's:
its unit went, or it was withheld. -/
inductive SegmentWent (medium : fictionet_layer_link.Medium) (nm : Nat) (pair : Lookup.Pair HostForm.Address) (tx : Tx)
    (frames : List (List U8)) (events : List IpLayerTop.IpNativeRoutedEv) (log : List TcpSettleEv) : Prop
  | went {request : IpSend U32 fictionet_interface_datagrams.Leading} {octets : List U8} (unit : UnitOf pair request octets tx.bytes)
      (where_ : UnitWent medium frames events request octets)
  | withheld (why : Withheld nm pair tx log)

/-- It stays so when more goes out and is logged. -/
theorem SegmentWent.mono {medium : fictionet_layer_link.Medium} {nm : Nat} {pair : Lookup.Pair HostForm.Address}
    {tx : Tx} {frames frames' : List (List U8)} {events events' : List IpLayerTop.IpNativeRoutedEv}
    {log log' : List TcpSettleEv} (went : SegmentWent medium nm pair tx frames events log) (more : frames ⊆ frames')
    (within : events ⊆ events') (logged : log ⊆ log') : SegmentWent medium nm pair tx frames' events' log' := by
  cases went with
  | went unit where_ =>
    cases where_ with
    | framed wrote carries => exact .went unit (.framed (more wrote) carries)
    | inside went carries => exact .went unit (.inside (went.mono within) carries)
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

/-- **A unit that TCP hands down in a call is in a frame that the device was given in it, or in a packet that IP sent the
host itself in it.** -/
theorem unit_went (reached : PublicReached p before m) (there : PublicReached p after next)
    (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step) {request : IpSend U32 fictionet_interface_datagrams.Leading}
    {octets : List U8} (gave : .unit request octets ∈ downs (PublicObservation.tcps seen)) :
    UnitWent m.base.medium step.wrote (PublicObservation.ipSteps seen) request octets := by
  obtain ⟨rows, listed, steps⟩ := ordered.valid.ipSteps
  have new : (request, octets) ∈ ipCallsUnits (ipCallsOf (rows.map (·.step))) := by
    have is := tcp_units there.crossed
    rw [ordered.valid.follows.tcpEvents, writtenUnitsDown_append, steps.ends.units, List.filter_append,
      tcp_units reached.crossed] at is
    exact List.mem_of_mem_filter (List.append_cancel_left is ▸ mem_writtenUnits.mpr gave)
  obtain ⟨⟨kind_, _⟩, among, made, at_, gives, writing | ⟨_, _, op⟩⟩ := unit_given new
  case inr =>
    obtain ⟨row, inside, is⟩ := List.mem_map.mp among
    obtain rfl : row.step.kind = kind_ := congrArg (·.kind) is
    obtain rfl := congrArg (·.calls) is
    obtain ⟨_, _, _, split, -, during, -, stands⟩ := steps.models.row_at inside
    obtain ⟨_, _, _, _, walk, -⟩ := PublicCall.walked call listed
    obtain ⟨turn, kind⟩ := walk.crossing (List.mem_map_of_mem inside) at_ op
    obtain ⟨events, grown, went⟩ := stands.inside turn kind _ at_ op gives
    obtain rfl := List.append_cancel_left (grown.symm.trans during.ipLog)
    have went := went.mono (more := PublicObservation.ipSteps seen) fun _ at_ => by
      rw [split, PublicObservation.ipSteps_append, PublicObservation.ipSteps_append]
      exact List.mem_append_right _ (List.mem_append_left _ at_)
    obtain ⟨_, runs, -⟩ := reached_rules there
    exact .inside went ⟨trivial, _, 0, (List.append_nil _).symm,
      (went.mono (ordered.valid.follows.ipLog ▸ List.subset_append_right ..)).packetOf runs⟩
  obtain ⟨_, wrote, _, _, by_, rfl⟩ := LinkMtu.forall₂_mem_left (steps_wrote listed ran) writing
  obtain ⟨row, inside, is, -⟩ := row_of_writing writing
  obtain rfl : kind_ = row.step.kind := is
  obtain ⟨stands, _, _, -, first, -⟩ := rows_stand steps.models row inside
  obtain ⟨turn, kind⟩ := by_.transport gives
  obtain ⟨_, _, _, _, unit, -, frame⟩ := stands.frame kind by_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (gives.symm.trans unit))
  obtain ⟨_, at_⟩ := stands.starts turn (IpStepKind.states_of_turn kind)
  rw [← first.base, ← at_.lower.medium]
  exact .framed wrote (frame.framed.carries frame.header frame.holds)

/-- A segment that went came from the host event that records its transmission. -/
theorem went_of_sent_event (reached : PublicReached p before m) (there : PublicReached p after next)
    (saw : call.Saw m next seen) (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step) {nm : Nat}
    {x : Tagged fictionet_interface_datagrams.IcmpMessage} {tx : Tx} {more : SendMore}
    {pair : Lookup.Pair HostForm.Address}
    (entry : .conn nm x ∈ toHostLog (project (PublicObservation.tcpSteps seen)))
    (sent : x.ev = .entry (.sent tx more)) (ends : x.pair = some pair) :
    (TcpSettleEv.base (.host (.conn nm x)) ∈ PublicObservation.tcpSteps seen ∧ call.handsUp = true ∧
      ∃ request octets, UnitOf pair request octets tx.bytes ∧
        UnitWent m.base.medium step.wrote (PublicObservation.ipSteps seen) request octets) ∨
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
      obtain ⟨request, octets, crossed, source, destination, protocol, bare, -, -, -, -, -, octets⟩ :=
        (saw.handed_up up).1.placed.gave _ here _ (List.mem_singleton_self _)
      exact .inl ⟨event, rfl, request, _, ⟨protocol, bare, source, destination, octets⟩, unit_went reached there ordered ran crossed⟩
  · exact .inr back

/-- **What came of a segment that a call put on the record of a connection.** -/
theorem went_of_sent (reached : PublicReached p before m) (there : PublicReached p after next)
    (saw : call.Saw m next seen) (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step) {nm : Nat}
    {x : Tagged fictionet_interface_datagrams.IcmpMessage} {tx : Tx} {more : SendMore}
    {pair : Lookup.Pair HostForm.Address}
    (entry : .conn nm x ∈ toHostLog (project (PublicObservation.tcpSteps seen)))
    (sent : x.ev = .entry (.sent tx more)) (ends : x.pair = some pair) :
    SegmentWent m.base.medium nm pair tx step.wrote (PublicObservation.ipSteps seen) (PublicObservation.tcpSteps seen) := by
  rcases went_of_sent_event reached there saw ordered ran entry sent ends with
    ⟨_, _, _, _, unit, went⟩ | back
  · exact .went unit went
  · exact .withheld back

#print axioms went_of_sent

end StackAccept

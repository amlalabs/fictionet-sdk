import StackProofs.Top.Accept.SegmentInFrame
import StackProofs.Top.Accept.StepsWrote
import StackProofs.Top.Accept.TcpUnits
import StackProofs.Top.Accept.WrotePacket
import StackProofs.Top.Glue.PollNetTraceWriteProducerUnits

/-! # What came of a segment that a call put on TCP's record

A unit that TCP hands down in a call is one of those that IP had in it (`tcp_units`), and each of those has the step of
the call that wrote it. So its packet is in a frame that the device was given in that very call (`frame_of_unit`).

TCP puts a segment on record that never went too: one that IP refused, and a reset that it owes (`HeldBack`). So a segment
that a call puts on the record of a connection is in a frame of that call, or TCP asked IP for it and gave no octets, or it
was held back (`went_of_sent`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project LayerEvSettle TcpSettleEv)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- The event puts `seg` on record, and no unit of it went: IP refused it, or it is a reset that TCP owes. -/
def HeldBack {Message : Type} (seg : Segment) : CallsEv Message → Prop
  | .connRstOwe _ _ _ _ _ tx _ | .abortOwe _ _ _ tx _ | .keepAliveAbortOwe _ _ _ tx _ | .unsentSeg _ _ tx _ _ _
  | .pathLimited _ _ _ _ tx _ _ => tx.seg = seg
  | _ => False

/-- TCP asked IP for a unit between the sockets of `pair` and gave no octets, or it held the segment `tx` back. -/
def Withheld (pair : Lookup.Pair HostForm.Address) (tx : Tx) (events : List LayerEvSettle) (log : List TcpSettleEv) :
    Prop :=
  (∃ request, tcpToAddr request.source = pair.localSocket.address ∧
    tcpToAddr request.destination = pair.remoteSocket.address ∧ .request request ∈ downs events) ∨
  ∃ e ∈ project log, HeldBack tx.seg e

/-- What came of the segment `tx` between the sockets of `pair`, by the frames that went out, what crossed TCP's sides and
TCP's log: a frame has its unit, or it was withheld. -/
inductive SegmentWent (medium : fictionet_layer_link.Medium) (pair : Lookup.Pair HostForm.Address) (tx : Tx)
    (frames : List (List U8)) (events : List LayerEvSettle) (log : List TcpSettleEv) : Prop
  | framed {frame : List U8} (wrote : frame ∈ frames) {request : IpSend U32 Unit} {octets : List U8}
      (unit : UnitOf pair request octets tx.bytes) (carries : CarriesUnit medium request octets frame)
  | withheld (why : Withheld pair tx events log)

/-- It stays so when more goes out, crosses and is logged. -/
theorem SegmentWent.mono {medium : fictionet_layer_link.Medium} {pair : Lookup.Pair HostForm.Address} {tx : Tx}
    {frames frames' : List (List U8)} {events events' : List LayerEvSettle} {log log' : List TcpSettleEv}
    (went : SegmentWent medium pair tx frames events log) (more : frames ⊆ frames') (crossed : events ⊆ events')
    (logged : log ⊆ log') : SegmentWent medium pair tx frames' events' log' := by
  cases went with
  | framed wrote unit carries => exact .framed (more wrote) unit carries
  | withheld why =>
    refine .withheld (why.imp ?_ ?_)
    · rintro ⟨request, source, destination, asked⟩
      exact ⟨request, source, destination, List.filterMap_subset _ crossed asked⟩
    · rintro ⟨e, inside, back⟩
      obtain ⟨step, among, gives⟩ := List.mem_flatMap.mp inside
      exact ⟨e, List.mem_flatMap.mpr ⟨step, logged among, gives⟩, back⟩

/-- The step that put a segment on record gave it to IP, or held it back. -/
private theorem down_of_sent {Message : Type} {log : List (CallsEv Message)} {nm : Nat} {x : Tagged Message} {tx : Tx}
    {more : SendMore} {pair : Lookup.Pair HostForm.Address} (entry : .conn nm x ∈ toHostLog log)
    (sent : x.ev = .entry (.sent tx more)) (named : x.pair = some pair) :
    .conn pair.localSocket.address pair.remoteSocket.address (.segment tx.bytes tx.ect tx.dontFragment more) ∈
      log.flatMap CallsEv.down ∨ ∃ e ∈ log, HeldBack tx.seg e := by
  induction log with
  | nil => cases entry
  | cons e rest ih =>
    by_cases later : .conn nm x ∈ toHostLog rest
    · exact (ih later).imp (fun gave => by rw [List.flatMap_cons]; exact List.mem_append_right _ gave)
        fun ⟨e, mem, held⟩ => ⟨e, List.mem_cons_of_mem _ mem, held⟩
    rw [List.flatMap_cons]
    obtain ⟨_, _, ev⟩ := x
    cases sent; cases named
    cases e with
    | host e =>
      obtain rfl := (List.mem_cons.mp entry).resolve_right later
      exact .inl (List.mem_append_left _ (List.mem_singleton_self _))
    | _ =>
      refine .inr ⟨_, List.mem_cons_self, ?_⟩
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

/-- **What came of a segment that a call put on the record of a connection.** -/
theorem went_of_sent (reached : PublicReached p before m) (there : PublicReached p after next)
    (ordered : call.Ordered m next seen entries calls) (ran : RunStepOf call step) {nm : Nat}
    {x : Tagged fictionet_interface_datagrams.IcmpMessage} {tx : Tx} {more : SendMore}
    {pair : Lookup.Pair HostForm.Address}
    (entry : .conn nm x ∈ toHostLog (project (PublicObservation.tcpSteps seen)))
    (sent : x.ev = .entry (.sent tx more)) (ends : x.pair = some pair) :
    SegmentWent m.base.medium pair tx step.wrote (PublicObservation.tcps seen) (PublicObservation.tcpSteps seen) := by
  have kept := there.crossed.tcp
  rw [ordered.valid.follows.base, ordered.valid.follows.tcpLog, ordered.valid.follows.tcpEvents] at kept
  rcases down_of_sent entry sent ends with gave | back
  · have down := List.mem_flatMap.mpr <| show ∃ e ∈ PublicObservation.tcpSteps seen, _ ∈
        (TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu m.base.tcpKey m.base.cookieKey).down e by
      obtain ⟨c, inside, gives⟩ := List.mem_flatMap.mp gave
      obtain ⟨e, step, is⟩ := List.mem_flatMap.mp inside
      refine ⟨e, step, ?_⟩
      cases e <;> simp only [TcpSettleEv.toBase, List.mem_singleton, List.not_mem_nil] at is
      · subst is; exact gives
      · subst is; cases gives
    obtain ⟨item, crossed, read⟩ := LinkMtu.forall₂_mem_left (reached.crossed.tcp.step kept).2.2.2.flip down
    rcases item with ⟨request, octets⟩ | _ | request
    · obtain ⟨source, destination, protocol, -, -, -, -, -, octets⟩ := read
      obtain ⟨frame, wrote, carries⟩ := frame_of_unit reached there ordered ran crossed
      exact .framed wrote ⟨protocol, source, destination, octets⟩ carries
    · exact read.elim
    · exact .withheld (.inl ⟨request, read.1, read.2.1, crossed⟩)
  · exact .withheld (.inr back)

#print axioms went_of_sent

end StackAccept

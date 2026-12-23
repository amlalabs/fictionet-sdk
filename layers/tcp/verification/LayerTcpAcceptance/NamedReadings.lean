import LayerTcpAcceptance.GivenUpRow
import LayerTcpAcceptance.NamedOwn
import LayerTcpAcceptance.NamedSame
import LayerTcpAcceptance.ReadsTags
import LayerTcpAcceptance.SendBuffers
import RfcFormTcpEndedReadings
import RfcFormTcpHeldCalls
import TcpLayer.Top.Join.RecordEveryReading

/-! # The answer to a call on a name, in every reading of the log

* An open connection has the same events, SENDs, RECEIVEs and CLOSE in the last log of every reading
  (`active_every_reading`), so the answer in the invariant's reading is the answer in each.
* One that ended and was not given up is answered from its row. For RECEIVE the other reading either has the
  same end, or its last log has no event of the protocol; then nothing was left in the first
  (`Uniq.ended_every_reading`), so the answer is "connection does not exist" (`receive_nothing_ended`).
* A name the application does not hold is refused, whatever the reading: no row has it, or its row is CLOSED
  and keeps nothing (`row_of_given_up`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpEffect TcpLayerAnswers
open TcpLayerTopHandshakeArriveDispatch
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

section Open

variable {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
  {cs ds : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem active_of_open (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s i row) (open_ : row.state ≠ .Closed) :
    ∃ inc, ActiveRowInc deviceMtu mem laws s cs l i row inc ∧ 0 < row.generation.val := by
  have wf := rows.slot_wf i row present
  by_cases listens : row.state = .Listen
  · obtain ⟨-, inc, last, matched, positive⟩ := wf.listener listens
    exact ⟨inc, ⟨present, open_, last, matched⟩, positive⟩
  · obtain ⟨inc, last, matched, positive⟩ :=
      (wf.connected (by cases state : row.state <;> trivial)).matched
    exact ⟨inc, ⟨present, open_, last, matched⟩, positive⟩

/-- What an answer reads of the last log of an open connection is the same in every reading. -/
theorem active_every_reading (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      ds (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) :
    ∃ d, lastLog (ds (slotRecordId i row)) = some d ∧
      Uniq.SaysSame inc.agreed d.agreed inc.proto d.proto ∧
      sendStream (entries inc.log) = sendStream (entries d.log) ∧
      receivedStream (entries inc.log) = receivedStream (entries d.log) ∧
      (entries inc.log).any Entry.closeCall = (entries d.log).any Entry.closeCall ∧
      Uniq.ProtoRel inc.proto d.proto := by
  have named := active.in_names
  have first := own.1 _ named
  have second := reads.1 _ named
  have member := List.mem_of_getLast? active.2.2.1
  have holds : (recordAt cs (toHostLog l) (slotRecordId i row)).tcbs ≠ [] ∨
      (recordAt cs (toHostLog l) (slotRecordId i row)).listening ≠ [] := by
    have open_ := active.2.1
    by_cases listens : row.state = .Listen
    · rw [recordAt_listen own rows active.1 listens]
      exact .inr (List.cons_ne_nil _ _)
    · rw [recordAt_tcb own rows active.1 (by cases state : row.state <;> trivial)]
      exact .inl (List.cons_ne_nil _ _)
  obtain ⟨d, lastD⟩ : ∃ d, (ds (slotRecordId i row)).getLast? = some d := by
    obtain ⟨⟨_, _, is, -⟩, -⟩ := second
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  obtain ⟨proto, sends, given, closes⟩ := Uniq.calls_every_reading own reads
    (fun nm named => ⟨rows.reopen_no_syn_data nm named, rows.listen_start_clean nm named⟩) rel.open_first
    (fun _ _ logged _ _ _ _ _ call opens => kept_activeOpen_local rel.kept logged call opens)
    (fun _ named _ last => TcpLayerTopHandshakeIcmpNoMatch.canonical_last own rows named last) named
    active.2.2.1 lastD holds
  have some_ : d.log ≠ [] := by
    intro none_
    obtain ⟨noTcb, noListen⟩ := Uniq.holds_nothing (z := d)
      (show proj (entries d.log) = [] by rw [none_]; rfl)
      fun t call member => by rw [none_] at member; exact (List.not_mem_nil (show _ ∈ [] from member)).elim
    rw [← recordAt_same_reading rel own rows reads named, Uniq.recordAt_tcbs second lastD,
      Uniq.recordAt_listening second lastD, noTcb, noListen] at holds
    exact holds.elim (fun no => no rfl) fun no => no rfl
  obtain ⟨_, _, _, trace⟩ := first.2.2.2.2.2.2.2.2 inc member
  obtain ⟨_, _, _, traceD⟩ := second.2.2.2.2.2.2.2.2 d (List.mem_of_getLast? lastD)
  exact ⟨d, lastLog_of_last lastD some_, Uniq.saysSame_of_protoRel trace.valid_trace traceD.valid_trace proto
    (rows.all_syns_ws _ named inc member), sends, given, closes, proto⟩

end Open

variable {c : TcpInit M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv}
  {h : List LayerEvSettle} {ds : Nat → List (Inc Msg)} {who : TcpName} {now : U64} {call : TcpHostCall}
  {octets : Slice U8} {answer : TcpHostAnswer} {read : List U8}

/-- A row whose name the application does not hold, and did not release, is CLOSED and keeps nothing. -/
theorem closed_of_not_held (given : GivesRel mem laws c.config c.key c.cookieKey c.deviceMtu.val s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (present : SlotSome mem s i row) (owned : row.orphaned = false)
    (no : ¬ NameHeld l (slotRecordId i row)) :
    row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize ∧ row.incarnation.recv.fin = false ∧
      row.incarnation.ended = none := by
  obtain ⟨rel, gives⟩ := given
  by_cases numbered : row.generation = 0#u64
  · obtain ⟨-, _, base, -⟩ := rel
    obtain ⟨cs, -, rows, -⟩ := base.witness
    have closed : row.state = .Closed := by
      by_contra open_
      obtain ⟨_, -, positive⟩ := active_of_open rows.rows present open_
      rw [numbered] at positive
      exact absurd positive (by decide)
    exact ⟨closed, (rows.2.ends i row present).fresh closed numbered⟩
  · rcases nameHeld_of_row rel gives.unheld present numbered owned with held | ⟨-, gone⟩
    · exact (no held).elim
    · exact row_of_given_up rel present numbered owned gone

/-- A call on a name the application does not hold. -/
theorem not_held_refused
    (given : GivesRel mem laws c.config c.key c.cookieKey c.deviceMtu.val s l h)
    (asked : calledName call = some who)
    (run : inPlaceCall mem s now (call, octets) = ok ((answer, read), s'))
    (no : ¬ NameHeld l (tcpNameId who)) : answer = .Refused .ConnectionDoesNotExist := by
  by_cases free : Free mem s who
  · exact in_place_call_free laws (counted_of_rel given.1) free asked run
  simp only [Free, not_forall, not_not] at free
  obtain ⟨row, present, owned⟩ := free
  have is : slotRecordId who.row row = tcpNameId who := by unfold slotRecordId; rw [owned.1]
  obtain ⟨closed, empty⟩ := closed_of_not_held given present owned.2 (is ▸ no)
  obtain ⟨⟨-, _, base, -⟩, -⟩ := given
  obtain ⟨cs, -, rows, bounds, due⟩ := base.witness
  exact closed_refused rows.rows bounds due present closed owned asked run fun _ => empty

/-- A call on a name the application holds, under every reading of the log. -/
theorem held_answered (given : SizedRel mem laws c s l h) (reads : Reads c l ds)
    (asked : calledName call = some who)
    (run : inPlaceCall mem s now (call, octets) = ok ((answer, read), s'))
    (held : NameHeld l (tcpNameId who)) :
    ∃ last buffer, lastLog (ds (tcpNameId who)) = some last ∧ SendBuffer mem c who.row buffer ∧
      NamedAnswer buffer last.agreed (entries last.log) (Reached l now)
        (standsOf (recordAt ds (toHostLog (project l)) (tcpNameId who))) octets.val.length answer call := by
  have reads := reads.tags
  have rel := given.1.1
  obtain ⟨i, row, present, is, numbered, owned⟩ := row_of_nameHeld rel held
  obtain rfl : (⟨i, row.generation⟩ : TcpName) = who := tcpNameId_inj is
  have buffer := given.sendBuffer present
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, own, rows, bounds, due⟩ := base.witness
  have inNames := mem_names_of_nameGiven held.1
  have same := recordAt_same_reading base.toRel own rows.rows reads inNames
  by_cases closed : row.state = .Closed
  swap
  · obtain ⟨inc, active, -⟩ := active_of_open rows.rows present closed
    obtain ⟨d, last, same_, sends, octets, closes, -⟩ :=
      active_every_reading base.toRel own rows.rows reads active
    refine ⟨d, sendSize laws row, last, buffer, ?_⟩
    have stand := stands_of_active own rows.rows present closed
    change standsOf (recordAt cs (toHostLog (project l)) (tcpNameId ⟨i, row.generation⟩)) = _ at stand
    rw [same]
    refine namedAnswer_same same_ sends octets closes (by rw [stand]; split <;> exact nofun)
      (named_open rfl base.clock_inv own rows.rows bounds due active ⟨rfl, owned⟩ asked run stand)
  obtain ⟨inc, last⟩ : ∃ inc, (cs (slotRecordId i row)).getLast? = some inc := by
    obtain ⟨⟨_, _, is, -⟩, -⟩ := own.1 _ inNames
    exact ⟨_, List.getLast?_eq_some_getLast (by
      change cs (tcpNameId ⟨i, row.generation⟩) ≠ []
      rw [is]
      exact List.cons_ne_nil _ _)⟩
  have member := List.mem_of_getLast? last
  have over : ended inc.proto = true := by
    refine (rows.rows.closed_inc_ended _ inNames inc member ?_).1
    rintro ⟨j, other, there, open_, id_, -⟩
    obtain rfl : j = i := congrArg TcpName.row (tcpNameId_inj id_)
    obtain rfl := Option.some.inj
      (Library.ok_inj (there.choose_spec.2.2.symm.trans present.choose_spec.2.2))
    exact open_ closed
  have after := held_after_end own base.open_first inNames held.2.1 member over
  have keeps := ((rows.2.ends i row present).against closed numbered inc last).closed.held after owned
  obtain ⟨d, inside, lastD, which⟩ := Uniq.ended_every_reading own reads inNames
    ⟨rows.rows.reopen_no_syn_data _ inNames, rows.rows.listen_start_clean _ inNames⟩ (base.open_first _)
    held.2.1 last over fun before rest split done x here => by
      have := keeps.after_end before rest split done x here
      cases x with
      | report t r => exact .inl ⟨t, r, rfl⟩
      | user t ask =>
        cases ask with
        | receive d => exact .inr (.inl ⟨t, d, rfl⟩)
        | _ => cases this
      | refused t ask e =>
        cases ask with
        | receive d => exact .inr (.inr ⟨t, d, e, rfl⟩)
        | _ => cases this
      | _ => cases this
  refine ⟨d, sendSize laws row, lastD, buffer, ?_⟩
  rw [same, stands_of_ended own rows.rows inNames last over]
  by_cases receives : ∃ count, call = .ReceiveRead ⟨i, row.generation⟩ count
  · obtain ⟨count, rfl⟩ := receives
    have answered := receive_named_ended (who := ⟨i, row.generation⟩) rows.rows present closed keeps after
      ⟨rfl, owned⟩ (in_place_call run)
    rcases which with ⟨proto, octets, told⟩ | ⟨quiet, -, every, noFin, ends⟩
    · obtain ⟨_, _, _, trace⟩ := (own.1 _ inNames).2.2.2.2.2.2.2.2 inc member
      obtain ⟨_, _, _, traceD⟩ := (reads.1 _ inNames).2.2.2.2.2.2.2.2 d inside
      exact receive_same_ended (Uniq.saysSame_of_protoRel trace.valid_trace traceD.valid_trace proto
        (rows.rows.all_syns_ws _ inNames inc member)) octets after
        (held_after_end reads base.open_first inNames held.2.1 inside (Uniq.ended_protoRel proto ▸ over))
        told answered
    · exact receive_nothing_ended every noFin ends quiet answered
  · have refused := closed_refused rows.rows bounds due present closed ⟨rfl, owned⟩ asked run
      fun is => (receives is).elim
    cases call <;> cases asked <;> first | exact refused | exact (receives ⟨_, rfl⟩).elim

end TcpLayerAcceptance

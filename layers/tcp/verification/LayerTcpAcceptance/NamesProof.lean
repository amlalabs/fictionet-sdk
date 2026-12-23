import LayerTcpAcceptance.NamesReads
import LayerTcpAcceptance.PlaceRead
import LayerTcpAcceptance.StatusSaysProof
import RfcFormTcpUniqAccepted

/-! # What the reads by name say is what the log says

The `names` clause of `ReadsOk`: STATUS, the octets ready, the refusal a RECEIVE would be told now and the free
room of the send buffer. A name the application does not hold has no row, or a CLOSED one that keeps nothing.
The row of a name it holds says what the last log of the name does, in every reading (`RowSays`,
`ended_every_reading`), and the refusal is the answer the host's own RECEIVE of one octet gives. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerAnswers
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerStepClock (stepped_eq)
open fictionet_interface_streams.tcp (TcpHostAnswer TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {ds : Nat → List (Inc Msg)} {who : TcpName} {row : conn.Conn Bf Rn}

/-- The octets ready in one log are those ready in another that gives them the same places. -/
theorem readyOctets_same {a₁ a₂ : Agreed} {tr₁ tr₂ : List (Entry Msg)} {octets : List U8}
    (ready_ : ReadyOctets a₁ tr₁ octets) (same : Uniq.SaysSame a₁ a₂ (proj tr₁) (proj tr₂))
    (given : receivedStream tr₁ = receivedStream tr₂)
    (accepted : acceptedBytes a₁ (proj tr₁) = acceptedBytes a₂ (proj tr₂)) : ReadyOctets a₂ tr₂ octets := by
  unfold ReadyOctets
  rw [← ready_same same given, ← given, ← accepted]
  exact ready_

/-- The refusal a read tells is what a RECEIVE of one octet would be refused with now, in every reading. -/
theorem SizedRel.refusal_says (given : SizedRel mem laws c s l h) (present : SlotSome mem s who.row row)
    (owned : TcpEffect.ownsName row who.generation) (held : NameHeld l (tcpNameId who)) (reads : Reads c l ds) :
    ∃ last, lastLog (ds (tcpNameId who)) = some last ∧
      match if row.recv_buffer.len > 0#usize then none else readEnd row with
      | none => ∃ n, ReceiveAnswer last.agreed (entries last.log) 1 (.Received n)
          (standsOf (recordAt ds (toHostLog (project l)) (tcpNameId who)))
      | some why => ReceiveAnswer last.agreed (entries last.log) 1 (.Refused why)
          (standsOf (recordAt ds (toHostLog (project l)) (tcpNameId who))) := by
  obtain ⟨_, _, _, run, -⟩ := (sized_meets laws c).call 0#u64
    (.inl (.ReceiveRead who 1#usize, Slice.new U8)) trivial given
  dsimp only [tcpHostApiWithSettleOn] at run
  obtain ⟨⟨⟨answer, read⟩, _⟩, called, -⟩ := Library.bind_ok_inv run
  obtain ⟨last, _, isLast, -, spoken⟩ := held_answered given reads rfl called held
  change ReceiveAnswer last.agreed (entries last.log) 1 answer _ at spoken
  refine ⟨last, isLast, ?_⟩
  obtain ⟨⟨⟨-, _, base, -⟩, -⟩, -⟩ := given
  obtain ⟨_, -, rows, -⟩ := base.witness
  obtain ⟨refuses, gives⟩ := (receive_answer rows.rows (by rw [stepped_eq]) present (in_place_call called)).2 owned
  unfold TcpEffect.receiveRefusal at refuses gives
  by_cases some_ : row.recv_buffer.len > 0#usize
  · obtain ⟨n, is, -⟩ := gives (ite_eq_left some_)
    rw [ite_eq_left some_]
    exact ⟨n, is ▸ spoken⟩
  · rw [ite_eq_right some_] at refuses gives ⊢
    rcases readEnd_eq row with ⟨goes, tells⟩ | ⟨e, te, ends, told, tells⟩
    · obtain ⟨n, is, -⟩ := gives goes
      rw [tells]
      exact ⟨n, is ▸ spoken⟩
    · obtain ⟨te', told', is⟩ := refuses e ends
      obtain rfl := Library.ok_inj (told'.symm.trans told)
      rw [tells]
      rwa [is] at spoken

/-- The octets the row of a held name has ready are, in every reading, the next ones the peer sent. The room and
STATUS are apart: only an open row has them. -/
theorem SizedRel.readable_says (given : SizedRel mem laws c s l h) (present : SlotSome mem s who.row row)
    (owned : TcpEffect.ownsName row who.generation) (held : NameHeld l (tcpNameId who)) :
    ∃ first second, stream.Tcp.readable mem s who = ok (first, second) ∧ ∀ ds, Reads c l ds →
      ∃ last, lastLog (ds (tcpNameId who)) = some last ∧
        ReadyOctets last.agreed (entries last.log) (first.val ++ second.val) := by
  obtain ⟨i, other, there, is, numbered, -⟩ := row_of_nameHeld given.1.1 held
  obtain rfl : (⟨i, other.generation⟩ : TcpName) = who := tcpNameId_inj is
  obtain rfl := SlotSome.unique there present
  obtain ⟨⟨⟨-, _, base, -⟩, -⟩, -⟩ := given
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have named := mem_names_of_nameGiven held.1
  have ruled := own.1 _ named
  obtain ⟨inc, isLast⟩ : ∃ inc, (cs (tcpNameId ⟨i, other.generation⟩)).getLast? = some inc := by
    obtain ⟨⟨_, _, split, -⟩, -⟩ := ruled
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [split]; exact List.cons_ne_nil _ _)⟩
  have member := List.mem_of_getLast? isLast
  have kept := Uniq.no_discards ruled (base.open_first _) (Uniq.passiveFirst_of_hostRules own.2 _) held.2.1 member
  obtain ⟨first, second, run, size, octets⟩ := readable_held rows present isLast own named numbered owned kept
  have own_ : ReadyOctets inc.agreed (entries inc.log) (first.val ++ second.val) := ⟨size, octets⟩
  obtain ⟨_, _, _, trace⟩ := ruled.2.2.2.2.2.2.2.2 inc member
  refine ⟨first, second, run, fun ds reads => ?_⟩
  have second_ := reads.tags.1 _ named
  have accepted {d : Inc Msg} (inside : d ∈ ds (tcpNameId ⟨i, other.generation⟩))
      (proto : Uniq.ProtoRel inc.proto d.proto) :
      acceptedBytes inc.agreed inc.proto = acceptedBytes d.agreed d.proto := by
    obtain ⟨_, _, _, traceD⟩ := second_.2.2.2.2.2.2.2.2 d inside
    exact Uniq.acceptedBytes_protoRel trace.valid_trace traceD.valid_trace proto
      (rows.rows.all_syns_ws _ named inc member)
  by_cases closed : other.state = .Closed
  · obtain ⟨inc', last', -, keeps, d, inside, lastD, which⟩ := ended_every_reading own rows base.open_first reads.tags
      present closed numbered owned.2 named held.2.1
    obtain rfl := Option.some.inj (last'.symm.trans isLast)
    refine ⟨d, lastD, ?_⟩
    rcases which with ⟨proto, same, told⟩ | ⟨quiet, none_, every, -⟩
    · exact readyOctets_same own_ same told (accepted inside proto)
    · have zero : ready inc'.agreed (entries inc'.log) = 0 := by
        unfold ready
        unfold allReceived at every
        omega
      have empty : first.val ++ second.val = [] := List.eq_nil_of_length_eq_zero (own_.1.trans zero)
      rw [empty]
      refine ⟨?_, fun k below => (Nat.not_lt_zero k below).elim⟩
      unfold ready
      change _ = rcvdData d.agreed d.proto - _
      rw [quiet]
      exact (Nat.zero_sub _).symm
  · obtain ⟨inc', active, -⟩ := active_of_open rows.rows present closed
    obtain rfl := Option.some.inj (active.2.2.1.symm.trans isLast)
    obtain ⟨d, lastD, same, -, told, -, proto⟩ := active_every_reading base.toRel own rows.rows reads.tags active
    exact ⟨d, lastD, readyOctets_same own_ same told (accepted (List.mem_filter.mp (List.mem_of_getLast? lastD)).1 proto)⟩

/-- STATUS and the free room of an open row, in every reading. -/
theorem SizedRel.open_says (given : SizedRel mem laws c s l h) (present : SlotSome mem s who.row row)
    (owned : TcpEffect.ownsName row who.generation) (open_ : row.state ≠ .Closed) :
    ∃ status room back, stream.Tcp.status mem s who = ok (some status) ∧
      stream.Tcp.send_room mem s who = ok (room, back) ∧ ∀ ds, Reads c l ds →
      ∃ last, lastLog (ds (tcpNameId who)) = some last ∧
        StatusSays (sendSize laws row) last.agreed (entries last.log)
          (recordAt ds (toHostLog (project l)) (tcpNameId who)) status ∧
        match room with
        | none => sendSize laws row = unacked last.agreed (entries last.log)
        | some (first, second) => standsOf (recordAt ds (toHostLog (project l)) (tcpNameId who)) ≠ .closed ∧
            0 < first.length ∧
              first.length + second.length + unacked last.agreed (entries last.log) = sendSize laws row := by
  have empty := given.1.2.listens _ _ present
  obtain ⟨⟨⟨-, _, base, -⟩, -⟩, -⟩ := given
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have is : slotRecordId who.row row = tcpNameId who := by unfold slotRecordId; rw [owned.1]
  have ring := (rows.rows.slot_wf _ _ present).send_ring
  have fits : row.send_buffer.len.val ≤ sendSize laws row := ring.2.1
  obtain ⟨status, isStatus, of, free⟩ := status_live laws present.choose_spec.2.2 owned open_ fits
  obtain ⟨room, back, isRoom, runs⟩ := room_open laws present ⟨open_, owned⟩ ring
  refine ⟨status, room, back, isStatus, isRoom, fun ds reads => ?_⟩
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows present open_
  obtain ⟨d, lastD, same, sends, told, closes, proto⟩ :=
    active_every_reading base.toRel own rows.rows reads.tags active
  have stands := stands_of_active own rows.rows present open_
  have record := recordAt_same_reading base.toRel own rows.rows reads.tags active.in_names
  have queued : row.send_buffer.len.val = unacked d.agreed (entries d.log) := by
    rw [queued_own own rows.rows active empty]
    unfold unacked written
    rw [sends]
    exact congrArg _ same.acked
  have spoken := (row_says_own base own rows active).other same sends told closes proto
  rw [← record] at stands spoken
  rw [is] at stands spoken lastD
  have sockets : SocketsOk status (recordAt ds (toHostLog (project l)) (tcpNameId who)) := by
    rw [← is, record]
    by_cases listens : row.state = .Listen
    · rw [recordAt_listen own rows.rows present listens]
      exact sockets_listen of listens
    · have four : HasFourTuple row.state := by cases state : row.state <;> trivial
      rw [recordAt_tcb own rows.rows present four]
      exact sockets_connected of listens
  refine ⟨d, lastD, status_says of spoken queued (by unfold sendSize at fits ⊢; omega) sockets, ?_⟩
  cases room with
  | none => exact runs.trans queued
  | some runs_ =>
    obtain ⟨first, second⟩ := runs_
    refine ⟨?_, runs.1, queued ▸ runs.2⟩
    rw [stands]
    split <;> nofun

/-- The clause of `ReadsOk` on the reads by name. -/
theorem SizedRel.names (given : SizedRel mem laws c s l h) (who : TcpName) :
    ∃ r, (stackFns mem).names s who = ok r ∧
      (¬ NameHeld l (tcpNameId who) → r.Nothing) ∧
      (NameHeld l (tcpNameId who) → ∀ cs, Reads c l cs → ∃ last buffer,
        lastLog (cs (tcpNameId who)) = some last ∧ SendBuffer mem c who.row buffer ∧
        r.Say buffer last.agreed (entries last.log)
          (recordAt cs (toHostLog (project l)) (tcpNameId who))) := by
  have rel := given.1.1
  by_cases held : NameHeld l (tcpNameId who)
  swap
  · have there {row : conn.Conn Bf Rn} := slotSome_of_read (i := who.row) (row := row) laws (counted_of_rel rel)
    obtain ⟨_, rows⟩ := given.rows
    obtain ⟨r, run, nothing⟩ := names_nothing (who := who) laws
      (fun row read => (rows.slot_wf _ _ (there read)).recv_ring) fun row read owned =>
        closed_of_not_held given.1 (there read) owned.2 (by
          unfold slotRecordId
          rw [owned.1]
          exact held)
    exact ⟨r, run, fun _ => nothing, fun yes => (held yes).elim⟩
  obtain ⟨i, row, present, is, numbered, orphaned⟩ := row_of_nameHeld rel held
  obtain rfl : (⟨i, row.generation⟩ : TcpName) = who := tcpNameId_inj is
  have owned : TcpEffect.ownsName row row.generation := ⟨rfl, orphaned⟩
  have read := present.choose_spec.2.2
  obtain ⟨first, second, readable, octets⟩ := given.readable_says (who := ⟨i, row.generation⟩) present owned held
  have refusal := (read_refusal_eq (who := ⟨i, row.generation⟩) read).trans (congrArg ok (ite_eq_left owned))
  have buffer := given.sendBuffer present
  by_cases closed : row.state = .Closed
  · obtain ⟨back, room⟩ := room_none (s := s) (who := ⟨i, row.generation⟩) laws fun other there live => by
      obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans read))
      exact live.1 closed
    have status : stream.Tcp.status mem s ⟨i, row.generation⟩ = ok none :=
      status_none read fun other same _ => by cases same; exact closed
    refine ⟨_, names_of status readable refusal room, fun no => (no held).elim, fun _ ds reads => ?_⟩
    obtain ⟨last, isLast, ready_⟩ := octets ds reads
    obtain ⟨last', isLast', told⟩ := given.refusal_says (who := ⟨i, row.generation⟩) present owned held reads
    obtain rfl := Option.some.inj (isLast'.symm.trans isLast)
    have stands : standsOf (recordAt ds (toHostLog (project l)) (tcpNameId ⟨i, row.generation⟩)) = .closed := by
      obtain ⟨-, _, base, -⟩ := rel
      obtain ⟨cs, own, rows, -⟩ := base.witness
      have named := mem_names_of_nameGiven held.1
      obtain ⟨inc, isEnd, over, -⟩ := ended_every_reading own rows base.open_first reads.tags present closed
        numbered orphaned named held.2.1
      rw [recordAt_same_reading base.toRel own rows.rows reads.tags named]
      exact stands_of_ended own rows.rows named isEnd over
    exact ⟨last', _, isLast', buffer, stands, ready_, told, .inl stands⟩
  · obtain ⟨status, room, back, isStatus, isRoom, spoken⟩ :=
      given.open_says (who := ⟨i, row.generation⟩) present owned closed
    refine ⟨_, names_of isStatus readable refusal isRoom, fun no => (no held).elim, fun _ ds reads => ?_⟩
    obtain ⟨last, isLast, ready_⟩ := octets ds reads
    obtain ⟨last', isLast', told⟩ := given.refusal_says (who := ⟨i, row.generation⟩) present owned held reads
    obtain ⟨last'', isLast'', statusSays, roomSays⟩ := spoken ds reads
    obtain rfl := Option.some.inj (isLast'.symm.trans isLast)
    obtain rfl := Option.some.inj (isLast''.symm.trans isLast')
    refine ⟨last'', _, isLast'', buffer, statusSays, ready_, told, ?_⟩
    cases room with
    | none => exact .inr roomSays
    | some runs => exact roomSays

end TcpLayerAcceptance

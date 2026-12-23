import LayerTcpAcceptance.NamedSendClose
import RfcFormTcpEndedReadings
import RfcFormTcpUniqAnswers
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A RECEIVE on a connection that ended, in every reading

A CLOSED row the application still holds is empty exactly when, in every reading of the log, a RECEIVE on its
name may be told that the connection does not exist (RFC 9293 3.10.3). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- A RECEIVE on the CLOSED row says that the connection does not exist: no octet is left, no FIN of the
peer, and no other end to tell. -/
def SaysGone {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.recv_buffer.len = 0#usize ∧ row.recv.fin = false ∧
    (row.incarnation.ended = none ∨ row.incarnation.ended = some .ConnectionDoesNotExist)

/-- "Connection does not exist" is the answer to a RECEIVE after the end exactly when nothing is left. -/
theorem receive_gone_iff {Message : Type} (a : Agreed) (tr : List (Entry Message)) :
    ReceiveAnswer a tr 1 (.Refused .ConnectionDoesNotExist) .closed ↔
      ready a tr = 0 ∧ (peerFinSeq a (proj tr)).isSome = false ∧ NothingLeft a tr := by
  unfold ReceiveAnswer
  split
  · next more => exact ⟨fun ⟨_, is, _⟩ => (nomatch is), fun ⟨none_, _⟩ => by omega⟩
  next empty =>
  split
  · next fin => exact ⟨fun is => (nomatch is), fun ⟨_, no, _⟩ => (nomatch fin.symm.trans no)⟩
  next fin =>
  refine ⟨fun is => ⟨by omega, Bool.eq_false_iff.mpr fin, ?_⟩, fun ⟨_, _, left⟩ => .inr ⟨rfl, left⟩⟩
  rcases is with ⟨told, why, is, same, report⟩ | ⟨-, left⟩
  · cases is
    cases why <;> try exact same.elim
    obtain ⟨⟨_, event⟩, -, ends⟩ := List.any_eq_true.mp report.2.2.2.1
    have other : (CallError.connectionDoesNotExist == .connectionReset) = false ∧
        (CallError.connectionDoesNotExist == .connectionRefused) = false ∧
        (CallError.connectionDoesNotExist == .connectionTimedOut) = false := ⟨rfl, rfl, rfl⟩
    simp only [other, Bool.false_and, Bool.or_false, Bool.and_false] at ends
    split at ends <;> cases ends
  · exact left

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs ds : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- What `ended` says of the row, against the log. -/
private theorem no_end_iff (held : ClosedRowHeld (bufLaw laws) row inc) (noFin : row.recv.fin = false) :
    (row.incarnation.ended = none ∨ row.incarnation.ended = some .ConnectionDoesNotExist) ↔
      ∀ e, e.isEnd = true → endsWith inc.agreed inc.proto e = false := by
  have why := held.why
  cases is : row.incarnation.ended with
  | none => rw [is] at why; exact ⟨fun _ => why noFin, fun _ => .inl rfl⟩
  | some e =>
    rw [is] at why
    obtain ⟨e', names, ends⟩ := why
    refine ⟨fun none_ => ?_, fun none_ => ?_⟩
    · rcases none_ with none_ | none_ <;> cases none_
      cases names
    · rw [none_ e' (by cases e <;> cases names <;> rfl)] at ends
      cases ends

/-- A CLOSED row that is not released or given up holds the end of its connection's log in the invariant's
reading, and any other reading has the same end, or ends with a log without an event of the protocol. -/
theorem ended_every_reading
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) (openFirst : OpenFirstLog (toHostLog l))
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      ds (tcpCookieTags cookieKey))
    (slot : SlotSome mem s i row) (closed : row.state = .Closed) (numbered : row.generation ≠ 0#u64)
    (owned : row.orphaned = false) (named : slotRecordId i row ∈ names (toHostLog l))
    (kept : ¬ RecordGivenUp (subLog (slotRecordId i row) (toHostLog l))) :
    ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧ ended inc.proto = true ∧
      ClosedRowHeld (bufLaw laws) row inc ∧
      ∃ d ∈ ds (slotRecordId i row), lastLog (ds (slotRecordId i row)) = some d ∧
        ((Uniq.ProtoRel inc.proto d.proto ∧ Uniq.SaysSame inc.agreed d.agreed inc.proto d.proto ∧
            receivedStream (entries inc.log) = receivedStream (entries d.log)) ∨
          (d.proto = [] ∧ receivedStream (entries d.log) = [] ∧ allReceived inc.agreed (entries inc.log) ∧
            (peerFinSeq inc.agreed inc.proto).isNone = true ∧
            ∀ e, e.isEnd = true → endsWith inc.agreed inc.proto e = false)) := by
  have first := own.1 _ named
  have second := reads.1 _ named
  obtain ⟨inc, last⟩ : ∃ inc, (cs (slotRecordId i row)).getLast? = some inc := by
    obtain ⟨⟨_, _, split, -⟩, -⟩ := first
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [split]; exact List.cons_ne_nil _ _)⟩
  have member := List.mem_of_getLast? last
  have over : ended inc.proto = true := by
    refine (rows.1.closed_inc_ended _ named inc member ?_).1
    rintro ⟨other, found, ⟨_, _, _, there⟩, live, same, -⟩
    obtain rfl : other = i := congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj same)
    obtain ⟨_, _, _, here⟩ := slot
    obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans here))
    exact live closed
  have held := ((rows.2.ends i row slot).against closed numbered inc last).closed.held
    (held_after_end own openFirst named kept member over) owned
  obtain ⟨d, inside, isLast, readings⟩ := Uniq.ended_every_reading own reads named
    ⟨rows.1.reopen_no_syn_data _ named, rows.1.listen_start_clean _ named⟩ (openFirst _) kept last over
    (fun before after split shut x listed => by
      have may := held.after_end before after split shut x listed
      cases x with
      | report t r => exact .inl ⟨t, r, rfl⟩
      | user t call => cases call <;> first | exact .inr (.inl ⟨_, _, rfl⟩) | cases may
      | refused t call e => cases call <;> first | exact .inr (.inr ⟨_, _, _, rfl⟩) | cases may
      | _ => cases may)
  refine ⟨inc, last, over, held, d, inside, isLast, readings.imp_left fun ⟨rel, given, _⟩ => ⟨rel, ?_, given⟩⟩
  obtain ⟨_, _, _, trace⟩ := first.2.2.2.2.2.2.2.2 inc member
  obtain ⟨_, _, _, traceD⟩ := second.2.2.2.2.2.2.2.2 d inside
  exact Uniq.saysSame_of_protoRel trace.valid_trace traceD.valid_trace rel (rows.1.all_syns_ws _ named inc member)

/-- In every reading of the log, a RECEIVE on the name of a CLOSED row that is not released or given up may
say that the connection does not exist exactly when one on the row does. -/
theorem ended_says
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) (openFirst : OpenFirstLog (toHostLog l))
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      ds (tcpCookieTags cookieKey))
    (slot : SlotSome mem s i row) (closed : row.state = .Closed) (numbered : row.generation ≠ 0#u64)
    (owned : row.orphaned = false) (named : slotRecordId i row ∈ names (toHostLog l))
    (kept : ¬ RecordGivenUp (subLog (slotRecordId i row) (toHostLog l))) :
    ∃ d, lastLog (ds (slotRecordId i row)) = some d ∧
      (ReceiveAnswer d.agreed (entries d.log) 1 (.Refused .ConnectionDoesNotExist) .closed ↔ SaysGone row) := by
  obtain ⟨inc, -, over, held, d, inside, isLast, readings⟩ :=
    ended_every_reading own rows openFirst reads slot closed numbered owned named kept
  have octets := held.octets
  have fin := held.fin
  have ends := no_end_iff held
  refine ⟨d, isLast, (receive_gone_iff _ _).trans ?_⟩
  have length : row.recv_buffer.len = 0#usize ↔ row.recv_buffer.len.val = 0 :=
    ⟨fun is => by rw [is]; rfl, fun is => UScalar.eq_of_val_eq (is.trans rfl)⟩
  unfold ready SaysGone
  rw [length]
  rcases readings with ⟨rel, same, given⟩ | ⟨quiet, none_, all, noFin, noEnd⟩
  · have after := held_after_end reads openFirst named kept inside ((Uniq.ended_protoRel rel).symm.trans over)
    unfold NothingLeft allReceived
    change (rcvdData d.agreed d.proto - _ = 0 ∧ (peerFinSeq d.agreed d.proto).isSome = false ∧
      (_ → _ = rcvdData d.agreed d.proto ∧ (peerFinSeq d.agreed d.proto).isNone = true ∧
        (endsWith d.agreed d.proto _ || endsWith d.agreed d.proto _ || endsWith d.agreed d.proto _) = false)) ↔ _
    rw [← same.received, ← same.peerFin, ← same.ends, ← same.ends, ← same.ends, ← given, fin, octets]
    simp only [Bool.or_eq_false_iff]
    constructor
    · rintro ⟨empty, noFin, left⟩
      obtain ⟨-, -, ⟨reset, refused⟩, timeout⟩ := left after
      exact ⟨by omega, noFin, (ends noFin).mpr fun e isEnd => by
        cases e <;> first | exact reset | exact refused | exact timeout | cases isEnd⟩
    · rintro ⟨empty, noFin, none_⟩
      have quiet := (ends noFin).mp none_
      refine ⟨by omega, noFin, fun _ => ⟨by omega, ?_, ⟨quiet _ rfl, quiet _ rfl⟩, quiet _ rfl⟩⟩
      rw [← Option.not_isSome, fin, noFin]; rfl
  · have noFin : row.recv.fin = false := by
      rw [← fin, ← Option.not_isNone, noFin]; rfl
    change _ = rcvdData inc.agreed inc.proto at all
    refine iff_of_true ⟨?_, ?_, fun after => ?_⟩ ⟨by omega, noFin, (ends noFin).mpr noEnd⟩
    · change rcvdData d.agreed d.proto - _ = 0
      rw [quiet]; exact Nat.zero_sub _
    · change (peerFinSeq d.agreed d.proto).isSome = false
      rw [quiet]; rfl
    · unfold heldAfterEnd at after
      change (ended d.proto && _) = true at after
      rw [quiet] at after; cases after

end

end TcpLayerAcceptance

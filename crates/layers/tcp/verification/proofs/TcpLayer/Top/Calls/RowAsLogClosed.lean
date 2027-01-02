import LayerTcpAcceptance.EndedSays
import LayerTcpAcceptance.GivenUpRow
import TcpLayer.Lemmas.RowAsLog.OpenRow
import TcpLayer.Top.Calls.Relation

/-! # A CLOSED row that is not released reads as its log reads

`closed_row_reads`: what the row keeps for a RECEIVE after the end (RFC 9293 3.10.3, 3.9.1) is what the log of its
connection has left: the octets, the peer's FIN and how the connection ended. After an ABORT it keeps nothing
(3.10.5). The octets that were queued for sending are not said: no call reads them once the row is CLOSED.

A reading may put a new log without an event after the one that ended, so `current` is not the ended log in
every reading. The clauses are on the last log that has an event (`lastLog`), and one reading has it current. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerRowAsLog
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The row has nothing for a RECEIVE: no octet, no FIN of the peer and no end to tell. -/
def KeepsNothing (row : conn.Conn Bf Rn) : Prop :=
  row.recv_buffer.len = 0#usize ∧ row.recv.fin = false ∧ row.incarnation.ended = none

/-- The CLOSED row `row` against the log of the connection `c`. -/
structure ClosedRowReads (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) (c : Inc Msg) : Prop where
  /-- The connection ended, or the log has no event of the protocol. -/
  over : ended c.proto = true ∨ c.proto = []
  unread : (receivedStream (entries c.log)).length + row.recv_buffer.len.val = rcvdData c.agreed c.proto
  octets : (peerOctets c.agreed c.proto).drop (receivedStream (entries c.log)).length =
    (tcpOcts (TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer)).map some
  peerFin : row.recv.fin = (peerFinSeq c.agreed c.proto).isSome
  /-- `ended` is how the connection ended: reset, refused or timed out. With none, and no FIN of the peer, it
  ended in no such way. -/
  why : match row.incarnation.ended with
    | some e => ∃ told, endError e = some told ∧ endsWith c.agreed c.proto told = true
    | none => row.recv.fin = false → ∀ e, e.isEnd = true → endsWith c.agreed c.proto e = false

variable {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {row : conn.Conn Bf Rn}

/-- A CLOSED row that is not released, in every reading of the log. The name has generation 0 when no OPEN gave it. -/
theorem closed_row_reads (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (closed : row.incarnation.state = .Closed) :
    let events := toHostLog (project l)
    let Reads cs := HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig events cs
      (tcpCookieTags cookieKey)
    (nm.generation = 0#u64 → ¬ HostCalls.NameGiven (project l) (tcpNameId nm) ∧ KeepsNothing row) ∧
    (nm.generation ≠ 0#u64 → RecordGivenUp (subLog (tcpNameId nm) events) → KeepsNothing row) ∧
    (nm.generation ≠ 0#u64 → ¬ RecordGivenUp (subLog (tcpNameId nm) events) →
      (∀ cs, Reads cs → ∃ c, lastLog (cs (tcpNameId nm)) = some c ∧ ClosedRowReads laws row c) ∧
      ∃ cs, Reads cs ∧ ∃ c, current (cs (tcpNameId nm)) (subLog (tcpNameId nm) events).length = some (c, c.log) ∧
        ended c.proto = true ∧ ClosedRowReads laws row c) := by
  have rel' := rel
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [owned.1]
  have ring := (rows.rows.slot_wf nm.row row slot).recv_wf (LetGo.not_of_held owned.2)
  refine ⟨fun zero => ⟨fun given => ?_, ?_⟩, fun numbered gone => ?_, fun numbered kept => ?_⟩
  · have positive := (rows.rows.gen_mono nm.row nm.generation (mem_names_of_nameGiven given)).1
    rw [zero] at positive
    exact absurd positive (by decide)
  · exact (rows.2.ends nm.row row slot).fresh closed (owned.1.trans zero)
  · obtain ⟨-, rest⟩ := row_of_given_up rel' slot (owned.1 ▸ numbered) owned.2 (is ▸ gone)
    exact rest
  have inNames := names.named slot (owned.1 ▸ numbered)
  have ended_ {ds} (reads) := ended_every_reading (ds := ds) own rows base.opened reads slot closed
    (owned.1 ▸ numbered) owned.2 inNames (is ▸ kept)
  rw [is] at ended_ inNames
  have ownReads {inc : Inc Msg} (over : ended inc.proto = true) (held : ClosedRowHeld (bufLaw laws) row inc) :
      ClosedRowReads laws row inc :=
    ⟨.inl over, held.octets.symm, unread_octets_of ring held.octets fun k inside => (held.bytes k inside).1,
      held.fin.symm, held.why⟩
  refine ⟨fun ds reads => ?_, cs, own, ?_⟩
  · obtain ⟨inc, last, over, held, d, inside, isLast, arms⟩ := ended_ reads
    refine ⟨d, isLast, ?_⟩
    have mine := ownReads over held
    rcases arms with ⟨proto, same, given⟩ | ⟨quiet, none_, all, noFin, noEnd⟩
    · obtain ⟨_, _, _, trace⟩ := (own.1 _ inNames).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
      obtain ⟨_, _, _, traceD⟩ := (reads.1 _ inNames).2.2.2.2.2.2.2.2 d inside
      have stream := peerOctets_protoRel trace.valid_trace traceD.valid_trace proto
        (rows.rows.all_syns_ws _ inNames inc (List.mem_of_getLast? last))
      refine ⟨.inl ((Uniq.ended_protoRel proto).symm.trans over), ?_, ?_, ?_, ?_⟩
      · rw [← given, ← same.received]; exact mine.unread
      · rw [← given]; exact (congrArg (List.drop _) stream).symm.trans mine.octets
      · rw [← same.peerFin]; exact mine.peerFin
      · have why := mine.why
        simp only [same.ends] at why
        exact why
    · change _ = rcvdData inc.agreed inc.proto at all
      have unread := mine.unread
      have empty : row.recv_buffer.len.val = 0 := by omega
      have fin : row.recv.fin = false := by
        rw [mine.peerFin, ← Option.not_isNone, noFin]; rfl
      have octets : TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer = [] := List.eq_nil_of_length_eq_zero
        ((TcpLayerTopDataRing.ringBytes_length (bufLaw laws) row.recv_buffer ring).trans empty)
      refine ⟨.inr quiet, ?_, ?_, ?_, ?_⟩
      · rw [none_, quiet, empty]; rfl
      · rw [none_, quiet, octets]; rfl
      · rw [fin, quiet]; rfl
      · have why := mine.why
        split at why
        · next e _ =>
          obtain ⟨told, names_, ends⟩ := why
          rw [noEnd told (by cases e <;> cases names_ <;> rfl)] at ends
          cases ends
        · next none_ => rw [quiet]; exact fun _ _ _ => rfl
  · obtain ⟨inc, last, over, held, -⟩ := ended_ own
    have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
        ((cs (tcpNameId nm)).map fun z => z.own).flatten.length := by
      simpa using congrArg List.length (own.1 _ inNames).2.2.2.2.2.1
    exact ⟨inc, length ▸ Uniq.current_last _ _ last, over, ownReads over held⟩

/-- No connection ends for want of memory. -/
theorem ended_not_memory (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (closed : row.incarnation.state = .Closed) :
    row.incarnation.ended ≠ some .InsufficientResources := fun is => by
  obtain ⟨unnamed, gone, kept⟩ := closed_row_reads rel read owned closed
  by_cases zero : nm.generation = 0#u64
  · exact nomatch (unnamed zero).2.2.2.symm.trans is
  by_cases given : RecordGivenUp (subLog (tcpNameId nm) (toHostLog (project l)))
  · exact nomatch (gone zero given).2.2.symm.trans is
  obtain ⟨-, _, -, _, -, -, reads⟩ := kept zero given
  have why := reads.why
  rw [is] at why
  obtain ⟨_, none_, -⟩ := why
  cases none_

end TcpTop

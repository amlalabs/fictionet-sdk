import LayerTcpAcceptance.EndedSays
import LayerTcpAcceptance.NamedReadings
import RfcFormTcpHeldSettings
import TcpLayer.Lemmas.ReceiveGives.Streams
import TcpLayer.Lemmas.RowAsLog.OpenRow

/-! # The row and the last connection log of its name, for RECEIVE

`UnreadIs row c`: what the row has unread is what the log `c` has left to give (`rest`). It holds for the last log
of the invariant's reading, the row open (`unread_of_open`) or CLOSED (`unread_of_closed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerRowAsLog
open TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The octets the row has unread, in order. -/
noncomputable abbrev unreadOf (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) : Bytes :=
  tcpOcts (TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer)

variable {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {w : List LayerEv} {cs : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn}

/-- An open row, and the log of its connection. No log that starts afresh after another has a connection. -/
theorem unread_of_open
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (openFirst : OpenedLog (toHostLog l))
    (slot : SlotSome mem s i row) (open_ : row.incarnation.state ≠ .Closed) :
    ∃ inc, ActiveRowInc deviceMtu mem laws s cs l i row inc ∧ ended inc.proto = false ∧
      rest inc.agreed (entries inc.log) = (unreadOf laws row).map some ∧
      ∀ k, (cs (slotRecordId i row))[k + 1]? = some inc → inc.start ≠ .fresh := by
  obtain ⟨inc, active, -⟩ := active_of_open rows slot open_
  have last := active.2.2.1
  have record := own.1 _ active.in_names
  refine ⟨inc, active, active.2.2.2.not_ended, unread_octets own rows active, fun k at_ => ?_⟩
  refine Uniq.no_fresh_of_held record (openFirst.first _) (Uniq.passiveFirst_of_hostRules own.2 _) last ?_ at_
  by_cases listens_ : row.incarnation.state = .Listen
  · refine .inr ?_
    by_contra no
    have := Uniq.recordAt_listening record last
    rw [recordAt_listen own rows slot listens_, ite_eq_right no] at this
    cases this
  · refine .inl ?_
    rw [← Uniq.recordAt_tcbs record last, recordAt_tcb own rows slot
      (by change HasFourTuple row.incarnation.state; cases state : row.incarnation.state <;> trivial)]
    exact List.cons_ne_nil _ _

/-- The last log of a CLOSED row's name ended. -/
theorem ended_of_closed (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (slot : SlotSome mem s i row) (closed : row.incarnation.state = .Closed)
    (named : slotRecordId i row ∈ names (toHostLog l)) :
    ∀ c, (cs (slotRecordId i row)).getLast? = some c → ended c.proto = true := fun c last => by
  refine (rows.1.closed_inc_ended _ named c (List.mem_of_getLast? last) ?_).1
  rintro ⟨other, found, ⟨_, _, _, there⟩, live, same, -⟩
  obtain rfl : other = i := congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj same)
  obtain ⟨_, _, _, here⟩ := slot
  obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans here))
  exact live closed

/-- A CLOSED row that the application still holds, and the log of the connection that ended. -/
theorem unread_of_closed
    (own : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) (openFirst : OpenedLog (toHostLog l))
    (slot : SlotSome mem s i row) (closed : row.incarnation.state = .Closed) (numbered : row.generation ≠ 0#u64)
    (owned : row.orphaned = false) (named : slotRecordId i row ∈ names (toHostLog l))
    (kept : ¬ RecordGivenUp (subLog (slotRecordId i row) (toHostLog l))) :
    ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧ ended inc.proto = true ∧
      nextStart inc.toConn = .fresh ∧ rest inc.agreed (entries inc.log) = (unreadOf laws row).map some ∧
      ∀ k, (cs (slotRecordId i row))[k + 1]? = some inc → inc.start ≠ .fresh := by
  obtain ⟨inc, last, over, held, -⟩ :=
    ended_every_reading own rows openFirst own slot closed numbered owned named kept
  have record := own.1 _ named
  have at_ : (cs (slotRecordId i row))[(cs (slotRecordId i row)).length - 1]? = some inc := by
    rwa [← List.getLast?_eq_getElem?]
  refine ⟨inc, last, over, (record.2.2.2.2.1 inc last over).resolve_right fun h => ?_, ?_, fun k at' fresh => ?_⟩
  · obtain ⟨_, next, -⟩ := Uniq.returnsToListen_of_hostReads own named _ inc at_ over h
    have := (List.getElem?_eq_some_iff.mp next).1
    omega
  · exact unread_octets_of (rows.1.slot_wf i row slot).recv_ring held.octets fun k inside => (held.bytes k inside).1
  · have begun := ((rows.2.ends i row slot).against closed numbered inc last).begun (by rw [fresh]; rfl)
    obtain ⟨e, member, opens⟩ := List.any_eq_true.mp begun
    cases e with
    | user t call =>
      have := Uniq.fresh_no_open record (openFirst.first _) (Uniq.passiveFirst_of_hostRules own.2 _) at' fresh member
      cases call <;> simp_all [Entry.openCall, Ev.isOpen]
    | _ => cases opens

end TcpLayerReceiveGives

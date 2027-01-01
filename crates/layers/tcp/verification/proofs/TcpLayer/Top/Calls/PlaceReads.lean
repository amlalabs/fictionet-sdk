import TcpLayer.Lemmas.Data.General.Env.Acked
import TcpLayer.Lemmas.Data.Recv.ClosedReceive
import TcpLayer.Lemmas.Data.Recv.ReadableSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Est.PreLog
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Calls.RowReads

/-! # What the reads of a place say of its connection

`Tcp::row_state`, `row_unread`, `row_ready`, `row_may_send`, `row_may_recv`, `row_can_send`, `row_syn_acknowledged`
and `readable`, from the
log of the connection the place holds: the octets received in order that RECEIVE has not given (RFC 9293
3.10.3), those given to SEND and not acknowledged (3.10.2), and the CLOSE (3.10.4). None of them returns a
host: they change nothing. `cs` is the reading of the log that the invariant keeps, `inc` the last
connection log of the row's name. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open fictionet_interface_streams.tcp (TcpName TcpState)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {slot : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The octets received in order that RECEIVE has not given yet. -/
abbrev readyIn (inc : Inc Msg) : Nat :=
  rcvdData inc.agreed inc.proto - (receivedStream (entries inc.log)).length

private theorem row_read (place : SlotSome mem s slot row) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row) := by
  obtain ⟨_, _, _, read⟩ := place
  exact read

/-- Two rows of one name are one row. -/
private theorem row_of_name {other : Usize} {found : conn.Conn Bf Rn} (there : SlotSome mem s other found)
    (place : SlotSome mem s slot row) (same : slotRecordId other found = slotRecordId slot row) :
    found = row := by
  obtain rfl : other = slot := congrArg TcpName.row (tcpNameId_inj same)
  exact Option.some.inj (Library.ok_inj ((row_read there).symm.trans (row_read place)))

/-- A CLOSED row with nothing unread says nothing. -/
private theorem saysNothing_of_closed (place : SlotSome mem s slot row) (closed : row.state = .Closed)
    (empty : row.recv_buffer.len = 0#usize) (ring : RingSized row.send_buffer) :
    SaysNothing mem s slot := by
  have closed : row.incarnation.state = .Closed := closed
  obtain ⟨room, free, -⟩ := TcpLayerTopDataRing.ring_room_spec _ ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact row_state_closed (row_read place) closed
  · rw [row_unread_some (row_read place), empty]
  · rw [row_ready_some (row_read place), empty]; rfl
  · rw [row_may_send_some (row_read place), closed]; rfl
  · rw [row_may_recv_some (row_read place), closed, empty]; rfl
  · rw [row_can_send_some (row_read place) free, closed]; rfl
  · rw [row_syn_acknowledged_some (row_read place), closed]; rfl

/-- A row that is not CLOSED matches the last connection log of its name. -/
private theorem matched_of_live (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (place : SlotSome mem s slot row) (live : row.state ≠ .Closed) :
    ∃ inc, (cs (slotRecordId slot row)).getLast? = some inc ∧
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc ∧
      0 < row.generation.val := by
  have wf := rows.rows.slot_wf slot row place
  by_cases listens : row.state = .Listen
  · exact (wf.listener listens).2
  · exact (wf.connected (by cases h : row.state <;> simp_all [HasFourTuple])).matched

/-- A place that no OPEN named since it was filled or settled says nothing. -/
theorem place_not_named (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (place : SlotSome mem s slot row) (unnamed : row.generation = 0#u64) : SaysNothing mem s slot := by
  have closed : row.state = .Closed := by
    by_contra live
    obtain ⟨_, _, _, numbered⟩ := matched_of_live rows place live
    rw [unnamed] at numbered
    exact absurd numbered (by decide)
  exact saysNothing_of_closed place closed ((rows.2.ends slot row place).fresh closed unnamed).1
    (rows.rows.slot_wf slot row place).send_ring

/-- `row_state` of a place an OPEN named: none exactly in CLOSED ("i.e., TCB does not exist"), LISTEN while
the name listens, and a later state while it has a TCB (RFC 9293 3.3.2). Which later state is
`TcpLayerAcceptance.connState_of_slot`. -/
theorem place_state
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) (place : SlotSome mem s slot row)
    (named : slotRecordId slot row ∈ names (toHostLog l)) :
    ∃ state, stream.Tcp.row_state mem s slot = ok state ∧
      match state with
      | none => recordAt cs (toHostLog l) (slotRecordId slot row) = ⟨[], []⟩
      | some .Listen => ∃ awaited, recordAt cs (toHostLog l) (slotRecordId slot row) = ⟨[], [awaited]⟩
      | some _ => ∃ pair, recordAt cs (toHostLog l) (slotRecordId slot row) = ⟨[pair], []⟩ := by
  rw [row_state_some (row_read place)]
  have listens := TcpLayerTopHandshakeArriveDispatch.recordAt_listen reads rows.rows place
  have connected := TcpLayerTopHandshakeArriveDispatch.recordAt_tcb reads rows.rows place
  cases state : row.incarnation.state <;> refine ⟨_, rfl, ?_⟩
  case Closed =>
    have closed : row.state = .Closed := state
    rcases TcpLayerTopHandshakeArriveDispatch.recordAt_of_mem_names reads rows.rows named with
      none_ | ⟨_, _, there, same, listening, -⟩ | ⟨_, _, there, same, four, -⟩
    · exact none_
    · rw [row_of_name there place same, closed] at listening; cases listening
    · rw [row_of_name there place same, closed] at four; exact four.elim
  case Listen => exact ⟨_, listens state⟩
  all_goals exact ⟨_, connected (by change HasFourTuple row.incarnation.state; rw [state]; trivial)⟩

/-- The place of a CLOSED row with nothing unread says nothing. An ABORT leaves its row so: it closes the
row and flushes what it held (RFC 9293 3.10.5). -/
theorem place_closed (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (place : SlotSome mem s slot row) (closed : row.incarnation.state = .Closed)
    (empty : row.recv_buffer.len = 0#usize) : SaysNothing mem s slot :=
  saysNothing_of_closed place closed empty (rows.rows.slot_wf slot row place).send_ring

section Named

variable (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
  (place : SlotSome mem s slot row) (last : (cs (slotRecordId slot row)).getLast? = some inc)

include rows place last

private theorem matched_last (live : row.state ≠ .Closed) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc := by
  obtain ⟨_, same, matched, -⟩ := matched_of_live rows place live
  cases last.symm.trans same
  exact matched

/-- What the row of a held connection has unread: the octets received in order that RECEIVE has not
given, each as the peer sent it. -/
private theorem unread_of_held
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (named : slotRecordId slot row ∈ names (toHostLog l)) (numbered : row.generation ≠ 0#u64)
    (current : row.orphaned = false) (kept : (entries inc.log).any Entry.discards = false) :
    row.recv_buffer.len.val = readyIn inc ∧ ∀ k < row.recv_buffer.len.val,
      ((receivedStream (entries inc.log)).length + k, ringByteAt (bufLaw laws) row.recv_buffer k) ∈
        acceptedBytes inc.agreed inc.proto := by
  have inside : inc ∈ cs (slotRecordId slot row) := List.mem_of_getLast? last
  by_cases closed : row.state = .Closed
  · have over : ended inc.proto = true := by
      refine (rows.rows.closed_inc_ended _ named inc inside ?_).1
      rintro ⟨other, found, there, live, same, -⟩
      exact live (row_of_name there place same ▸ closed)
    have held := ((rows.2.ends slot row place).against closed numbered inc last).closed.held
      (by unfold heldAfterEnd; rw [kept]; exact (Bool.and_true _).trans over) current
    have octets := held.octets
    exact ⟨by unfold readyIn; omega, fun k lt => (held.bytes k lt).2⟩
  have matched := matched_last rows place last closed
  by_cases listens : row.state = .Listen
  · have empty := ((rows.rows.pre_sync_clean slot row place).2.1 listens).2.2.1
    have nothing := (matched.listen_sync listens).2.2.1
    rw [empty]
    refine ⟨?_, fun k lt => absurd lt (Nat.not_lt_zero k)⟩
    have zero : rcvdData inc.agreed inc.proto = 0 := by rw [nothing]; rfl
    simp [readyIn, zero]
  have four : HasFourTuple row.state := by cases h : row.state <;> simp_all [HasFourTuple]
  by_cases first : row.state = .SynSent
  · have empty := ((rows.rows.pre_sync_clean slot row place).2.2 first).2.1
    obtain ⟨_, -, -, trace⟩ := (reads.1 _ named).2.2.2.2.2.2.2.2 inc inside
    have none_ : peerSyn inc.proto = none := by
      have phase := matched.phase_eq
      cases taken : peerSyn inc.proto with
      | none => rfl
      | some _ =>
        unfold TcpProtoSpec.phase at phase
        rw [taken, rowPhase, first] at phase
        simp only [Option.isSome_some, ↓reduceIte] at phase
        split_ifs at phase
    have zero : rcvdData inc.agreed inc.proto = 0 :=
      TcpLayerTopHandshakeSynSentEstPreLog.rcvdData_zero_of_noProc inc.agreed
        (TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none trace.events_ok none_)
    rw [empty]
    refine ⟨?_, fun k lt => absurd lt (Nat.not_lt_zero k)⟩
    simp [readyIn, zero]
  obtain ⟨octets, bytes, -⟩ := held_of_match matched four first
  exact ⟨by unfold readyIn; omega, fun k lt => (bytes (LetGo.not_of_held current) k lt).2⟩

/-- `row_unread` and `row_ready` of a held connection: the octets received in order that RECEIVE has not
given (RFC 9293 3.10.3), and whether there are any, CLOSED or not. -/
theorem place_unread
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (named : slotRecordId slot row ∈ names (toHostLog l)) (numbered : row.generation ≠ 0#u64)
    (current : row.orphaned = false) (kept : (entries inc.log).any Entry.discards = false) :
    (∃ n, stream.Tcp.row_unread mem s slot = ok n ∧ n.val = readyIn inc) ∧
      stream.Tcp.row_ready mem s slot = ok (decide (0 < readyIn inc)) := by
  have same := (unread_of_held rows place last reads named numbered current kept).1
  exact ⟨⟨_, row_unread_some (row_read place), same⟩, by rw [row_ready_some (row_read place), same]⟩

/-- `row_may_recv` of a held connection: octets are ready, or its state is one in which more may come
(RFC 9293 3.10.3). -/
theorem place_may_recv
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (named : slotRecordId slot row ∈ names (toHostLog l)) (numbered : row.generation ≠ 0#u64)
    (current : row.orphaned = false) (kept : (entries inc.log).any Entry.discards = false) :
    ∃ state may, stream.Tcp.row_state mem s slot = ok state ∧ stream.Tcp.row_may_recv mem s slot = ok may ∧
      (may = true ↔ 0 < readyIn inc ∨
        state = some .Established ∨ state = some .FinWait1 ∨ state = some .FinWait2) := by
  have same := (unread_of_held rows place last reads named numbered current kept).1
  rw [row_state_some (row_read place), row_may_recv_some (row_read place), same]
  cases row.incarnation.state <;> refine ⟨_, _, rfl, rfl, ?_⟩ <;> simp [receivesIn, stateTold]

/-- A SEND goes out in the state read, by the row, exactly when the state is ESTABLISHED or CLOSE-WAIT
and the log has no CLOSE. -/
private theorem sendsIn_iff :
    (sendsIn row.incarnation.state row.incarnation.send.fin = true ↔
      (stateTold row.incarnation.state = some .Established ∨
          stateTold row.incarnation.state = some .CloseWait) ∧
        (entries inc.log).any Entry.closeCall = false) := by
  have shut (four : HasFourTuple row.state) := (matched_last rows place last
    (by rintro closed; rw [closed] at four; exact four)).fin_called_iff four
  cases state : row.incarnation.state <;> simp only [sendsIn, stateTold]
  case Established | CloseWait =>
    have shut := shut (by show HasFourTuple row.incarnation.state; rw [state]; trivial)
    change row.incarnation.send.fin ≠ .None ↔ _ at shut
    cases fin : row.incarnation.send.fin <;> simp_all
  all_goals simp

/-- `row_may_send`: the connection is in ESTABLISHED or CLOSE-WAIT and the application gave no CLOSE
(RFC 9293 3.10.2, 3.10.4). -/
theorem place_may_send : ∃ state may, stream.Tcp.row_state mem s slot = ok state ∧
    stream.Tcp.row_may_send mem s slot = ok may ∧
    (may = true ↔ (state = some .Established ∨ state = some .CloseWait) ∧
      (entries inc.log).any Entry.closeCall = false) := by
  exact ⟨_, _, row_state_some (row_read place), row_may_send_some (row_read place), sendsIn_iff rows place last⟩

/-- `row_can_send`: a SEND goes out (`place_may_send`), and the octets given to SEND and not acknowledged
do not fill the send buffer. -/
theorem place_can_send
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey)) :
    ∃ state can, stream.Tcp.row_state mem s slot = ok state ∧ stream.Tcp.row_can_send mem s slot = ok can ∧
      (can = true ↔ ((state = some .Established ∨ state = some .CloseWait) ∧
        (entries inc.log).any Entry.closeCall = false) ∧
          written (entries inc.log) - ackedStreamOffset inc.agreed inc.proto <
            row.send_buffer.size.val) := by
  have wf := rows.rows.slot_wf slot row place
  obtain ⟨room, free, total⟩ := TcpLayerTopDataRing.ring_room_spec _ wf.send_ring
  have iff := sendsIn_iff rows place last
  refine ⟨_, _, row_state_some (row_read place), row_can_send_some (row_read place) free, ?_⟩
  rw [Bool.and_eq_true, iff, decide_eq_true_iff]
  refine and_congr_right fun sends => ?_
  have sending := iff.mpr sends
  have fin : row.send.fin = .None := by
    change row.incarnation.send.fin = .None
    cases st : row.incarnation.state <;> cases fin : row.incarnation.send.fin <;> simp_all [sendsIn]
  have open_ : row.state = .Established ∨ row.state = .CloseWait := by
    change row.incarnation.state = _ ∨ row.incarnation.state = _
    cases st : row.incarnation.state <;> simp_all [sendsIn]
  have four : HasFourTuple row.state := by rcases open_ with h | h <;> rw [h] <;> trivial
  have matched := matched_last rows place last (by rcases open_ with h | h <;> simp [h])
  have past : row.send.iss.val < row.send.una.val := by
    refine lt_of_le_of_ne (wf.connected four).iss_le_una fun same => ?_
    have := ((rows.rows.syn_una_iss_sync slot row place) four).2 (UScalar.eq_of_val_eq same.symm)
    rcases open_ with h | h <;> simp [h] at this
  have acked := TcpLayerTopDataGeneralEnvTrace.acked_of_slot rows.rows reads place
    (by rcases open_ with h | h <;> simp [h]) last matched
    (Nat.lt_of_lt_of_le past (Nat.le_trans (wf.connected four).una_le_next (wf.connected four).next_le_max))
  have sent := (matched.send_buf_bytes four).1
  rw [fin] at sent
  have sent : written (entries inc.log) =
    textStart row - (row.send.iss.val + 1) - 0 + row.send_buffer.len.val := sent
  rw [acked, sent]
  unfold textStart
  omega

end Named

/-- `readable` of a name no row holds: nothing. -/
theorem readable_not_held {who : TcpName} (laws : TcpStorageLaws mem)
    (free : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows who.row = ok (some row) →
      ¬ TcpEffect.ownsName row who.generation) :
    ∃ first second, stream.Tcp.readable mem s who = ok (first, second) ∧ first.val = [] ∧ second.val = [] := by
  obtain ⟨found, _, read, _⟩ := laws.rows.1 s.rows who.row
  refine ⟨_, _, (TcpEffect.readable_effect mem s who _).mpr (.missing (named :=
    (TcpEffect.named_effect mem s who none).mpr ?_)), rfl, rfl⟩
  cases found with
  | none => exact .missing (lookup := read)
  | some row => exact .stale (lookup := read) (expired := free row read)

/-- `readable` of the name of a held connection: the octets ready, in order from the first that RECEIVE
has not given, each as the peer sent it (RFC 9293 3.10.3), CLOSED or not. -/
theorem readable_held {who : TcpName}
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (place : SlotSome mem s who.row row) (last : (cs (tcpNameId who)).getLast? = some inc)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (named : tcpNameId who ∈ names (toHostLog l)) (numbered : who.generation ≠ 0#u64)
    (owned : TcpEffect.ownsName row who.generation) (kept : (entries inc.log).any Entry.discards = false) :
    ∃ first second, stream.Tcp.readable mem s who = ok (first, second) ∧
      (first.val ++ second.val).length = readyIn inc ∧
      ∀ i < (first.val ++ second.val).length,
        ((receivedStream (entries inc.log)).length + i, (tcpOcts (first.val ++ second.val)).getD i 0) ∈
          acceptedBytes inc.agreed inc.proto := by
  have wf := (rows.rows.slot_wf who.row row place).recv_wf (LetGo.not_of_held owned.2)
  have same : slotRecordId who.row row = tcpNameId who := by unfold slotRecordId; rw [owned.1]
  obtain ⟨size, bytes⟩ := unread_of_held rows place (same ▸ last) reads (same ▸ named)
    (owned.1 ▸ numbered) owned.2 kept
  obtain ⟨first, second, run, -, found⟩ := TcpLayerTopDataRecv.tcp_readable_spec mem laws s who
    fun other there _ => by
      obtain rfl : other = row := Option.some.inj (Library.ok_inj (there.symm.trans (row_read place)))
      exact wf
  have octets := (found row (row_read place)).1 owned
  have length := TcpLayerTopDataRing.ringBytes_length (bufLaw laws) row.recv_buffer wf
  refine ⟨first, second, run, ?_, ?_⟩ <;> rw [octets, length]
  · exact size
  · intro i lt
    rw [(TcpLayerTopDataUserHelpers.ringByteAt_eq_of_ringBytes_getElem? _ _ wf lt).2]
    exact bytes i lt

/-- `row_syn_acknowledged` answers at every place: the storage reads a row there or none. -/
theorem row_syn_acknowledged_returns (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (slot : Usize) :
    ∃ said, stream.Tcp.row_syn_acknowledged mem s slot = ok said := by
  obtain ⟨found, _, read, -⟩ := laws.rows.1 s.rows slot
  cases found with
  | none => exact ⟨_, (row_reads_none read).2.2.2.2.2.2⟩
  | some row => exact ⟨_, row_syn_acknowledged_some read⟩

end TcpTop

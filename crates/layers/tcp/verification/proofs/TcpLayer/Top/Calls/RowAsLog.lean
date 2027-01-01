import LayerTcpAcceptance.SettledGone
import LayerTcpAcceptance.StatusSaysProof
import TcpLayer.Lemmas.RowAsLog.OpenRow
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Calls.Status
import TcpLayer.Top.Join.ListenEmpty

/-! # An open row reads as its log reads

`open_row_reads`: in every reading of the log, the connection log that a name has now is the one its row
shows (`RowReads`): the state (RFC 9293 3.3.2), the octets SEND queued (3.10.2), the octets RECEIVE may give
(3.10.3), the two FINs (3.10.4, 3.10.7.4) and both ends (3.9.1.1).

It takes `ListensEmpty`, the host invariant that every row in LISTEN has nothing queued. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerRowAsLog
open TcpLayerTopHandshakeArriveDispatch
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

/-- The state of the row is the state of the connection log (RFC 9293 3.3.2): how far the handshake is, which
side closed first, whether our FIN is sent and acknowledged and whether the peer's was taken. An active OPEN is in
SYN-SENT from the call on, before its SYN goes. -/
def StateReads {B E : Type} (row : conn.Conn B E) (a : Agreed) (log : List (Ev Msg)) : Prop :=
  let p := proj (entries log)
  match row.incarnation.state with
  | .Closed => False
  | .Listen => phase a p = .start ∧ listens log = true
  | .SynSent =>
    if row.send.iss.val < row.send.max.val then phase a p = .synSent
    else phase a p = .start ∧ listens log = false ∧ activeOpen log = true
  | .SynReceived => phase a p = .synReceived
  | .Established => phase a p = .synchronized ∧ activeClose a p = false ∧ (peerFinSeq a p).isSome = false
  | .FinWait1 => phase a p = .synchronized ∧ activeClose a p = true ∧ ourFinAcked a p = false ∧
      (peerFinSeq a p).isSome = false
  | .FinWait2 => phase a p = .synchronized ∧ activeClose a p = true ∧ ourFinAcked a p = true ∧
      (peerFinSeq a p).isSome = false
  | .Closing => phase a p = .synchronized ∧ activeClose a p = true ∧ ourFinAcked a p = false ∧
      (peerFinSeq a p).isSome = true
  | .TimeWait => phase a p = .synchronized ∧ activeClose a p = true ∧ ourFinAcked a p = true ∧
      (peerFinSeq a p).isSome = true
  | .CloseWait => phase a p = .synchronized ∧ activeClose a p = false ∧ (peerFinSeq a p).isSome = true ∧
      (ourFinSeq p).isSome = false
  | .LastAck => phase a p = .synchronized ∧ activeClose a p = false ∧ (peerFinSeq a p).isSome = true ∧
      (ourFinSeq p).isSome = true

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The open row `row` against the connection `c` and its log. `awaited` is what the name's last passive OPEN
awaits. -/
structure RowReads (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) (c : Inc Msg) (log : List (Ev Msg))
    (awaited : Option (Lookup.Awaits AddressesRoutes.Address)) : Prop where
  goes_on : ended (proj (entries log)) = false
  state : StateReads row c.agreed log
  /-- The octets given to SEND are those queued and those acknowledged. `ackedStreamOffset` counts our FIN too,
  once it is acknowledged. -/
  queued : row.send_buffer.len.val + ackedStreamOffset c.agreed (proj (entries log)) =
    written (entries log) + (if ourFinAcked c.agreed (proj (entries log)) then 1 else 0)
  /-- As many octets are unread as RCV.NXT passed and RECEIVE has not given. -/
  unread : (receivedStream (entries log)).length + row.recv_buffer.len.val =
    rcvdData c.agreed (proj (entries log))
  /-- They are the peer's, in order, from the first that RECEIVE has not given. A row that is let go need not have
  them any more. -/
  octets : ¬ LetGo row → (peerOctets c.agreed (proj (entries log))).drop (receivedStream (entries log)).length =
    (tcpOcts (TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer)).map some
  /-- The peer's FIN was taken. -/
  peerFin : row.recv.fin = (peerFinSeq c.agreed (proj (entries log))).isSome
  /-- The user called CLOSE. -/
  closed : row.send.fin ≠ .None ↔ (entries log).any Entry.closeCall = true
  ends : match row.incarnation.state with
    | .Listen => awaited = some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
    | _ => ∀ here there, addresses_of row.ends.network = ok (here, there) →
      c.pair = ⟨⟨tcpToAddr here, .ofNat row.ends.local_port.val⟩, ⟨tcpToAddr there, .ofNat row.ends.remote_port.val⟩⟩

variable {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv}
  {h : List LayerEvSettle} {nm : TcpName} {row : conn.Conn Bf Rn}

/-- The state of an open row, in a reading that has the events of the invariant's. -/
private theorem state_reads {inc d : Inc Msg} {nm : Nat} {l : List (CallsEv Msg)}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (open_ : row.incarnation.state ≠ .Closed) (proto : Uniq.ProtoRel inc.proto d.proto)
    (told : row.incarnation.state ≠ .Listen →
      stateTold row.incarnation.state = some (connState d.agreed (entries d.log)))
    (listening : row.incarnation.state = .Listen → Uniq.inListen d = true)
    (holds : row.incarnation.state ≠ .Listen → Uniq.tcbsOf d = [endsToPair row.ends]) :
    StateReads row d.agreed d.log := by
  have stage : phase d.agreed (proj (entries d.log)) = rowPhase row :=
    (Uniq.phase_eq _ _ proto).symm.trans matched.phase_eq
  have going : ended d.proto = false := (Uniq.ended_protoRel proto).symm.trans matched.not_ended
  have synced := synchronized_cases (a := d.agreed) (tr := entries d.log)
  unfold rowPhase at stage
  change _ = (match row.incarnation.state with
    | .Closed | .Listen => _ | .SynSent => _ | .SynReceived => _ | _ => _) at stage
  unfold StateReads
  cases state : row.incarnation.state <;> rw [state] at stage told <;> dsimp only at stage ⊢
  case Closed => exact open_ state
  case Listen =>
    have listens_ := listening state
    unfold Uniq.inListen at listens_
    simp only [Bool.and_eq_true] at listens_
    exact ⟨stage, listens_.2⟩
  case SynSent =>
    split at stage
    · next sent => rw [ite_eq_left sent]; exact stage
    · next unsent =>
      rw [ite_eq_right unsent]
      have tcb := holds (by rw [state]; exact nofun)
      unfold Uniq.tcbsOf at tcb
      change (if ended d.proto then _ else if phase d.agreed (proj (entries d.log)) == .start then _ else _) = _ at tcb
      rw [going, stage] at tcb
      refine ⟨stage, ?_⟩
      cases one : listens d.log <;> cases two : activeOpen d.log <;> simp [one, two] at tcb ⊢
  case SynReceived => exact stage
  all_goals
    have cases_ := synced stage
    rw [← Option.some.inj (told nofun)] at cases_
    exact ⟨stage, cases_⟩

/-- An open row, in every reading of the log, is what the log says now of the connection of its name. The row is
released exactly when the application released the name; while it is not, the log does not give the name up. -/
theorem open_row_reads (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (empty : ListensEmpty mem s)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed) :
    let events := toHostLog (project l)
    (row.orphaned = true ↔ ∃ x ∈ subLog (tcpNameId nm) events, ∃ t, x.ev = .entry (.user t .release)) ∧
    (row.orphaned = false → ¬ RecordGivenUp (subLog (tcpNameId nm) events)) ∧
    ∀ cs, HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig events cs
        (tcpCookieTags cookieKey) →
      ∃ c log, current (cs (tcpNameId nm)) (subLog (tcpNameId nm) events).length = some (c, log) ∧
        RowReads laws row c log (awaitsAt (tcpNameId nm) events) := by
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  obtain ⟨inc, active, positive⟩ := active_of_open rows.rows slot open_
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [named]
  have ours := names.rows nm.row row slot
  have matched := active.2.2.2
  have inNames := active.in_names
  have kept := ours.kept
  rw [is] at kept inNames
  refine ⟨is ▸ ours.released, fun owned gone => open_ (kept ?_ owned gone).1, fun ds reads => ?_⟩
  · intro zero
    rw [zero] at positive
    exact absurd positive (by decide)
  obtain ⟨d, lastLog_, same, sends, given, closes, proto⟩ :=
    active_every_reading base.toRel own rows.rows reads active
  have record := reads.1 _ inNames
  have first := own.1 _ inNames
  have said := (row_says_own base own rows active).other same sends given closes proto
  have going : ended d.proto = false := (Uniq.ended_protoRel proto).symm.trans matched.not_ended
  have holds := recordAt_same_reading base.toRel own rows.rows reads inNames
  rw [is] at lastLog_
  have inside : d ∈ ds (tcpNameId nm) := (List.mem_filter.mp (List.mem_of_getLast? lastLog_)).1
  obtain ⟨_, at_⟩ := List.mem_iff_getElem?.mp inside
  have last := Uniq.getLast_of_live record.2.1 at_ going
  have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
      ((ds (tcpNameId nm)).map fun z => z.own).flatten.length := by
    have := congrArg List.length record.2.2.2.2.2.1
    simpa using this
  have four (past : row.incarnation.state ≠ .Listen) : HasFourTuple row.state := by
    change HasFourTuple row.incarnation.state
    cases state : row.incarnation.state <;> trivial
  have octets := unread_octets own rows.rows active
  obtain ⟨_, _, _, trace⟩ := first.2.2.2.2.2.2.2.2 inc (is ▸ List.mem_of_getLast? active.2.2.1)
  obtain ⟨_, _, _, traceD⟩ := record.2.2.2.2.2.2.2.2 d inside
  have stream := peerOctets_protoRel trace.valid_trace traceD.valid_trace proto
    (rows.rows.all_syns_ws _ inNames inc (is ▸ List.mem_of_getLast? active.2.2.1))
  have tcbs (past : row.incarnation.state ≠ .Listen) : Uniq.tcbsOf d = [endsToPair row.ends] := by
    rw [← Uniq.recordAt_tcbs record last, holds, ← is, recordAt_tcb own rows.rows slot (four past)]
  have awaited (listens_ : row.incarnation.state = .Listen) :
      (if Uniq.inListen d then (awaitsAt (tcpNameId nm) (toHostLog (project l))).toList else []) =
        [⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩] := by
    rw [← Uniq.recordAt_listening record last, holds, ← is, recordAt_listen own rows.rows slot listens_]
  refine ⟨d, d.log, length ▸ Uniq.current_last _ _ last, going, ?_, ?_, ?_, ?_, said.peerFin.symm, said.closed.symm, ?_⟩
  · refine state_reads matched open_ proto (fun past => ?_) (fun listens_ => ?_) tcbs
    · rw [← connState_same proto same]
      exact connState_of_slot base own rows active (four past)
    · by_contra no
      have := awaited listens_
      rw [ite_eq_right no] at this
      cases this
  · have queue (past : row.incarnation.state ≠ .Listen) := queued_and_acked own rows.rows active (four past)
    have wrote : written (entries inc.log) = written (entries d.log) := congrArg List.length sends
    have finAcked : ourFinAcked inc.agreed inc.proto = ourFinAcked d.agreed d.proto :=
      Uniq.ourFinAcked_protoRel _ _ proto
    rw [wrote, finAcked, same.acked] at queue
    rw [show (if ourFinAcked d.agreed (proj (entries d.log)) then 1 else 0) = (ourFinAcked d.agreed d.proto).toNat by
      change (if ourFinAcked d.agreed d.proto then 1 else 0) = _
      cases ourFinAcked d.agreed d.proto <;> rfl]
    by_cases listens_ : row.incarnation.state = .Listen
    · have empty := empty nm.row row slot listens_
      have none_ := listen_unacked active listens_
      have quiet : inc.proto = [] := (matched.listen_sync listens_).2.2.1
      unfold unacked at none_
      change _ - ackedStreamOffset inc.agreed inc.proto = 0 at none_
      rw [quiet, wrote] at none_
      have acked : ackedStreamOffset d.agreed d.proto = 0 := by rw [← same.acked, quiet]; rfl
      have noFin : ourFinAcked d.agreed d.proto = false := by rw [← finAcked, quiet]; rfl
      change _ + ackedStreamOffset d.agreed d.proto = _
      rw [empty, acked, noFin]
      exact none_.symm
    · exact queue listens_
  · have count := (TcpLayerTopCloseRowEnd.unread_of_slot own rows.rows slot open_
      (List.mem_of_getLast? active.2.2.1) matched).1
    rw [same.received, given] at count
    exact count.symm
  · intro held
    rw [← given]
    exact (congrArg (List.drop _) stream).symm.trans (octets held)
  · split
    · next listens_ => exact is ▸ (matched.listen_sync listens_).2.2.2.1
    · next past =>
      intro here there made
      have one := tcbs past
      rw [show endsToPair row.ends = ⟨⟨tcpToAddr here, _⟩, ⟨tcpToAddr there, _⟩⟩ from
        (addresses_of_pair made).trans (by cases here <;> cases there <;> rfl)] at one
      unfold Uniq.tcbsOf at one
      rw [going] at one
      simp only [Bool.false_eq_true, ite_false] at one
      split at one
      · split at one
        · cases one
        · split at one
          · exact (List.cons.inj one).1
          · cases one
      · exact (List.cons.inj one).1

end TcpTop

import TcpLayer.Lemmas.RowAsLog.OpenRow
import TcpLayer.Top.Calls.RowAsLog
import TcpLayer.Top.Calls.RowStatusClosed
import TcpLayer.Top.Calls.TakesFirst

/-! # Core boundary predicates and log lemmas for TCP send and receive calls

Shared definitions (`RowOwnsName`, `RowSendSized`, `ConnectionLog`, `StillGoing`,
`pastListenLog`, `userEndedLog`, `takesDataLog`) and internal row-to-log lemmas used by `IoReadAnswers` and
`IoSendAnswers`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerRowAsLog
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- The row at `nm.row` currently holds the live or recently closed non-released connection `nm`
(whose generation is positive, as every OPEN assigns). -/
def RowOwnsName (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) : Prop :=
  nm.generation ≠ 0#u64 ∧
  ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) ∧
    row.generation = nm.generation ∧ row.orphaned = false

/-- The send buffer of the row at `slot` has the configured byte length (`RowFits.send`). -/
def RowSendSized (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot sendBytes : Usize) : Prop :=
  ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row) →
    ∀ b, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok b →
      b.length = sendBytes.val

/-- The RFC reading of the host log gives the connection `nm` a current log satisfying `P`, with
the first-option values taken from any peer SYN. -/
def ConnectionLog (config : memory.Config) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (l : List TcpSettleEv) (nm : TcpName)
    (P : Inc Msg → List (Ev Msg) → Prop) : Prop :=
  ∃ cs c log,
    let whole := toHostLog (project l)
    tcpNameId nm ∈ HostForm.names whole ∧
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig whole cs
      (tcpCookieTags cookieKey) ∧
    current (cs (tcpNameId nm)) (subLog (tcpNameId nm) whole).length = some (c, log) ∧
    (∀ syn rest, peerSyns (proj (entries log)) = syn :: rest →
      (syn.mssValues ≠ [] → c.agreed.sendMss = flooredMss (syn.mssValues.headD 0)) ∧
      (syn.wsValues ≠ [] → c.agreed.sndShift = effectiveShift (syn.wsValues.headD 0))) ∧
    P c log

/-- In every reading of the log the connection `nm` is not over. -/
def StillGoing (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (l : List TcpSettleEv) (nm : TcpName) : Prop :=
  ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (project l)) cs
      (tcpCookieTags cookieKey) →
    ∀ c log, current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log) →
      ended (proj (entries log)) = false

/-- The connection is past LISTEN: either the peer's SYN arrived or the user issued an active OPEN. -/
def pastListenLog (log : List (Ev Msg)) : Bool :=
  (peerSyn (proj (entries log))).isSome || (entries log).any fun
    | .user _ (.openActive _ _ _) => true
    | _ => false

/-- The user called CLOSE, ABORT, or RELEASE on the connection. -/
def userEndedLog (log : List (Ev Msg)) : Bool :=
  (entries log).any fun
    | .user _ .close | .user _ .abort | .user _ .release => true
    | _ => false

/-- The connection takes data from its user: past LISTEN, not ended, and not ended by the user. -/
def takesDataLog (log : List (Ev Msg)) : Prop :=
  pastListenLog log = true ∧ ended (proj (entries log)) = false ∧ userEndedLog log = false

section CoreFacts

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- Every send buffer has the configured byte length. -/
theorem rowSendSized (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (slot : Usize) :
    RowSendSized mem s slot config.send_bytes := fun row read _ ran => by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  obtain rfl := Library.ok_inj (((bufLaw laws).as_ref row.send_buffer.storage).symm.trans ran)
  exact (rows.rows.slot_wf slot row
    (slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read)).send_storage

theorem open_row_core (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed) :
    let events := toHostLog (project l)
    tcpNameId nm ∈ HostForm.names events ∧
    (row.orphaned = true ↔ ∃ x ∈ subLog (tcpNameId nm) events, ∃ t, x.ev = .entry (.user t .release)) ∧
    ∀ ds, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig events ds
        (tcpCookieTags cookieKey) →
      ∃ c log, current (ds (tcpNameId nm)) (subLog (tcpNameId nm) events).length = some (c, log) ∧
        ended (proj (entries log)) = false ∧
        StateReads row c.agreed log ∧
        row.recv.fin = (peerFinSeq c.agreed (proj (entries log))).isSome ∧
        (row.send.fin ≠ .None ↔ (entries log).any Entry.closeCall = true) ∧
        (row.incarnation.state ≠ .Listen →
          row.send_buffer.len.val + ackedStreamOffset c.agreed (proj (entries log)) =
            written (entries log) + (if ourFinAcked c.agreed (proj (entries log)) then 1 else 0)) ∧
        (row.orphaned = false → ∀ t, .user t .abort ∉ entries log ∧ .user t .release ∉ entries log) := by
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot open_
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [named]
  have inNames : tcpNameId nm ∈ HostForm.names (toHostLog (project l)) := is ▸ active.in_names
  have released := is ▸ (names.rows nm.row row slot).released
  refine ⟨inNames, released, fun ds reads => ?_⟩
  obtain ⟨d, lastLog_, same, sends, given, closes, proto⟩ :=
    active_every_reading base.toRel own rows.rows reads active
  have record := reads.1 _ inNames
  have said := (row_says_own base own rows active).other same sends given closes proto
  have going : ended d.proto = false := (Uniq.ended_protoRel proto).symm.trans active.2.2.2.not_ended
  have holds := recordAt_same_reading base.toRel own rows.rows reads inNames
  rw [is] at lastLog_
  have inside : d ∈ ds (tcpNameId nm) := (List.mem_filter.mp (List.mem_of_getLast? lastLog_)).1
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp inside
  have last := Uniq.getLast_of_live record.2.1 at_ going
  have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
      ((ds (tcpNameId nm)).map fun z => z.own).flatten.length := by
    simpa using congrArg List.length record.2.2.2.2.2.1
  have four (past : row.incarnation.state ≠ .Listen) : HasFourTuple row.state := by
    change HasFourTuple row.incarnation.state
    cases state : row.incarnation.state <;> trivial
  have tcbs (past : row.incarnation.state ≠ .Listen) : Uniq.tcbsOf d = [endsToPair row.ends] := by
    rw [← Uniq.recordAt_tcbs record last, holds, ← is, recordAt_tcb own rows.rows slot (four past)]
  have awaited (listens_ : row.incarnation.state = .Listen) :
      (if Uniq.inListen d then (awaitsAt (tcpNameId nm) (toHostLog (project l))).toList else []) =
        [⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩] := by
    rw [← Uniq.recordAt_listening record last, holds, ← is, recordAt_listen own rows.rows slot listens_]
  have stateOk : StateReads row d.agreed d.log := by
    have stage : phase d.agreed (proj (entries d.log)) = rowPhase row :=
      (Uniq.phase_eq _ _ proto).symm.trans active.2.2.2.phase_eq
    have synced := synchronized_cases (a := d.agreed) (tr := entries d.log)
    unfold rowPhase at stage
    change _ = (match row.incarnation.state with
      | .Closed | .Listen => _ | .SynSent => _ | .SynReceived => _ | _ => _) at stage
    unfold StateReads
    cases st : row.incarnation.state <;> rw [st] at stage <;> dsimp only at stage ⊢
    case Closed => exact open_ st
    case Listen =>
      have inL : Uniq.inListen d = true := by
        by_contra no
        have := awaited st
        rw [ite_eq_right no] at this
        cases this
      unfold Uniq.inListen at inL
      exact ⟨stage, (Bool.and_eq_true _ _ |>.mp inL).2⟩
    case SynSent =>
      split at stage
      · next sent => rw [ite_eq_left sent]; exact stage
      · next unsent =>
        rw [ite_eq_right unsent]
        have tcb := tcbs (by rw [st]; exact nofun)
        unfold Uniq.tcbsOf at tcb
        change (if ended d.proto then _ else if phase d.agreed (proj (entries d.log)) == .start then _ else _) = _ at tcb
        rw [going, stage] at tcb
        refine ⟨stage, ?_⟩
        cases one : listens d.log <;> cases two : activeOpen d.log <;> simp [one, two] at tcb ⊢
    case SynReceived => exact stage
    all_goals
      have told : stateTold row.incarnation.state = some (connState d.agreed (entries d.log)) := by
        rw [← connState_same proto same]
        exact connState_of_slot base own rows active (four (by rw [st]; exact nofun))
      have cases_ := synced stage
      rw [st] at told
      rw [← Option.some.inj told] at cases_
      exact ⟨stage, cases_⟩
  refine ⟨d, d.log, length ▸ Uniq.current_last _ _ last, going, stateOk, said.peerFin.symm, said.closed.symm,
    fun past => ?_, fun owned t => ?_⟩
  · have queue := queued_and_acked own rows.rows active (four past)
    have wrote : written (entries inc.log) = written (entries d.log) := congrArg List.length sends
    have finAcked : ourFinAcked inc.agreed inc.proto = ourFinAcked d.agreed d.proto :=
      Uniq.ourFinAcked_protoRel _ _ proto
    rw [wrote, finAcked, same.acked] at queue
    rw [show (if ourFinAcked d.agreed (proj (entries d.log)) then 1 else 0) =
      (ourFinAcked d.agreed d.proto).toNat by
      change (if ourFinAcked d.agreed d.proto then 1 else 0) = _
      cases ourFinAcked d.agreed d.proto <;> rfl]
    exact queue
  · refine ⟨fun member => ?_, fun member => ?_⟩ <;> obtain ⟨x, told, is'⟩ := user_told record k d at_ member
    · exact no_abort_told own base.open_first active (is ▸ told) is'
    · exact nomatch owned.symm.trans (released.2 ⟨x, told, t, is'⟩)

/-- A connection whose row is not CLOSED is not over. -/
theorem open_row_going (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed) :
    StillGoing config key cookieKey deviceMtu l nm := fun cs reads c log now => by
  obtain ⟨_, _, now', going, -⟩ := (open_row_core rel read named open_).2.2 cs reads
  cases now'.symm.trans now
  exact going

theorem open_connectionLog (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed)
    {P : Inc Msg → List (Ev Msg) → Prop}
    (holds : ∀ cs c log,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project l)) cs (tcpCookieTags cookieKey) →
      current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log) →
      ended (proj (entries log)) = false → StateReads row c.agreed log →
      row.recv.fin = (peerFinSeq c.agreed (proj (entries log))).isSome →
      (row.send.fin ≠ .None ↔ (entries log).any Entry.closeCall = true) →
      (row.incarnation.state ≠ .Listen →
        row.send_buffer.len.val + ackedStreamOffset c.agreed (proj (entries log)) =
          written (entries log) + (if ourFinAcked c.agreed (proj (entries log)) then 1 else 0)) →
      (row.orphaned = false → ∀ t, .user t .abort ∉ entries log ∧ .user t .release ∉ entries log) →
      P c log) :
    ConnectionLog config key cookieKey deviceMtu l nm P := by
  obtain ⟨cs, reads, first⟩ := reading_takes_first rel (fun l => l.headD 0) (fun _ _ => rfl)
  obtain ⟨inNames, -, all⟩ := open_row_core rel read named open_
  obtain ⟨c, log, now, going, state, peerFin, closed, queued, noEnd⟩ := all cs reads
  exact ⟨cs, c, log, inNames, reads, now, first _ inNames c log now,
    holds cs c log reads now going state peerFin closed queued noEnd⟩

/-- A row with a number has its name in the log. -/
theorem row_named (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : TcpName}
    {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (same : row.generation = nm.generation) (numbered : nm.generation ≠ 0#u64) :
    tcpNameId nm ∈ HostForm.names (toHostLog (project l)) := by
  obtain ⟨-, _, base, names, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  have named := names.named (slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read)
    (same ▸ numbered)
  unfold slotRecordId at named
  rwa [same] at named

/-- A name of the log that no open row has: its connection ended. -/
theorem unheld_connectionLog (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : TcpName}
    (named : tcpNameId nm ∈ HostForm.names (toHostLog (project l)))
    (free : ∀ row, SlotSome mem s nm.row row → row.generation = nm.generation → row.incarnation.state = .Closed) :
    ConnectionLog config key cookieKey deviceMtu l nm fun _ log => ended (proj (entries log)) = true := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have record := own.1 _ named
  obtain ⟨c, last⟩ : ∃ c, (cs (tcpNameId nm)).getLast? = some c := by
    obtain ⟨⟨c, rest, is, -⟩, -⟩ := record
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  have length : (subLog (tcpNameId nm) (toHostLog (project l))).length =
      ((cs (tcpNameId nm)).map fun z => z.own).flatten.length := by
    simpa using congrArg List.length record.2.2.2.2.2.1
  have now := length ▸ Uniq.current_last _ _ last
  refine ⟨cs, c, c.log, named, own, now, takes_first own rows (fun l => l.headD 0) (fun _ _ => rfl) _ named c _ now, ?_⟩
  refine (rows.1.closed_inc_ended _ named c (List.mem_of_getLast? last) ?_).1
  rintro ⟨i, row, slot, live, same, -⟩
  obtain rfl := tcpNameId_inj same
  exact live (free row slot rfl)

/-- The connection of a CLOSED row ended. -/
theorem closed_connectionLog (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {nm : TcpName} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (numbered : nm.generation ≠ 0#u64)
    (closed : row.incarnation.state = .Closed) :
    ConnectionLog config key cookieKey deviceMtu l nm fun _ log => ended (proj (entries log)) = true :=
  unheld_connectionLog rel (row_named rel read named numbered) fun _ slot _ => by
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans slot.choose_spec.2.2))
    exact closed

theorem no_peerSyn_of_start {a : Agreed} {p : List Event} (start : phase a p = .start) :
    (peerSyn p).isSome = false := by
  unfold phase at start
  cases syn : (peerSyn p).isSome
  · rfl
  · rw [syn] at start; split at start <;> cases start

theorem peerSyn_of_synReceived {a : Agreed} {p : List Event} (sr : phase a p = .synReceived) :
    (peerSyn p).isSome = true := by
  unfold phase at sr
  cases syn : (peerSyn p).isSome
  · rw [syn] at sr; split at sr <;> cases sr
  · rfl

theorem peerSyn_of_synchronized {a : Agreed} {p : List Event} (sync : phase a p = .synchronized) :
    (peerSyn p).isSome = true := by
  unfold phase at sync
  cases syn : (peerSyn p).isSome
  · rw [syn] at sync; split at sync <;> cases sync
  · rfl

theorem activeCall_of_activeOpen {log : List (Ev Msg)} (active : activeOpen log = true) :
    (entries log).any (fun | .user _ (.openActive _ _ _) => true | _ => false) = true := by
  unfold activeOpen lastCall at active
  obtain ⟨e, listed, is⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? (eq_of_beq active))
  refine List.any_eq_true.mpr ⟨e, List.mem_reverse.mp listed, ?_⟩
  cases e with
  | user t c => cases c <;> first | rfl | cases is
  | _ => cases is

theorem pastListen_of_state {row : conn.Conn Bf Rn} {c : Inc Msg} {log : List (Ev Msg)}
    (state : StateReads row c.agreed log)
    (synActive : row.incarnation.state = .SynSent → phase c.agreed (proj (entries log)) = .synSent →
      (entries log).any (fun | .user _ (.openActive _ _ _) => true | _ => false) = true)
    (past : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived ∨
      row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait) :
    pastListenLog log = true := by
  unfold StateReads at state
  unfold pastListenLog
  rcases past with h | h | h | h <;> rw [h] at state <;> dsimp only at state
  · split at state
    · exact Bool.or_eq_true _ _ |>.mpr (.inr (synActive h state))
    · exact Bool.or_eq_true _ _ |>.mpr (.inr (activeCall_of_activeOpen state.2.2))
  · exact Bool.or_eq_true _ _ |>.mpr (.inl (peerSyn_of_synReceived state))
  · exact Bool.or_eq_true _ _ |>.mpr (.inl (peerSyn_of_synchronized state.1))
  · exact Bool.or_eq_true _ _ |>.mpr (.inl (peerSyn_of_synchronized state.1))

theorem userEnded_false_of_open {row : conn.Conn Bf Rn} {log : List (Ev Msg)}
    (fin : row.incarnation.send.fin = .None)
    (closed : row.send.fin ≠ .None ↔ (entries log).any Entry.closeCall = true)
    (noEnd : ∀ t, .user t .abort ∉ entries log ∧ .user t .release ∉ entries log) :
    userEndedLog log = false := by
  by_contra some_
  have any_ : userEndedLog log = true := Bool.eq_true_of_not_eq_false some_
  obtain ⟨e, mem, hit⟩ := List.any_eq_true.mp any_
  cases e with
  | user t call =>
    cases call with
    | close =>
      have : (entries log).any Entry.closeCall = true := List.any_eq_true.mpr ⟨_, mem, rfl⟩
      exact (closed.mpr this) fin
    | abort => exact (noEnd t).1 mem
    | release => exact (noEnd t).2 mem
    | _ => cases hit
  | _ => cases hit

theorem userEnded_true_of_close {log : List (Ev Msg)}
    (closed : (entries log).any Entry.closeCall = true) :
    userEndedLog log = true := by
  obtain ⟨e, mem, is⟩ := List.any_eq_true.mp closed
  refine List.any_eq_true.mpr ⟨e, mem, ?_⟩
  cases e with
  | user t call => cases call <;> first | rfl | cases is
  | _ => cases is

theorem row_wf_of_rel (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {slot : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row)) :
    RingWf (bufLaw laws) row.send_buffer ∧ RingWf (bufLaw laws) row.recv_buffer ∧
      config.send_bytes.val ≤ ((bufLaw laws).view row.send_buffer.storage).length := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  have sl := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have wf := rows.rows.slot_wf slot row sl
  exact ⟨wf.send_ring, wf.recv_ring, wf.send_storage⟩

end CoreFacts

end TcpTop

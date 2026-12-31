import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.RowAsLog.NotGivenUp
import TcpLayer.Top.Calls.RowAsLog
import TcpLayer.Top.Calls.RowReads

/-! # What the reads of a row say, against the log of its connection

* `open_row_state`: the state of an open row, by the functions RFC 9293 3.3.2's states are read with.
* `open_row_may_send`: the row may send exactly in ESTABLISHED and CLOSE-WAIT while the user has made no CLOSE, ABORT
  or RELEASE (3.10.2, 3.10.4, 3.10.5).
* `open_row_room`: its send buffer has room exactly while the octets given to SEND and not acknowledged are fewer
  than the buffer holds.

Each is for every reading of the log, of a row that has nothing queued in LISTEN (`ListensEmpty`). A CLOSED
row is in `RowStatusClosed`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerAcceptance TcpLayerRowAsLog
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

/-- The state of an open row by the functions of the protocol. In SYN-SENT the SYN went, or the user asked for the
connection and it did not go yet. -/
def StateIs (state : conn.State) (a : Agreed) (log : List (Ev Msg)) : Prop :=
  let p := proj (entries log)
  let asked := (entries log).any activeCall
  match state with
  | .Closed => False
  | .Listen => phase a p = .start ∧ (peerSyn p).isSome = false ∧ asked = false
  | .SynSent => phase a p = .synSent ∨ (phase a p = .start ∧ asked = true)
  | .SynReceived => phase a p = .synReceived
  | state => phase a p = .synchronized ∧
      timeWait a p = (state matches .TimeWait) ∧ closing a p = (state matches .Closing) ∧
      finWait2 a p = (state matches .FinWait2) ∧
      activeClose a p = (state matches .FinWait1 | .FinWait2 | .Closing | .TimeWait) ∧
      lastAck a p = (state matches .LastAck) ∧
      (peerFinSeq a p).isSome = (state matches .CloseWait | .LastAck | .Closing | .TimeWait)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv}
  {h : List LayerEvSettle} {nm : TcpName} {row : conn.Conn Bf Rn}
  {ds : Nat → List (Inc Msg)} {c : Inc Msg} {log : List (Ev Msg)}

/-- No SYN of the peer is in a log at its start. -/
theorem no_peerSyn {a : Agreed} {p : List Event} (start : phase a p = .start) : (peerSyn p).isSome = false := by
  unfold phase at start
  cases syn : (peerSyn p).isSome
  · rfl
  · rw [syn] at start
    split at start
    · cases start
    · cases start

/-- An active OPEN that was the last call is a call of the log. -/
theorem asked_of_active (active : activeOpen log = true) : (entries log).any activeCall = true := by
  unfold activeOpen lastCall at active
  obtain ⟨e, listed, is⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? (eq_of_beq active))
  refine List.any_eq_true.mpr ⟨e, List.mem_reverse.mp listed, ?_⟩
  cases e with
  | user t c => cases c <;> first | rfl | cases is
  | _ => cases is

/-- The state of an open row, in every reading of the log. -/
theorem open_row_state (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (empty : ListensEmpty mem s)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed)
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) ds (tcpCookieTags cookieKey))
    (now : current (ds (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log)) :
    ended (proj (entries log)) = false ∧ StateIs row.incarnation.state c.agreed log := by
  obtain ⟨-, -, all⟩ := open_row_reads rel empty read named open_
  obtain ⟨c', log', now', said⟩ := all ds reads
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [named]
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot open_
  have inNames := is ▸ active.in_names
  refine ⟨said.goes_on, ?_⟩
  have state := said.state
  unfold StateReads at state
  unfold StateIs
  cases at_ : row.incarnation.state <;> rw [at_] at state <;> dsimp only at state ⊢
  case Listen =>
    obtain ⟨inside, rfl⟩ := current_is_last (reads.1 _ inNames) now
    obtain ⟨net, -, -, ok⟩ := (reads.1 _ inNames).2.2.2.2.2.2.2.2 c inside
    exact ⟨state.1, no_peerSyn state.1, no_active_open ok.user_calls_state said.goes_on state.2⟩
  case SynSent =>
    split at state
    · exact .inl state
    · exact .inr ⟨state.1, asked_of_active state.2.2⟩
  case SynReceived => exact state
  all_goals
    unfold timeWait closing finWait2 lastAck
    simp_all

/-- A row that is open and not released may send exactly while its user has not ended the connection. -/
theorem open_row_may_send (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (empty : ListensEmpty mem s)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) (open_ : row.incarnation.state ≠ .Closed)
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) ds (tcpCookieTags cookieKey))
    (now : current (ds (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log)) :
    ∃ may, stream.Tcp.row_may_send mem s nm.row = ok may ∧
      (may = true ↔ (row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait) ∧
        ∀ t, .user t .close ∉ entries log ∧ .user t .abort ∉ entries log ∧ .user t .release ∉ entries log) := by
  obtain ⟨released, -, all⟩ := open_row_reads rel empty read owned.1 open_
  obtain ⟨c', log', now', said⟩ := all ds reads
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
  refine ⟨_, row_may_send_some read, ?_⟩
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [owned.1]
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot open_
  have record := reads.1 _ (is ▸ active.in_names)
  obtain ⟨inside, rfl⟩ := current_is_last record now
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp inside
  have none_ (t : Nat) : .user t .abort ∉ entries c.log ∧ .user t .release ∉ entries c.log := by
    refine ⟨fun member => ?_, fun member => ?_⟩ <;> obtain ⟨x, told, is'⟩ := user_told record k c at_ member
    · exact no_abort_told own base.opened active (is ▸ told) is'
    · exact nomatch owned.2.symm.trans (released.2 ⟨x, told, t, is'⟩)
  have closed : row.incarnation.send.fin = .None ↔ ∀ t, .user t .close ∉ entries c.log := by
    rw [← not_iff_not]
    refine said.closed.trans ⟨fun called no => ?_, fun some_ => ?_⟩
    · obtain ⟨e, member, isClose⟩ := List.any_eq_true.mp called
      cases e with
      | user t call => cases call <;> first | exact no t member | cases isClose
      | _ => cases isClose
    · obtain ⟨t, member⟩ := not_forall.mp some_
      exact List.any_eq_true.mpr ⟨_, not_not.mp member, rfl⟩
  have same : (∀ t, .user t .close ∉ entries c.log ∧ .user t .abort ∉ entries c.log ∧
      .user t .release ∉ entries c.log) ↔ row.incarnation.send.fin = .None :=
    ⟨fun all => closed.mpr fun t => (all t).1, fun fin t => ⟨closed.mp fin t, none_ t⟩⟩
  rw [same]
  cases row.incarnation.state <;> cases row.incarnation.send.fin <;> simp [sendsIn]

/-- The free octets of an open row's send buffer, while it may send: none exactly when the octets given to SEND and
not acknowledged fill the buffer. -/
theorem open_row_room (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (empty : ListensEmpty mem s)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (named : row.generation = nm.generation)
    (may : stream.Tcp.row_may_send mem s nm.row = ok true)
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) ds (tcpCookieTags cookieKey))
    (now : current (ds (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log)) :
    ∃ can, stream.Tcp.row_can_send mem s nm.row = ok can ∧
      (can = false ↔ TcpLayerAnswers.sendSize laws row + ackedStreamOffset c.agreed (proj (entries log)) ≤
        written (entries log)) := by
  have may' := Library.ok_inj ((row_may_send_some read).symm.trans may)
  have open_ : row.incarnation.state ≠ .Closed := fun closed => by
    rw [closed] at may'
    cases may'
  obtain ⟨-, -, all⟩ := open_row_reads rel empty read named open_
  obtain ⟨c', log', now', said⟩ := all ds reads
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (now.symm.trans now'))
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have ring := (rows.rows.slot_wf nm.row row slot).send_ring
  obtain ⟨room, free, size⟩ := TcpLayerTopDataRing.ring_room_spec (bufLaw laws) row.send_buffer ring
  refine ⟨_, row_can_send_some read free, ?_⟩
  have notAcked : ourFinAcked c.agreed (proj (entries log)) = false := by
    have state := said.state
    unfold StateReads at state
    have none_ : ourFinSeq (proj (entries log)) = none := by
      cases at_ : row.incarnation.state <;> rw [at_] at state may' <;> try cases may'
      case CloseWait => exact Option.not_isSome_iff_eq_none.mp (by rw [state.2.2.2]; nofun)
      case Established =>
        by_contra some_
        obtain ⟨_, fin⟩ := Option.ne_none_iff_exists'.mp some_
        have active := TcpLayerTopCloseArriveRfc.activeClose_of_ourFinSeq_some_peerFinSeq_none c.agreed _
          fin (Option.not_isSome_iff_eq_none.mp (by rw [state.2.2]; nofun))
        exact nomatch active.symm.trans state.2.1
    unfold ourFinAcked
    rw [none_]
  have queued := said.queued
  rw [notAcked] at queued
  have fits : row.send_buffer.len.val ≤ ((bufLaw laws).view row.send_buffer.storage).length := ring.2.1
  rw [may', Bool.true_and, decide_eq_false_iff_not]
  unfold TcpLayerAnswers.sendSize
  simp only [Bool.false_eq_true, ite_false] at queued
  omega

end TcpTop

import LayerTcpAcceptance.NameHeldRow
import LayerTcpAcceptance.RowSays
import LayerTcpAcceptance.StackCalls
import LayerTcpAcceptance.SendBuffers

/-! # What the reads by place say is what the log says

The `places` clause of `ReadsOk`. A place without a row, or whose row no OPEN named since it was made or
settled, says nothing. A row with a name has the latest name its place gave, and says what the last log of
that name says (`RowSays`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop
open TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpLayerAcceptance

/-! ## A name the host gave has a log -/

theorem lastLog_of_given {l : List TcpSettleEv} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {M Bf Rn Rw Ow : Type} {c : TcpInit M Bf Rn Rw Ow} (reads : Reads c l cs) (given : NameGiven l nm) :
    ∃ last, lastLog (cs nm) = some last := by
  have named := mem_names_of_nameGiven given
  obtain ⟨x, inside, -⟩ := given
  have own := (reads.1 nm named).2.2.2.2.2.1
  have there : x.ev ∈ ((cs nm).map fun c => c.own).flatten := own ▸ List.mem_map_of_mem inside
  obtain ⟨_, part, some_⟩ := List.mem_flatten.mp there
  obtain ⟨inc, member, rfl⟩ := List.mem_map.mp part
  have kept : inc ∈ (cs nm).filter fun c => !c.log.isEmpty := by
    refine List.mem_filter.mpr ⟨member, ?_⟩
    have : inc.log ≠ [] := List.ne_nil_of_mem (List.mem_append_right inc.carried some_)
    simpa using this
  exact ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_mem kept)⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-! ## The reads of a row -/

section Row

variable {s : Tcp M Bf Rn Rw Ow} {slot : Usize} {row : conn.Conn Bf Rn}

/-- The reads of a place, together. -/
theorem places_of {state unread ready send recv can acked}
    (isState : stream.Tcp.row_state mem s slot = ok state)
    (isUnread : stream.Tcp.row_unread mem s slot = ok unread)
    (isReady : stream.Tcp.row_ready mem s slot = ok ready)
    (isSend : stream.Tcp.row_may_send mem s slot = ok send)
    (isRecv : stream.Tcp.row_may_recv mem s slot = ok recv)
    (isCan : stream.Tcp.row_can_send mem s slot = ok can)
    (isAcked : stream.Tcp.row_syn_acknowledged mem s slot = ok acked) :
    (stackFns mem).places s slot =
      ok { state, unread, ready, maySend := send, mayRecv := recv, canSend := can, synAcknowledged := acked } := by
  simp only [stackFns, isState, isUnread, isReady, isSend, isRecv, isCan, isAcked, Std.bind_ok]

theorem places_nothing (nothing : SaysNothing mem s slot) :
    ∃ r, (stackFns mem).places s slot = ok r ∧ r.Nothing :=
  let ⟨a, b, c, d, e, f, g⟩ := nothing
  ⟨_, places_of a b c d e f g, rfl⟩

/-- The reads of a row, and what they say of a log that says what the row does. -/
theorem places_row (present : SlotSome mem s slot row) (ring : RingWf (bufLaw laws) row.send_buffer) :
    ∃ r, (stackFns mem).places s slot = ok r ∧ stateTold row.state = r.state ∧
      ∀ (a : Agreed) (tr : List (Entry Msg)) (stands : Stands),
        stateTold row.state = stateNow a tr stands → row.recv_buffer.len.val = ready a tr →
        (row.state ≠ .Listen → row.state ≠ .Closed → row.send_buffer.len.val = unacked a tr) →
        (row.state ≠ .Closed → (tr.any Entry.closeCall = true ↔ row.send.fin ≠ .None)) →
        (HasFourTuple row.state → established a (proj tr) = decide (row.send.iss.val < row.send.una.val)) →
        r.Say (TcpLayerAnswers.sendSize laws row) a tr stands := by
  have read := present.choose_spec.2.2
  obtain ⟨room, free, total⟩ := TcpLayerTopDataRing.ring_room_spec _ _ ring
  refine ⟨_, places_of (row_state_some read) (row_unread_some read) (row_ready_some read)
    (row_may_send_some read) (row_may_recv_some read) (row_can_send_some read free)
    (row_syn_acknowledged_some read), rfl,
    fun a tr stands is unread queued closed acknowledged => ?_⟩
  change row.incarnation.state ≠ _ → row.incarnation.state ≠ _ → _ at queued
  change row.incarnation.state ≠ _ → (_ ↔ row.incarnation.send.fin ≠ _) at closed
  change stateTold row.incarnation.state = _ at is
  have sends : sendsIn row.incarnation.state row.incarnation.send.fin = true ↔ MaySend a tr stands := by
    unfold MaySend
    rw [← is]
    cases at_ : row.incarnation.state <;> simp only [sendsIn, stateTold]
    case Established | CloseWait =>
      have shut := closed (by rw [at_]; exact nofun)
      cases fin : row.incarnation.send.fin <;> simp_all
    all_goals simp
  change HasFourTuple row.incarnation.state →
    _ = decide (row.incarnation.send.iss.val < row.incarnation.send.una.val) at acknowledged
  refine ⟨is, unread, by rw [← unread, decide_eq_true_iff], sends, ?_, ?_, ?_⟩
  · unfold MayReceive
    rw [← is, ← unread]
    cases row.incarnation.state <;> simp [receivesIn, stateTold]
  · rw [Bool.and_eq_true, sends, decide_eq_true_iff]
    refine and_congr_right fun may => ?_
    have open_ : row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .Closed := by
      have may := may.1
      rw [← is] at may
      constructor <;> intro at_ <;> rw [at_] at may <;> simp [stateTold] at may
    rw [← queued open_.1 open_.2]
    unfold TcpLayerAnswers.sendSize
    omega
  · have connected : hasSyn row.incarnation.state = true ↔ stands = .connected := by
      have other := connState_ne_listen a tr
      cases stands <;> cases at_ : row.incarnation.state <;>
        simp_all [hasSyn, stateNow, stateTold]
    rw [Bool.and_eq_true, connected, decide_eq_true_iff]
    refine and_congr_right fun on => ?_
    have four : HasFourTuple row.incarnation.state := by
      have has := connected.mpr on
      cases at_ : row.incarnation.state <;> first | trivial | simp [at_, hasSyn] at has
    rw [acknowledged four, decide_eq_true_iff]

end Row

/-! ## The clause -/

variable {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- Nothing stands for a name that no row, or a CLOSED one, has. -/
theorem stands_of_no_row (rel : TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h) {nm : Nat}
    {cs : Nat → List (Inc Msg)} (reads : Reads c l cs) (given : NameGiven l nm)
    (none_ : ∀ i row, SlotSome mem s i row → slotRecordId i row = nm → row.state = .Closed) :
    standsOf (recordAt cs (toHostLog (project l)) nm) = .closed := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨ds, own, rows, -⟩ := base.witness
  have named := mem_names_of_nameGiven given
  rw [recordAt_same_reading base.toRel own rows.rows reads.tags named]
  rcases recordAt_of_mem_names own rows.rows named with empty | ⟨i, row, there, is, listens, -⟩ |
      ⟨i, row, there, is, four, -⟩
  · rw [empty]; rfl
  · rw [none_ i row there is] at listens; cases listens
  · rw [none_ i row there is] at four; exact four.elim

/-- The clause of `ReadsOk` on the reads by place. -/
theorem SizedRel.places (given : SizedRel mem laws c s l h) (slot : Usize) :
    ∃ r, (stackFns mem).places s slot = ok r ∧
      ((∀ nm, NameGiven l nm → nameRow nm ≠ slot.val) → r.Nothing) ∧
      ∀ nm, NameGiven l nm → nameRow nm = slot.val →
        (∀ later, NameGiven l later → nameRow later = slot.val → later ≤ nm) →
        (Aborted l nm → r.Nothing) ∧
        ∀ cs, Reads c l cs → ∃ last buffer,
          lastLog (cs nm) = some last ∧ SendBuffer mem c slot buffer ∧
          r.state = stateNow last.agreed (entries last.log)
            (standsOf (recordAt cs (toHostLog (project l)) nm)) ∧
          (NameHeld l nm → r.Say buffer last.agreed (entries last.log)
            (standsOf (recordAt cs (toHostLog (project l)) nm))) := by
  have rel := given.1.1
  obtain ⟨-, _, base, names, -⟩ := id rel
  obtain ⟨ds, own, rows, -⟩ := base.witness
  by_cases numbered : ∃ row, SlotSome mem s slot row ∧ row.generation ≠ 0#u64
  swap
  · -- The place has no name, whatever it gave before.
    have unnamed : ∀ row, SlotSome mem s slot row → row.generation = 0#u64 := fun row there =>
      by_contra fun some_ => numbered ⟨row, there, some_⟩
    have nothing : SaysNothing mem s slot := by
      obtain ⟨o, _, read, -⟩ := laws.rows.1 s.rows slot
      cases o with
      | none => exact row_reads_none read
      | some row =>
        have there := slotSome_of_read laws (counted_of_rel rel) read
        exact place_not_named rows there (unnamed row there)
    obtain ⟨r, run, is⟩ := places_nothing nothing
    refine ⟨r, run, fun _ => is, fun nm gave place _ => ⟨fun _ => is, fun cs reads => ?_⟩⟩
    obtain ⟨last, isLast⟩ := lastLog_of_given reads gave
    obtain ⟨i, row, there, at_⟩ := given.seated nm gave
    obtain rfl : i = slot := UScalar.eq_of_val_eq (at_.trans place)
    refine ⟨last, _, isLast, given.sendBuffer there, ?_, fun held => ?_⟩
    · rw [stands_of_no_row rel reads gave fun j other found is => ?_, is]
      · rfl
      obtain rfl : j = i := UScalar.eq_of_val_eq (by rw [← slotRecordId_row j other, is, place])
      by_contra open_
      obtain ⟨_, -, positive⟩ := active_of_open rows.rows found open_
      rw [unnamed other found] at positive
      exact absurd positive (by decide)
    · obtain ⟨j, other, found, rfl, some_, -⟩ := row_of_nameHeld rel held
      obtain rfl : j = i := UScalar.eq_of_val_eq ((slotRecordId_row j other).symm.trans place)
      exact (some_ (unnamed other found)).elim
  obtain ⟨row, there, numbered⟩ := numbered
  have own_ : NameGiven l (slotRecordId slot row) := names.numbered slot row there numbered
  obtain ⟨r, run, state, say⟩ := places_row (laws := laws) there (rows.rows.slot_wf slot row there).send_ring
  refine ⟨r, run, fun none_ => (none_ _ own_ (slotRecordId_row slot row)).elim, fun nm gave place latest => ?_⟩
  obtain rfl : nm = slotRecordId slot row := Nat.le_antisymm
    ((names.rows slot row there).latest numbered nm gave place) (latest _ own_ (slotRecordId_row slot row))
  refine ⟨fun aborted => ?_, fun cs reads => ?_⟩
  · obtain ⟨_, run', is⟩ := places_nothing (place_aborted rel there numbered aborted)
    rwa [Library.ok_inj (run.symm.trans run')]
  by_cases closed : row.state = .Closed
  · have stands := stands_of_no_row rel reads own_ fun i other found same => by
      obtain rfl : i = slot := UScalar.eq_of_val_eq
        (by rw [← slotRecordId_row i other, same, slotRecordId_row])
      rw [SlotSome.unique found there, closed]
    have none_ : stateTold row.state = none := by rw [closed]; rfl
    rw [stands]
    obtain ⟨last, isLast⟩ := lastLog_of_given reads own_
    refine ⟨last, _, isLast, given.sendBuffer there, state.symm.trans none_, fun held => ?_⟩
    obtain ⟨i, other, found, same, -, owned⟩ := row_of_nameHeld rel held
    obtain rfl : i = slot := UScalar.eq_of_val_eq (by rw [← slotRecordId_row i other, same, slotRecordId_row])
    obtain rfl := SlotSome.unique found there
    obtain ⟨last', isLast', unread⟩ := closed_row_says base own rows reads.tags there closed numbered owned
      (mem_names_of_nameGiven own_) held.2.1
    obtain rfl := Option.some.inj (isLast.symm.trans isLast')
    exact say _ _ _ none_ unread (fun _ open_ => (open_ closed).elim) (fun open_ => (open_ closed).elim)
      fun four => (closed ▸ four).elim
  · obtain ⟨last, isLast, said⟩ := row_says base own rows reads.tags there closed
    exact ⟨last, _, isLast, given.sendBuffer there, state.symm.trans said.state,
      fun _ => say _ _ _ said.state said.unread (fun live _ => said.queued live) (fun _ => said.closed)
        said.acknowledged⟩

end TcpLayerAcceptance

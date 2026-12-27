import LayerTcpAcceptance.NamedReadings
import LayerTcpAcceptance.StackCalls

/-! # What a write by place answers, in every reading of the log

A write the row refuses is answered as the SEND of the same octets, whose answer is known in every reading
(`held_answered`). One the row takes is answered from the send buffer: before our FIN is queued it holds the
octets written and not acknowledged (`send_connected`), which are the same in every reading
(`active_every_reading`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpEffect TcpLayerAnswers TcpLayerTopFrameSendHeld
open TcpLayerStepClock (stepped_eq)
open fictionet_interface_streams.tcp (TcpError TcpHostAnswer TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- A refusal other than for want of resources is the same for a write as for a SEND. -/
theorem writeAnswer_of_refused {Message : Type} {buffer count : Nat} {a : Agreed} {tr : List (Entry Message)}
    {te : TcpError} {stands : Stands} (other : te ≠ .InsufficientResources)
    (sent : SendAnswer buffer a tr count (.Refused te) stands) :
    WriteAnswer buffer a tr count (.Err te) stands := by
  cases stands with
  | closed => cases sent; rfl
  | listens => cases sent; rfl
  | connected =>
    dsimp only [SendAnswer, WriteAnswer] at sent ⊢
    split at sent
    · next closes =>
      rw [ite_eq_left closes]
      cases sent
      rfl
    · rcases sent with ⟨is, -⟩ | ⟨is, -⟩
      · cases is
      · exact (other (TcpHostAnswer.Refused.inj is)).elim

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {cs : Nat → List (Inc Msg)} {who : TcpName} {row : conn.Conn Bf Rn}

/-- The row of a name the application holds has its generation, and is not released. -/
theorem SizedRel.owns (given : SizedRel mem laws c s l h) (present : SlotSome mem s who.row row)
    (held : NameHeld l (tcpNameId who)) : ownsName row who.generation := by
  obtain ⟨i, found, there, is, -, owned⟩ := row_of_nameHeld given.1.1 held
  obtain rfl : (⟨i, found.generation⟩ : TcpName) = who := tcpNameId_inj is
  obtain rfl := Option.some.inj (Library.ok_inj (there.choose_spec.2.2.symm.trans present.choose_spec.2.2))
  exact ⟨rfl, owned⟩

theorem sendRefusal_other {e : user.CallError} {te : TcpError} (refusal : sendRefusal row = some e)
    (told : tcp_error_of e = ok te) : te ≠ .InsufficientResources := by
  rw [tcp_error_of_eq] at told
  unfold sendRefusal at refusal
  rintro rfl
  cases fin : row.incarnation.send.fin <;> cases state : row.incarnation.state <;>
    simp only [fin, state, Option.some.injEq, reduceCtorEq] at refusal <;>
    subst refusal <;> cases Library.ok_inj told

/-- The answer to a write that the row refuses. -/
theorem SizedRel.write_refused (given : SizedRel mem laws c s l h) (reads : Reads c l cs)
    (present : SlotSome mem s who.row row) (held : NameHeld l (tcpNameId who)) {e : user.CallError} {te : TcpError}
    (refusal : sendRefusal row = some e) (told : tcp_error_of e = ok te) (data : Slice U8) :
    ∃ last buffer, lastLog (cs (tcpNameId who)) = some last ∧ SendBuffer mem c who.row buffer ∧
      WriteAnswer buffer last.agreed (entries last.log) data.length (.Err te)
        (standsOf (recordAt cs (toHostLog (project l)) (tcpNameId who))) := by
  obtain ⟨x, s', es, run, -⟩ := (sized_meets laws c).call 0#u64
    (.inl (.SendWritten who (Slice.len data) false, data)) trivial given
  dsimp only [tcpHostApiWithSettleOn] at run
  obtain ⟨⟨⟨answer, read⟩, _⟩, asked, -⟩ := Library.bind_ok_inv run
  obtain ⟨last, buffer, isLast, size, answered⟩ := held_answered given reads rfl asked held
  refine ⟨last, buffer, isLast, size, writeAnswer_of_refused (sendRefusal_other refusal told) ?_⟩
  suffices is : answer = .Refused te by rw [is] at answered; exact answered
  have named := given.owns present held
  obtain ⟨⟨⟨-, _, base, -⟩, -⟩, -⟩ := given
  obtain ⟨own, -, rows, bounds, due⟩ := base.witness
  obtain ⟨rows₁, written, sent⟩ := in_place_send (laws := laws) (fun other found => by
    obtain rfl := Option.some.inj (Library.ok_inj (present.choose_spec.2.2.symm.trans found))
    exact (rows.rows.slot_wf who.row row present).send_ring) asked
  obtain ⟨rowsAfter, -, -⟩ := witness_of_rowsHeld written rows.rows bounds due
  obtain ⟨row₁, present₁, _, rfl, -, -⟩ := written.slot_fwd present
  obtain ⟨_, said, is⟩ := ((send_answer rowsAfter (by rw [stepped_eq]) present₁ sent).2 named).1 e refusal
  rw [is, Library.ok_inj (said.symm.trans told)]

/-- The answer to a write that the row does not refuse: how many octets fit, or that the positions of the
connection are used up. -/
theorem SizedRel.write_accepted (given : SizedRel mem laws c s l h) (reads : Reads c l cs)
    (present : SlotSome mem s who.row row) (held : NameHeld l (tcpNameId who)) (accepts : sendRefusal row = none)
    {count : Nat} {o : core.result.Result Usize TcpError}
    (said : (∃ n, o = .Ok n ∧ n.val = min count (sendSize laws row - row.send_buffer.len.val)) ∨
      (o = .Err .InsufficientResources ∧
        seq.LIMIT.val ≤ row.send.una.val + sendSize laws row + 4 + seq.CYCLE.val)) :
    ∃ last buffer, lastLog (cs (tcpNameId who)) = some last ∧ SendBuffer mem c who.row buffer ∧
      WriteAnswer buffer last.agreed (entries last.log) count o
        (standsOf (recordAt cs (toHostLog (project l)) (tcpNameId who))) := by
  have size := given.sendBuffer present
  have is : slotRecordId who.row row = tcpNameId who := by
    unfold slotRecordId; rw [(given.owns present held).1]
  obtain ⟨⟨⟨-, _, base, -⟩, -⟩, -⟩ := given
  obtain ⟨ds, own, rows, -⟩ := base.witness
  have four : HasFourTuple row.state := by
    change HasFourTuple row.incarnation.state
    unfold sendRefusal at accepts
    cases fin : row.incarnation.send.fin <;> cases state : row.incarnation.state <;> simp_all [HasFourTuple]
  have open_ : row.state ≠ .Closed := fun closed => by rw [closed] at four; exact four
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows present open_
  obtain ⟨last, isLast, same, sends, -, closes, -⟩ :=
    active_every_reading base.toRel own rows.rows reads.tags active
  have stand := stands_of_active own rows.rows present open_
  rw [← recordAt_same_reading base.toRel own rows.rows reads.tags active.in_names] at stand
  rw [is] at isLast stand
  refine ⟨last, sendSize laws row, isLast, size, ?_⟩
  obtain ⟨closing, before⟩ := send_connected own rows.rows active four
  have none_ : row.send.fin = .None := by
    by_contra some_
    rw [closing some_] at accepts
    cases accepts
  obtain ⟨-, queued, start⟩ := before none_
  have writes : written (entries inc.log) = written (entries last.log) := by unfold written; rw [sends]
  have acked : ackedStreamOffset inc.agreed (proj (entries inc.log)) =
      ackedStreamOffset last.agreed (proj (entries last.log)) := same.acked
  rw [writes, acked] at queued
  rw [acked] at start
  have connected : standsOf (recordAt cs (toHostLog (project l)) (tcpNameId who)) = .connected := by
    rw [stand]
    cases state : row.state <;> first | rfl | (rw [state] at four; exact four.elim)
  rw [connected]
  change if (entries last.log).any Entry.closeCall = true then _ else _
  rw [← closes, ite_eq_right fun some_ => (closeCall_iff rows.rows active).mp some_ none_]
  unfold unacked
  rw [queued]
  exact said.imp_right fun ⟨is, past⟩ => ⟨is, positions_used start (rows.rows.iss_lt who.row row present) past⟩

end TcpLayerAcceptance

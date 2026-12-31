import TcpLayer.Effect.RowKept.Kept
import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Lemmas.Row.EmitRecords.Unsent
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A dial that has no number and sent nothing is in SYN-SENT

A row that takes a SYN in SYN-SENT gets its number before it goes to SYN-RECEIVED, and to every later state it goes with
its SYN sent. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}

/-- An open row that sent nothing waits to send its first SYN. -/
theorem unsent_opening (base : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state) (nothing : SentNothing row) :
    row.send.una = row.send.iss ∧ row.send.next = row.send.iss ∧ FirstSynPending row := by
  obtain ⟨_, -, plus, -⟩ := base.witness
  have wf := (plus.rows.slot_wf i row slot).connected four
  have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
  have unsent : row.send.max.val ≤ row.send.iss.val := nothing
  have max : row.send.max = row.send.iss := UScalar.eq_of_val_eq (by omega)
  refine ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega), ?_, max⟩
  obtain ⟨inc, active, -⟩ := active_of_open plus.rows slot fun closed => by
    simp [HasFourTuple, closed] at four
  have ⟨_, _, last, matched⟩ := active
  have reads := plus.reads slot last
  have noFin : ourFinSeq inc.proto = none := by
    refine (matched.fin_sent_iff four).2 ?_
    cases fin : row.send.fin with
    | None => exact .inl rfl
    | Queued => exact .inr rfl
    | Sent at_ => have := reads.fin_past_iss four at_ fin; omega
  have phases := TcpLayerTopRowEmitRecords.phase_unsent (a := inc.agreed)
    (matched.unsent_syn_no_syns four (congrArg UScalar.val max)).1 noFin
  rw [matched.phase_eq] at phases
  unfold rowPhase at phases
  cases state : row.state <;> simp_all [HasFourTuple]

theorem unsent_dial (base : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (slot : SlotSome mem s i row)
    (open_ : row.state ≠ .Closed) (listens : PassiveListen row) (due : Unnumbered row) (nothing : SentNothing row) :
    row.state = .SynSent ∧ row.send.una = row.send.iss ∧ row.send.next = row.send.iss ∧ row.send.max = row.send.iss := by
  have quiet : row.state ≠ .Listen := fun now => nomatch due.2.symm.trans (listens now)
  have four : HasFourTuple row.state := by cases state : row.state <;> trivial
  obtain ⟨una, next, opening, max⟩ := unsent_opening base slot four nothing
  refine ⟨opening.resolve_right fun state => ?_, una, next, max⟩
  obtain ⟨_, -, plus, -⟩ := base.witness
  obtain ⟨inc, active, -⟩ := active_of_open plus.rows slot open_
  rcases (plus.reads slot active.2.2.1).isn_due_passive state max due.1 with passive | reopened
  · exact nomatch due.2.symm.trans passive
  · exact nomatch due.2.symm.trans (plus.rows.reopen_saved_sync i row inc active reopened).2.1

#print axioms unsent_dial

end TcpTop

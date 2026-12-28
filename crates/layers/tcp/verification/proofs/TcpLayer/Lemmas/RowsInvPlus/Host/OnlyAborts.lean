import TcpLayer.Lemmas.Close.Abort.Steps
import TcpLayer.Lemmas.RowsInvPlus.Host.Steps

/-! # A call of the host sends no segment but the reset of an ABORT

Segments go when the layer below asks for them. A host call puts on the record of a connection no segment, and none that
the layer below put off, but the reset of an ABORT, which ends the connection. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv
open fictionet_interface_streams.tcp (TcpError TcpName)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

variable {Message : Type}

/-- A segment sent, or one that the layer below put off, or the end of a connection whose time without an answer is
over. -/
def ofPoll : Ev Message → Bool
  | .entry (.sent ..) | .entry (.lowerDeferred ..) | .entry (.wire (.closed _ .timeout)) => true
  | _ => false

/-- The event puts no such entry on a record, or it is an ABORT of the user. -/
def onlyAborts : CallsEv Message → Bool
  | .host (.conn _ x) => !ofPoll x.ev
  | .connRstOwe .. | .unsentSeg .. | .pathLimited .. | .keepAliveAbortOwe .. => false
  | _ => true

/-- None of the events puts a segment on a record but the reset of an ABORT. -/
def OnlyAborts (es : List (CallsEv Message)) : Prop := ∀ e ∈ es, onlyAborts e = true

theorem OnlyAborts.append {es more : List (CallsEv Message)} (first : OnlyAborts es) (rest : OnlyAborts more) :
    OnlyAborts (es ++ more) := fun e there => (List.mem_append.mp there).elim (first e) (rest e)

/-- Where a segment is on the record, so is the ABORT of the user. -/
theorem OnlyAborts.aborted {es : List (CallsEv Message)} (sends : OnlyAborts es) {nm : Nat} {x : Tagged Message}
    (there : .conn nm x ∈ toHostLog es) (is : ofPoll x.ev = true) :
    ∃ y t, .conn nm y ∈ toHostLog es ∧ y.ev = .entry (.user t .abort) := by
  obtain ⟨e, among, there⟩ : ∃ e ∈ es, .conn nm x ∈ toHostLog [e] := by
    induction es with
    | nil => cases there
    | cons e rest ih =>
      rw [← List.singleton_append, toHostLog_append] at there
      rcases List.mem_append.mp there with here | later
      · exact ⟨e, List.mem_cons_self, here⟩
      · obtain ⟨e, among, there⟩ := ih (fun e there => sends e (List.mem_cons_of_mem _ there)) later
        exact ⟨e, List.mem_cons_of_mem _ among, there⟩
  have mono {z : HostEv Message} (one : z ∈ toHostLog [e]) : z ∈ toHostLog es := by
    obtain ⟨before, after, rfl⟩ := List.append_of_mem among
    rw [← List.singleton_append, toHostLog_append, toHostLog_append]
    exact List.mem_append_right _ (List.mem_append_left _ one)
  have quiet := sends e among
  cases e with
  | host e =>
    obtain rfl := List.mem_singleton.mp there
    simp [onlyAborts, is] at quiet
  | abortOwe t n pair tx more =>
    obtain rfl : nm = n := by
      simp only [toHostLog, List.mem_cons, List.not_mem_nil, or_false, HostEv.conn.injEq] at there
      rcases there with is | is | is <;> exact is.1
    exact ⟨_, t, mono (.head _), rfl⟩
  | connRstOwe | unsentSeg | pathLimited | keepAliveAbortOwe => cases quiet
  | release t n starts =>
    cases starts <;> simp only [toHostLog, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false, HostEv.conn.injEq] at there
    · obtain ⟨-, rfl⟩ := there; cases is
    · rcases there with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases is
  | _ =>
    simp only [toHostLog, List.mem_cons, List.not_mem_nil, or_false, HostEv.conn.injEq, reduceCtorEq] at there
    try (obtain ⟨-, rfl⟩ := there; cases is)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {t : Nat}

theorem OnlyAborts.nil : OnlyAborts ([] : List (CallsEv Message)) := fun _ there => (List.not_mem_nil there).elim

theorem OnlyAborts.cons {e : CallsEv Message} {rest : List (CallsEv Message)} (first : onlyAborts e = true)
    (later : OnlyAborts rest) : OnlyAborts (e :: rest) := List.forall_mem_cons.mpr ⟨first, later⟩

theorem OnlyAborts.one {e : CallsEv Message} (is : onlyAborts e = true) : OnlyAborts [e] := .cons is .nil

theorem OnlyAborts.refused (q : HostQ) (te : TcpError) : OnlyAborts (refusedSteps t q te) := fun e there => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp there; rfl

theorem OnlyAborts.recordRefused (nm : TcpName) (call : UserCall) (te : TcpError) :
    OnlyAborts (recordRefused t nm call te) := fun e there => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp there; rfl

/-- The arms of the steps of a call. -/
macro "only_aborts" : tactic => `(tactic| repeat' first
  | split | exact OnlyAborts.nil | exact OnlyAborts.one rfl | exact OnlyAborts.refused _ _ | exact OnlyAborts.recordRefused _ _ _
  | refine OnlyAborts.append ?_ ?_ | refine OnlyAborts.cons rfl ?_)

theorem OnlyAborts.send (nm : TcpName) (count : Usize) (urgent : Bool) (data : Slice U8) (x : HostA) :
    OnlyAborts (sendSteps mem s nm count urgent data t x) := by
  unfold sendSteps; only_aborts

theorem OnlyAborts.receive (nm : TcpName) (q : HostQ) (x : HostA) : OnlyAborts (receiveSteps mem s nm q t x) := by
  unfold receiveSteps; only_aborts

theorem OnlyAborts.reset (at_ : Usize) : OnlyAborts (resetSteps mem s at_ t) := by unfold resetSteps; only_aborts

theorem OnlyAborts.resetsFirst (at_ : Usize) (ends : conn.Ends) : OnlyAborts (resetsFirstSteps mem s at_ ends t) :=
  fun _ there => by obtain ⟨_, rfl⟩ := flushAbort_of_mem_resetsFirst there; rfl

theorem OnlyAborts.closedAtOnce (nm : TcpName) (row : conn.Conn Bf Rn) : OnlyAborts (closedAtOnce nm row t) := by
  unfold TcpLayerTopRowsInvPlus.closedAtOnce; only_aborts

theorem OnlyAborts.close (nm : TcpName) (data : Slice U8) (x : HostA) : OnlyAborts (closeSteps mem s nm data t x) := by
  unfold closeSteps
  split
  · refine .cons rfl ?_
    cases namedRow mem s nm with
    | none => exact .nil
    | some row => exact .closedAtOnce nm row
  all_goals only_aborts

theorem OnlyAborts.release (nm : TcpName) (data : Slice U8) (x : HostA) :
    OnlyAborts (releaseSteps mem s nm data t x) := by
  unfold releaseSteps movedClock
  dsimp only
  split
  · split
    · exact .nil
    · split
      · split
        · exact .append (by only_aborts) (.cons rfl (.closedAtOnce _ _))
        · exact .append (by only_aborts) (.cons rfl (.closedAtOnce _ _))
        · exact .one rfl
      · exact .one rfl
  · exact .refused _ _
  · exact .nil

theorem OnlyAborts.pull (report : fictionet_core.layer.Pulled Ab) : OnlyAborts (pullSteps s t report) := by
  unfold pullSteps movedClock; only_aborts

theorem OnlyAborts.abort (nm : TcpName) (data : Slice U8) (x : HostA) :
    OnlyAborts (abortSteps mem s nm data t x) := by
  unfold abortSteps; only_aborts

end TcpLayerTopRowsInvPlus

import ModbusEngineSpec.PeerMemory
import ModbusWork

/-! Preservation by the SDK's framing, demand, scheduler, and extension
boundaries. `Execution` records actual inputs in the engine relation; it
does not replace that relation with a permissive world relation.

An `EngineObligations` argument is an implementation contract. The spec
witness supplies it in `Satisfiable.satisfiable`; the unfinished Rust
engine has no such closing certificate yet. These generic theorems do not
claim preservation by an unidentified external PLC/HMI adapter.
-/

namespace Spec.Adapters

open Spec.Interface Spec.Capacity
open scoped Modbus

inductive Execution (c : Config) : State → List Input → State → Prop where
  | nil (s) : Execution c s [] s
  | cons {s t u i inputs} (step : ∃ o, Transition c s i o t)
      (rest : Execution c t inputs u) : Execution c s (i :: inputs) u

theorem Execution.snoc {c : Config} {s t u : State} {inputs : List Input} {i : Input}
    (run : Execution c s inputs t) (step : ∃ o, Transition c t i o u) :
    Execution c s (inputs ++ [i]) u := by
  induction run with
  | nil => exact .cons step (.nil _)
  | cons first _ ih => exact .cons first (ih step)

/-- Each framed input selected by either inbound adapter takes precisely
one step, including rejected requests and malformed responses. -/
theorem inbound_preserves {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) {s : σ} (reach : e.Reachable c s)
    (role : Role) (conn : Nat) (a : Modbus.Adu) (wf : a.WellFormed)
    (room : ReadRoom c role (e.view s)) :
    Transition c (e.view s) (e.inbound role conn s a)
      (e.step s (e.inbound role conn s a)).1
      (e.view (e.step s (e.inbound role conn s a)).2) :=
  h.step _ _ reach (e.inbound_enabled h role conn s a wf room)

theorem demand_preserves {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) {s : σ} (reach : e.Reachable c s) (d : Demand) :
    let i := d.input (e.freshTid s d.connection)
    Transition c (e.view s) i (e.step s i).1 (e.view (e.step s i).2) :=
  h.step _ _ reach (d.enabled c (e.view s) _ (h.freshTid _ _ reach))

theorem internal_preserves {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) {s : σ} (reach : e.Reachable c s)
    {i : Input} (offered : e.internal s = some i) :
    i.isInternal = true ∧
      Transition c (e.view s) i (e.step s i).1 (e.view (e.step s i).2) :=
  ⟨(h.internal _ _ reach offered).1,
    h.step _ _ reach (h.internal _ _ reach offered).2⟩

theorem feed_preserves {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) (role : Role) (conn : Nat) (adus : List Modbus.Adu)
    (s : σ) (reach : e.Reachable c s) (wf : ∀ a ∈ adus, a.WellFormed)
    (room : e.FeedRoom c role conn s adus) :
    ∃ inputs, Execution c (e.view s) inputs (e.view (e.feed role conn s adus)) ∧
      inputs.length = adus.length := by
  induction adus generalizing s with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons a adus ih =>
    have first := inbound_preserves h reach role conn a (wf a List.mem_cons_self) room.1
    obtain ⟨inputs, run, size⟩ := ih _
      (.step _ _ reach (e.inbound_enabled h role conn s a (wf a List.mem_cons_self) room.1))
      (fun a ha => wf a (List.mem_cons_of_mem _ ha)) room.2
    exact ⟨_ :: inputs, .cons ⟨_, first⟩ run, congrArg Nat.succ size⟩

/-- A read is an exact finite execution of the engine relation. There is
one input per complete ADU and at most one frame-error input. Its length
depends on consumed bytes, including at most 259 retained bytes. -/
theorem read_preserves {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) {role : Role} {conn : Nat}
    {s t : σ} {b b' : RecvBuffer} {more : Bytes}
    (reach : e.Reachable c s) (buffer : b.Incomplete)
    (read : e.Read c role conn s b more t b') :
    ∃ inputs, Execution c (e.view s) inputs (e.view t) ∧
      inputs.length ≤ more.length + 260 := by
  cases read with
  | stopped => exact ⟨[], .nil _, by simp⟩
  | blocked => exact ⟨[], .nil _, by simp⟩
  | needMore buf more adus rest _ room _ decoded =>
    obtain ⟨inputs, run, size⟩ := feed_preserves h role conn adus _ reach
      (Modbus.Interface.readStream_bytes decoded).1 room
    have bytes := Modbus.Work.stream_adu_bound (buf ++ more)
    have retained := Agreement.receive_memory_bounded buffer
    simp only [decoded, List.length_append] at bytes
    change buf.length < 260 at retained
    exact ⟨inputs, run, by omega⟩
  | error buf more adus _ hd i _ room errorRoom decoded last =>
    have wf : ∀ a ∈ adus, a.WellFormed := fun a ha =>
      Modbus.Interface.readStream_wellFormed (by rw [decoded]; exact ha)
    obtain ⟨inputs, run, size⟩ := feed_preserves h role conn adus _ reach wf room
    have bytes := Modbus.Work.stream_adu_bound (buf ++ more)
    have retained := Agreement.receive_memory_bounded buffer
    simp only [decoded, List.length_append] at bytes
    change buf.length < 260 at retained
    cases i with
    | none => exact ⟨inputs, run, by omega⟩
    | some i =>
      have enabled := last.enabled c _ errorRoom i rfl
      have step := h.step _ _ (e.feed_reachable h _ _ _ _ reach wf room) enabled
      refine ⟨inputs ++ [i], run.snoc ⟨_, step⟩, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- Prefix parsing work includes every recursive frame call, even when
the read eventually fails. The additional constant is the retained ADU
prefix, never the length of an unconsumed TCP suffix. -/
theorem read_framing_work {buf more : Bytes}
    (buffer : (RecvBuffer.bytes buf).Incomplete) :
    Modbus.Work.streamWork (buf ++ more) ≤ 770 * (more.length + 260) := by
  have retained := Agreement.receive_memory_bounded buffer
  change buf.length < 260 at retained
  have work := Modbus.Work.stream_work_bound (buf ++ more)
  simp only [List.length_append] at work
  omega

/-- External function semantics supplies only the payload and data model.
The engine retains the original slot, connection, TID and unit metadata.
All remaining success guards are checked at this boundary, including that
the reply fits a PDU [APP 4.1]. -/
theorem other_extension_preserves {c : Config} {s : State} {slot : Slot}
    {fc : Nat} {request reply : Bytes} {m : DataModel}
    (waiting : Waiting s slot (.other fc request))
    (stateOk : s.wrongStateFor fc = false)
    (hook : c.caps.extension s.data (.other fc request) m (.other fc reply))
    (fits : reply.length ≤ 252)
    (model : m.WellFormed c.caps.supportsIdentification) :
    Transition c s (.success slot.key m (.other fc reply)) .none
      (finish s slot m (.normal (.other fc reply))) := by
  apply Transition.success s slot (.other fc request) m (.other fc reply) waiting
  · trivial
  · trivial
  · exact stateOk
  · exact ⟨trivial, hook, reply, rfl, fits⟩
  · exact model

theorem canopen_extension_preserves {c : Config} {s : State} {slot : Slot}
    {request reply : Bytes} {m : DataModel}
    (waiting : Waiting s slot (.canopenGeneralReference request))
    (stateOk : s.wrongStateFor 43 = false)
    (hook : c.caps.extension s.data (.canopenGeneralReference request) m
      (.canopenGeneralReference reply))
    (fits : reply.length ≤ 251)
    (model : m.WellFormed c.caps.supportsIdentification) :
    Transition c s (.success slot.key m (.canopenGeneralReference reply)) .none
      (finish s slot m (.normal (.canopenGeneralReference reply))) := by
  apply Transition.success s slot (.canopenGeneralReference request) m
    (.canopenGeneralReference reply) waiting
  · trivial
  · trivial
  · exact stateOk
  · exact ⟨trivial, hook, reply, rfl, fits⟩
  · exact model

/-- How the adapter admits a private function's reply when its hook returns
[APP 4.1, 7 code 04]: a reply that fits a PDU completes the transaction; a
reply too long for any PDU is an unrecoverable device failure, answered
with exception 04, before the transaction's slot is released. -/
def admitOther (key : Nat) (m : DataModel) (fc : Nat) (reply : Bytes) : Input :=
  if reply.length ≤ 252 then .success key m (.other fc reply) else .failure key m

/-- The same for CANopen General Reference (43/13) [APP 4.1, 6.19, 7]. -/
def admitCanopen (key : Nat) (m : DataModel) (reply : Bytes) : Input :=
  if reply.length ≤ 251 then .success key m (.canopenGeneralReference reply) else .failure key m

/-- Every hook result the trusted configuration permits is admitted inside
the engine relation: the success rule when it fits, the failure rule (04)
otherwise. The hook needs no length guarantee of its own. -/
theorem other_extension_admitted {c : Config} {s : State} {slot : Slot}
    {fc : Nat} {request reply : Bytes} {m : DataModel}
    (waiting : Waiting s slot (.other fc request))
    (stateOk : s.wrongStateFor fc = false)
    (hook : c.caps.extension s.data (.other fc request) m (.other fc reply))
    (model : m.WellFormed c.caps.supportsIdentification) :
    Transition c s (admitOther slot.key m fc reply) .none
      (if reply.length ≤ 252 then finish s slot m (.normal (.other fc reply))
        else finish s slot m (.exception (fc + 128) 4)) := by
  unfold admitOther
  split
  · exact other_extension_preserves waiting stateOk hook ‹_› model
  · exact Transition.failure s slot (.other fc request) m waiting trivial trivial stateOk
      trivial model

theorem canopen_extension_admitted {c : Config} {s : State} {slot : Slot}
    {request reply : Bytes} {m : DataModel}
    (waiting : Waiting s slot (.canopenGeneralReference request))
    (stateOk : s.wrongStateFor 43 = false)
    (hook : c.caps.extension s.data (.canopenGeneralReference request) m
      (.canopenGeneralReference reply))
    (model : m.WellFormed c.caps.supportsIdentification) :
    Transition c s (admitCanopen slot.key m reply) .none
      (if reply.length ≤ 251 then finish s slot m (.normal (.canopenGeneralReference reply))
        else finish s slot m (.exception (43 + 128) 4)) := by
  unfold admitCanopen
  split
  · exact canopen_extension_preserves waiting stateOk hook ‹_› model
  · exact Transition.failure s slot (.canopenGeneralReference request) m waiting trivial trivial
      stateOk trivial model

/-- Installing an extension cannot change a public function's execution
semantics. This covers all public constructors, rather than assuming a
hook itself respects the public service. -/
theorem public_execution_unchanged (caps : Capabilities)
    (hook : DataModel → Request → DataModel → NormalResponse → Prop)
    (q : Request) (m m' : DataModel) (r : NormalResponse)
    (isPublic : (∀ fc bs, q ≠ .other fc bs) ∧ ∀ bs, q ≠ .canopenGeneralReference bs) :
    Executes { caps with extension := hook } m q m' r ↔ Executes caps m q m' r := by
  cases q <;> simp_all [Executes, Confined]

/-- A concrete engine satisfying the generic contract is supplied by the
specification's simultaneous witness. This discharges the contract premise
without claiming that the witness is the translated Rust implementation. -/
theorem witness_read_preserves {c : Config} {role : Role} {conn : Nat}
    {s t : State × List Satisfiable.Work} {b b' : RecvBuffer} {more : Bytes}
    (reach : (Satisfiable.engine c).Reachable c s) (buffer : b.Incomplete)
    (read : (Satisfiable.engine c).Read c role conn s b more t b') :
    ∃ inputs, Execution c s.1 inputs t.1 ∧ inputs.length ≤ more.length + 260 :=
  read_preserves (Satisfiable.satisfiable c) reach buffer read

#print axioms inbound_preserves
#print axioms demand_preserves
#print axioms internal_preserves
#print axioms read_preserves
#print axioms read_framing_work
#print axioms other_extension_preserves
#print axioms canopen_extension_preserves
#print axioms other_extension_admitted
#print axioms canopen_extension_admitted
#print axioms public_execution_unchanged
#print axioms witness_read_preserves

end Spec.Adapters

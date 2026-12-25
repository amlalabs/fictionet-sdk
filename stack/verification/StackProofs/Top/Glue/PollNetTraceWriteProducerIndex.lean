import StackProofs.Top.Glue.PollNetTraceWriteProducerUnits
import StackProofs.Top.Glue.PollNetTraceWriteProducerTurnUnit
import StackProofs.Top.Glue.PollNetTraceWrapBehind

/-! # The index of a step's frame and of its unit

A step has at most one call that writes. So the frame of a step that wrote is at the index that
counts the writing calls of the steps before it, and its unit at the one that counts their units. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant}

/-- The index in a flat list, for the `index`-th part. -/
private theorem flat_index {α β : Type} (f : α → List β) {l : List α} {index : Nat} {a : α} {b : β}
    (here : l[index]? = some a) (one : f a = [b]) : (l.flatMap f)[((l.take index).flatMap f).length]? = some b := by
  obtain ⟨inside, is_⟩ := List.getElem?_eq_some_iff.mp here
  have split : l = l.take index ++ a :: l.drop (index + 1) := by
    rw [← is_, List.getElem_cons_drop, List.take_append_drop]
  conv_lhs => rw [split]
  rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self,
    List.flatMap_append, List.getElem?_append_right le_rfl, Nat.sub_self, List.flatMap_cons, one]
  rfl

/-- Every place of a flat list lies in one part. -/
private theorem flat_place {α β : Type} (f : α → List β) {l : List α} (most : ∀ a ∈ l, (f a).length ≤ 1) {i : Nat}
    {b : β} (here : (l.flatMap f)[i]? = some b) :
    ∃ index a, l[index]? = some a ∧ f a = [b] ∧ i = ((l.take index).flatMap f).length := by
  induction l generalizing i with
  | nil => cases here
  | cons a rest ih =>
    rw [List.flatMap_cons] at here
    by_cases first : i < (f a).length
    · have one : (f a).length ≤ 1 := most a (.head _)
      rw [List.getElem?_append_left first] at here
      obtain rfl : i = 0 := by omega
      refine ⟨0, a, rfl, ?_, rfl⟩
      obtain ⟨x, is_⟩ := List.length_eq_one_iff.mp (show (f a).length = 1 by omega)
      rw [is_] at here ⊢; cases here; rfl
    · rw [List.getElem?_append_right (not_lt.mp first)] at here
      obtain ⟨index, a', there, one, count⟩ := ih (fun x inside => most x (.tail _ inside)) here
      exact ⟨index + 1, a', there, one, by rw [List.take_succ_cons, List.flatMap_cons, List.length_append]; omega⟩

/-- A later part starts behind an earlier one that is not empty. -/
private theorem flat_later {α β : Type} (f : α → List β) {l : List α} {index index' : Nat} {a : α} {b : β}
    (here : l[index]? = some a) (one : f a = [b]) (lt : index < index') :
    ((l.take index).flatMap f).length < ((l.take index').flatMap f).length := by
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have first : (l.take (index + 1)).flatMap f = (l.take index).flatMap f ++ [b] := by
    rw [List.take_add_one, here, List.flatMap_append]; simp [one]
  have part : l.take (index + 1) <+: l.take index' := List.take_prefix_take_left (by omega)
  obtain ⟨more, whole⟩ := part
  rw [← whole, List.flatMap_append, first, List.length_append, List.length_append, List.length_singleton]
  omega

/-- A step has at most one call that writes. -/
theorem StepProduced.single {step : IpStepMade p.R p.MB p.UdpTurn} {dev next : p.D}
    {entries : List (PublicDeviceEntry p.D)} {device : List (PublicDeviceCall p.D)}
    (made : StepProduced p now step dev entries device next) : (ipCallsWriting step.calls).length ≤ 1 := by
  cases made with
  | still _ _ quiet => simp [quiet]
  | frame _ _ quiet => simp [quiet]
  | lower _ _ made =>
    cases made with | unwritten _ quiet => simp [quiet] | link _ one => simp [one] | ip _ one => simp [one]
  | transport made =>
    cases made with
    | tcp _ _ made => cases made with | unwritten _ quiet => simp [quiet] | wrap _ _ _ _ _ _ one => simp [one]
    | udp _ _ made => cases made with | unwritten _ quiet => simp [quiet] | wrap _ _ _ _ _ _ one => simp [one]

theorem StepsProduced.single {steps : List (IpStepMade p.R p.MB p.UdpTurn)} {dev next : p.D}
    {entries : List (PublicDeviceEntry p.D)} {device : List (PublicDeviceCall p.D)}
    (walk : StepsProduced p now steps dev entries device next) :
    ∀ step ∈ steps, (ipCallsWriting step.calls).length ≤ 1 := by
  induction walk with
  | done => exact fun _ inside => nomatch inside
  | nothing _ _ ih => exact ih
  | step made _ ih => exact List.forall_mem_cons.mpr ⟨made.single, ih⟩

variable {before after : p.State} {trace : PublicTrace p before after} {steps : List (IpStepMade p.R p.MB p.UdpTurn)}
variable {entries : List (PublicDeviceEntry p.D)} {device : List (PublicDeviceCall p.D)}

theorem PublicTrace.Walked.single (walked : trace.Walked steps entries device) :
    ∀ step ∈ steps, (ipCallsWriting step.calls).length ≤ 1 := by
  induction walked with
  | nil => exact fun _ inside => nomatch inside
  | cons _ walk _ ih =>
    obtain ⟨_, walk, _⟩ := walk.walk
    exact fun step inside => (List.mem_append.mp inside).elim (walk.single step) (ih step)

/-- The one call of a step that gave one unit. -/
theorem unit_call {step : IpStepMade p.R p.MB p.UdpTurn} (most : (ipCallsWriting step.calls).length ≤ 1)
    {unit : PublicTransportUnit} (here : unit ∈ ipCallsUnits step.calls) :
    ∃ call, ipCallsWriting step.calls = [call] ∧ ipCallUnit call = some unit := by
  rw [← ipCallsUnits_writing] at here
  obtain ⟨call, inside, gave⟩ := List.mem_filterMap.mp here
  refine ⟨call, ?_, gave⟩
  match h : ipCallsWriting step.calls with
  | [] => rw [h] at inside; cases inside
  | [one] => rw [h] at inside; rw [List.mem_singleton.mp inside]
  | _ :: _ :: _ => rw [h] at most; simp at most

/-- The one writing call of the step at `index` is at the count of the writing calls before it, and its unit at
the count of the units before it. -/
theorem writing_index {index : Nat} {step : IpStepMade p.R p.MB p.UdpTurn} {call : IpCallAt p.R p.MB}
    (here : steps[index]? = some step) (one : ipCallsWriting step.calls = [call]) :
    (stepsWriting steps)[(stepsWriting (steps.take index)).length]? = some (step.kind, call) :=
  flat_index _ here (by rw [one]; rfl)

theorem units_index {index : Nat} {step : IpStepMade p.R p.MB p.UdpTurn} {unit : PublicTransportUnit}
    (here : steps[index]? = some step) (one : ipCallsUnits step.calls = [unit]) :
    (ipCallsUnits (ipCallsOf steps))[(ipCallsUnits (ipCallsOf (steps.take index))).length]? = some unit := by
  have flat (l : List (IpStepMade p.R p.MB p.UdpTurn)) :
      ipCallsUnits (ipCallsOf l) = l.flatMap fun step => ipCallsUnits step.calls := by
    rw [ipCallsUnits, ipCallsOf, List.filterMap_flatMap]; rfl
  rw [flat, flat]; exact flat_index _ here one

/-- A writing call is that of one step. -/
theorem writing_place (most : ∀ step ∈ steps, (ipCallsWriting step.calls).length ≤ 1) {i : Nat}
    {by_ : IpStepKind p.UdpTurn × IpCallAt p.R p.MB} (here : (stepsWriting steps)[i]? = some by_) :
    ∃ (index : Nat) (step : IpStepMade p.R p.MB p.UdpTurn), steps[index]? = some step ∧ step.kind = by_.1 ∧
      ipCallsWriting step.calls = [by_.2] ∧ i = (stepsWriting (steps.take index)).length := by
  obtain ⟨index, step, there, one, count⟩ := flat_place _ (fun step inside => by
    rw [List.length_map]; exact most step inside) here
  obtain ⟨call, single, is_⟩ := List.map_eq_singleton_iff.mp one
  exact ⟨index, step, there, congrArg Prod.fst is_, by rw [single, ← is_], count⟩

/-- Later steps have later frames and units. -/
theorem writing_later {index index' : Nat} {step : IpStepMade p.R p.MB p.UdpTurn} {call : IpCallAt p.R p.MB}
    (here : steps[index]? = some step) (one : ipCallsWriting step.calls = [call]) (lt : index < index') :
    (stepsWriting (steps.take index)).length < (stepsWriting (steps.take index')).length :=
  flat_later _ here (b := (step.kind, call)) (by rw [one]; rfl) lt

theorem units_later {index index' : Nat} {step : IpStepMade p.R p.MB p.UdpTurn} {unit : PublicTransportUnit}
    (here : steps[index]? = some step) (one : ipCallsUnits step.calls = [unit]) (lt : index < index') :
    (ipCallsUnits (ipCallsOf (steps.take index))).length < (ipCallsUnits (ipCallsOf (steps.take index'))).length := by
  have flat (l : List (IpStepMade p.R p.MB p.UdpTurn)) :
      ipCallsUnits (ipCallsOf l) = l.flatMap fun step => ipCallsUnits step.calls := by
    rw [ipCallsUnits, ipCallsOf, List.filterMap_flatMap]; rfl
  rw [flat, flat]; exact flat_later _ here one lt

/-- The call of a step of UDP that wrote gave a unit, and the frame holds its octets behind the headers, with zeros
after them. -/
theorem WroteBy.udp_frame {turn : p.UdpTurn} {call : IpCallAt p.R p.MB} {write : DeviceTransmitFrame p.D}
    (wrote : WroteBy p now (.udp turn, call) write) : ∃ unit front padding, ipCallUnit call = some unit ∧
      write.operation.emitted.val = front ++ unit.2 ++ List.replicate padding 0#u8 := by
  obtain ⟨writes_, _, _, _, made⟩ := wrote
  have alone : ipCallsWriting [call] = [call] := by rw [ipCallsWriting, List.filter_cons, ite_eq_left writes_]; rfl
  cases made with
  | transport made =>
    cases made with
    | udp _ _ made =>
      cases made with
      | unwritten _ quiet => rw [alone] at quiet; cases quiet
      | @wrap write unit head lent body room written asked header used length wrote sized one ran unitOf frame =>
        obtain rfl := (List.cons.inj (alone.symm.trans one)).1
        have keeps := ip_wrap_keeps_body header ran
        change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
          (StackEffect.Tx.ipMem p.R p.MB) _ unit.requested = _ at header
        have bodyIs : body.val = room.val.drop head.len.val := by
          have unitOf := unitOf
          simp only [ipCallUnit, header, Result.match.ok, Option.some.injEq, Prod.mk.injEq] at unitOf
          exact unitOf.2.symm
        obtain ⟨link, zeros, _, whole⟩ := frame.parts
        refine ⟨_, link ++ written.val.take head.len.val, zeros, unitOf, ?_⟩
        dsimp only
        rw [publicWriteOf_operation, whole, bodyIs, ← keeps,
          List.append_assoc link (written.val.take _), List.take_append_drop]

#print axioms PublicTrace.Walked.single
#print axioms writing_index
#print axioms writing_place
#print axioms WroteBy.udp_frame

end StackGlue.Poll

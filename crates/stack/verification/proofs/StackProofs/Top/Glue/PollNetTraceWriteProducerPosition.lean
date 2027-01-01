import StackProofs.Top.Glue.PollNetTraceWriteProducerPoll

/-! # The producer of a frame, read by position

The writing calls of the steps and the frames that went out are two lists of the same length, and
the call at each index wrote the frame at that index. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time}

/-! ## The raw calls of a walk -/

theorem StepProduced.order {step : IpStepMade p.ip p.TransportTurn} {dev next : p.D} {entries : List (PublicDeviceEntry p.D)}
    {device : List (PublicDeviceCall p.D)} (made : StepProduced p now step dev entries device next) :
    PublicDeviceOrder p.driver dev entries device next ∧ ∀ call ∈ device, call.now = now := by
  cases made with
  | still => exact ⟨.done _, fun _ here => nomatch here⟩
  | frame receive release =>
    exact ⟨.received receive release (.done _), fun _ here => by rw [List.mem_singleton.mp here]; rfl⟩
  | lower _ order => exact order.order
  | transport made => cases made with | tcp _ _ order | udp _ _ order => exact order.order

theorem StepsProduced.order {steps : List (IpStepMade p.ip p.TransportTurn)} {dev next : p.D}
    {entries : List (PublicDeviceEntry p.D)} {device : List (PublicDeviceCall p.D)}
    (walk : StepsProduced p now steps dev entries device next) :
    PublicDeviceOrder p.driver dev entries device next ∧ ∀ call ∈ device, call.now = now := by
  induction walk with
  | done => exact ⟨.done _, fun _ here => nomatch here⟩
  | nothing receive _ ih =>
    refine ⟨.nothing receive ih.1, fun call here => ?_⟩
    rcases List.mem_cons.mp here with rfl | here
    · rfl
    · exact ih.2 call here
  | step made _ ih =>
    exact ⟨made.order.1.append ih.1, fun call here => (List.mem_append.mp here).elim (made.order.2 call) (ih.2 call)⟩

/-! ## One frame for each writing call -/

private theorem writing_again {im : IpMemory} (calls : List (IpCallAt im)) :
    ipCallsWriting (ipCallsWriting calls) = ipCallsWriting calls := by
  simp [ipCallsWriting, List.filter_filter]

private theorem writing_one {im : IpMemory} {calls : List (IpCallAt im)} {call : IpCallAt im}
    (one : ipCallsWriting calls = [call]) : ipCallsWriting [call] = [call] := by
  rw [← one]; exact writing_again calls

/-- The leaf reads the calls of its step only through those that write. -/
private theorem LowerProduced.only {D : Type} {s s' : stackOn! p.link p.ip} {calls : List (IpCallAt p.ip)}
    {went : iface.Went} {device : List (PublicDeviceCall D)} {call : IpCallAt p.ip}
    (made : LowerProduced s s' now calls went device) (one : ipCallsWriting calls = [call]) :
    LowerProduced s s' now [call] went device := by
  have same := writing_one one
  cases made with
  | unwritten _ none_ => rw [one] at none_; cases none_
  | link prepared wrote ran used emit extent frame =>
    exact .link prepared (by rw [same, ← one]; exact wrote) ran used emit extent frame
  | ip prepared wrote used fits ran behind wrapped header carries extent frame =>
    exact .ip prepared (by rw [same, ← one]; exact wrote) used fits ran behind wrapped header carries extent frame

private theorem TurnProduced.only {D : Type} {isIp : Bool} {s s' : stackOn! p.link p.ip} {calls : List (IpCallAt p.ip)}
    {Host : Type} {prepared : _ → Prop} {writer : _ → Result (Host × _)} {left : Host} {went : iface.Went}
        {device : List (PublicDeviceCall D)}
    {call : IpCallAt p.ip} (made : TurnProduced isIp s s' now calls prepared writer left went device)
    (one : ipCallsWriting calls = [call]) : TurnProduced isIp s s' now [call] prepared writer left went device := by
  have same := writing_one one
  cases made with
  | unwritten _ none_ => rw [one] at none_; cases none_
  | wrap asked header used length wrote sized single ran unitOf frame away =>
    exact .wrap asked header used length wrote sized (by rw [same, ← one]; exact single) ran unitOf frame away
  | crossed asked header length wrote single unitOf =>
    exact .crossed asked header length wrote (by rw [same, ← one]; exact single) unitOf

private theorem unsent_writes {D : Type} {driver : device.Device D} {bare : Bool} {dev dev' : D} {went : iface.Went}
    {entries : List (PublicDeviceEntry D)} {device : List (PublicDeviceCall D)}
    (order : PublicStepOrder driver now bare dev went entries device dev') (unsent : went ≠ .Sent) :
    deviceWrites device = [] := by
  cases order with
  | idle | later | full => rfl
  | inside | sent => exact (unsent rfl).elim

/-- A step whose packets are in no frame left none, and one that wrote a frame left one, of its one call. -/
theorem StepProduced.writes {step : IpStepMade p.ip p.TransportTurn} {dev next : p.D} {entries : List (PublicDeviceEntry p.D)}
    {device : List (PublicDeviceCall p.D)} (made : StepProduced p now step dev entries device next) :
    List.Forall₂ (fun by_ frame => frame.1 = now ∧ WroteBy p now by_ frame.2)
      ((ipCallsFraming step.calls).map (step.kind, ·)) (deviceWrites device) := by
  have none_ {a : List (IpStepKind p.TransportTurn × IpCallAt p.ip)} {b : List (fictionet_core.Time × DeviceTransmitFrame p.D)}
      (x : a = []) (y : b = []) :
      List.Forall₂ (fun by_ frame => frame.1 = now ∧ WroteBy p now by_ frame.2) a b := by rw [x, y]; exact .nil
  cases made with
  | still _ _ quiet => exact none_ (by rw [ipCallsFraming, quiet]; rfl) rfl
  | frame _ _ quiet => exact none_ (by rw [ipCallsFraming, quiet]; rfl) rfl
  | lower ran order made =>
    have keep := made
    cases made with
    | unwritten unsent quiet => exact none_ (by rw [ipCallsFraming, quiet]; rfl) (unsent_writes order unsent)
    | link prepared wrote ran' used emit extent frame =>
      have made := LowerProduced.only keep wrote
      rw [ipCallsFraming_one wrote rfl]
      exact .cons ⟨rfl, rfl, _, _, _, .lower ran order made⟩ .nil
    | ip prepared wrote used fits ran' behind wrapped header carries extent frame =>
      have made := LowerProduced.only keep wrote
      rw [ipCallsFraming_one wrote rfl]
      exact .cons ⟨rfl, rfl, _, _, _, .lower ran order made⟩ .nil
  | transport made =>
    cases made with
    | tcp medium ran order made =>
      have keep := made
      cases made with
      | unwritten unsent quiet => exact none_ (by rw [ipCallsFraming, quiet]; rfl) (unsent_writes order unsent)
      | wrap asked header used length wrote sized single ran' unitOf frame =>
        have made := TurnProduced.only keep single
        rw [ipCallsFraming_one single rfl]
        exact .cons ⟨rfl, rfl, _, _, _, .transport (.tcp medium ran order made)⟩ .nil
      | crossed _ _ _ _ single => exact none_ (by rw [ipCallsFraming, single]; rfl) rfl
    | udp medium ran order made =>
      have keep := made
      cases made with
      | unwritten unsent quiet => exact none_ (by rw [ipCallsFraming, quiet]; rfl) (unsent_writes order unsent)
      | wrap asked header used length wrote sized single ran' unitOf frame =>
        have made := TurnProduced.only keep single
        rw [ipCallsFraming_one single rfl]
        exact .cons ⟨rfl, rfl, _, _, _, .transport (.udp medium ran order made)⟩ .nil
      | crossed _ _ _ _ single => exact none_ (by rw [ipCallsFraming, single]; rfl) rfl

/-- **Each frame has exactly one producer and each producer exactly one frame**, at the same index. -/
theorem StepsProduced.writes {steps : List (IpStepMade p.ip p.TransportTurn)} {dev next : p.D}
    {entries : List (PublicDeviceEntry p.D)} {device : List (PublicDeviceCall p.D)}
    (walk : StepsProduced p now steps dev entries device next) :
    List.Forall₂ (fun by_ frame => frame.1 = now ∧ WroteBy p now by_ frame.2) (stepsWriting steps)
      (deviceWrites device) := by
  induction walk with
  | done => exact .nil
  | nothing _ _ ih => exact ih
  | step made _ ih =>
    have both := List.rel_append made.writes ih
    rw [stepsWriting, List.flatMap_cons, deviceWrites, List.filterMap_append]
    exact both

/-! ## The frames in the raw entries -/

/-- The frame a raw pair of an ask and a send holds: the first `len` octets of what went back. -/
def entryWrites {D : Type} : List (PublicDeviceEntry D) → List (fictionet_core.Time × Nat × List U8)
  | .asked now _ len (some _) (some written) _ :: .sent _ _ :: rest =>
      (now, len.val, written.val.take len.val) :: entryWrites rest
  | _ :: rest => entryWrites rest
  | [] => []

/-- The frames of the calls are those of the raw entries, so every list of calls over the same entries has
the same ones. -/
theorem PublicDeviceOrder.writes {D : Type} {driver : device.Device D} {dev next : D}
    {entries : List (PublicDeviceEntry D)} {device : List (PublicDeviceCall D)}
    (order : PublicDeviceOrder driver dev entries device next) :
    (deviceWrites device).map (fun frame => (frame.1, frame.2.operation.len.val, frame.2.operation.emitted.val)) =
      entryWrites entries := by
  induction order with
  | done => rfl
  | nothing _ _ ih => exact ih
  | received _ _ _ ih => exact ih
  | @noRoom dev _ now len raw back entries calls transmit unavailable rest ih =>
    have skip : entryWrites (.asked now dev len raw raw (back raw) :: entries) = entryWrites entries := by
      cases rest <;> cases raw <;> rfl
    rw [skip]; exact ih
  | @wrote _ _ _ now len buffer emitted written back write entries calls transmit enough length filled send same _ ih =>
    have size : emitted.val.length = len.val := congrArg UScalar.val length
    have fits : len.val ≤ buffer.val.length := enough
    have octets : written.val.take len.val = emitted.val := by
      rw [filled, grantWriteback_val (by change emitted.val.length ≤ buffer.val.length; omega), List.take_left' size]
    change (now, _, _) :: _ = _ :: _
    rw [same, octets]
    exact congrArg _ ih

#print axioms StepsProduced.order
#print axioms StepsProduced.writes
#print axioms PublicDeviceOrder.writes

end StackGlue.Poll

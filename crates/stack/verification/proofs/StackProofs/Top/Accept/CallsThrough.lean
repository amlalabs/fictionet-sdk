import StackProofs.Top.Accept.FinalCall

/-! # What the calls of a program keep

What each call keeps, with all that the join has of it (`CallRan`, or `ListenerTold` for a call on a listener), holds after all the
calls of a program. -/

open Aeneas.Std fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem calls_through {p : PublicProfile} (s : Settings) (n : Nat) {Holds : p.Sockets → List Step → Program → Records → Prop}
    (next : ∀ {iface iface' : p.Iface} {sockets sockets' : p.Sockets} {D : Type} {driver : device.Device D} {device left : D}
      {call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ ⟨iface', left, sockets'⟩} {m next : PublicModel (p.on driver)}
      {seen : List (PublicObservation (p.on driver))} {entries : List (PublicDeviceEntry D)}
      {calls : List (PublicDeviceCall D)} {items : List UdpItem} {done : List Step} {g told : Program} {r : Records} {step : Step},
      call.onListener = false → CallRan codeOffsets s n call m next seen entries calls items g r step →
      TellsOne codeOffsets s r (recordsSeen seen items) g told step →
      DraftAsPlaced (p := p.on driver) sockets' told step.call → Holds sockets done g r →
      Holds sockets' (done ++ [step]) (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items)
        (CallRan.tcpNow g step)) (r.and (recordsSeen seen items)))
    (listener : ∀ {i : p.Iface} {sockets sockets' : p.Sockets} {D : Type} {driver : device.Device D} {device left : D}
      {call : PublicCall (p.on driver) ⟨i, device, sockets⟩ ⟨i, left, sockets'⟩} {done : List Step} {g told : Program}
      {r more : Records} {step : Step}, call.onListener = true →
      Stands codeOffsets s n i sockets g r → AtInterface i step → onListener step.call = true →
      step.read = [] ∧ step.refused = [] ∧ step.wrote = [] → (∀ no ∈ step.messagesRefused, no = []) →
      ListenerTold s n i g r step sockets sockets' told more →
      Holds sockets done g r →
      Holds sockets' (done ++ [step]) (told.after codeOffsets s step (r.and more) more g.tcpNow) (r.and more))
    {iface last : p.Iface} {sockets final : p.Sockets} (calls : ProgramTrace p iface sockets last final) {done : List Step}
    {g : Program} {r : Records} (before : Holds sockets done g r) (stands : Stands codeOffsets s n iface sockets g r) :
    ∃ steps g' r', ProgramSteps (fun _ _ _ => RunStepOf) calls steps ∧ Holds final (done ++ steps) g' r' ∧
      Stands codeOffsets s n last final g' r' := by
  induction calls generalizing done g r with
  | nil iface sockets => exact ⟨[], g, r, .nil iface sockets, by rwa [List.append_nil], stands⟩
  | cons driver call rest ih =>
    cases one : call.onListener with
    | false =>
      obtain ⟨_, _, _, _, _, _, step, _, c, tells, placed⟩ := stands.call_ran call one
      obtain ⟨steps, g', r', listed, holds, stood⟩ := ih (next one c tells placed before) (c.stands one tells placed stands.choose)
      exact ⟨step :: steps, g', r', .cons c.ran listed, by rwa [List.append_cons], stood⟩
    | true =>
      obtain ⟨rfl, step, _, _, ran, at_, on, device_, kept, walk⟩ := stands.listener_ran call one
      obtain ⟨steps, g', r', listed, holds, stood⟩ := ih (listener one stands at_ on device_ kept walk before) (walk.stands on device_)
      exact ⟨step :: steps, g', r', .cons ran listed, by rwa [List.append_cons], stood⟩

#print axioms calls_through

end StackAccept

import StackProofs.Top.Accept.FinalCall

/-! # What the calls of a program keep

What each call keeps, with all that the join has of it (`CallRan`), holds after all the calls of a program
(`calls_through`). `CallReplays.through` is the same for what the records alone say. -/

open Aeneas.Std fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem calls_through {p : PublicProfile} (s : Settings) (n : Nat) {Holds : p.Sockets → List Step → Program → Records → Prop}
    (next : ∀ {iface iface' : p.Iface} {sockets sockets' : p.Sockets} {D : Type} {driver : device.Device D} {device left : D}
      {call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ ⟨iface', left, sockets'⟩} {m next : PublicModel (p.on driver)}
      {seen : List (PublicObservation (p.on driver))} {entries : List (PublicDeviceEntry D)}
      {calls : List (PublicDeviceCall D)} {items : List UdpItem} {done : List Step} {g told : Program} {r : Records} {step : Step},
      CallRan codeOffsets s n call m next seen entries calls items g r step →
      Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step →
      DraftAsPlaced (p := p.on driver) sockets' told step.call → Holds sockets done g r →
      Holds sockets' (done ++ [step]) (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items)
        (CallRan.tcpNow g step)) (r.and (recordsSeen seen items)))
    {iface last : p.Iface} {sockets final : p.Sockets} (calls : ProgramTrace p iface sockets last final) {done : List Step}
    {g : Program} {r : Records} (before : Holds sockets done g r) (stands : Stands codeOffsets s n iface sockets g r) :
    ∃ steps g' r', ProgramSteps (fun _ _ _ => RunStepOf) calls steps ∧ Holds final (done ++ steps) g' r' ∧
      Stands codeOffsets s n last final g' r' := by
  induction calls generalizing done g r with
  | nil iface sockets => exact ⟨[], g, r, .nil iface sockets, by rwa [List.append_nil], stands⟩
  | cons driver call rest ih =>
    obtain ⟨_, _, _, _, _, _, step, _, c, tells, placed⟩ := stands.call_ran call
    obtain ⟨steps, g', r', listed, holds, stood⟩ := ih (next c tells placed before) (c.stands tells placed stands.choose)
    exact ⟨step :: steps, g', r', .cons c.ran listed, by rwa [List.append_cons], stood⟩

#print axioms calls_through

end StackAccept

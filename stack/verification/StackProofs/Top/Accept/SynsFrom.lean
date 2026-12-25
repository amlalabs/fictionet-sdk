import StackProofs.Top.Accept.DialSynGiven
import StackProofs.Top.Accept.DialsTold
import StackProofs.Top.Accept.SettingsOnlyAsked
import StackProofs.Top.Accept.StationStill

/-! # The station that the SYNs come from

`SynsFrom s state g`: on Ethernet each SYN that went since the program last set the hardware address has the address of
Link as its source. The start has it and every call keeps it (`SynsFrom.kept`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

def SynsFrom (s : Settings) (state : p.State) (g : Program) : Prop :=
  s.medium = .Ethernet → ∀ x ∈ g.sent.drop g.moved, ∀ flow seq, CarriesSyn s.medium x.2 flow seq →
    (x.2.drop 6).take 6 = state.ifaceState.stack.link.address.val

theorem SynsFrom.start (s : Settings) (state : p.State) :
    SynsFrom s state { limit := s.receiveLimit, now := s.started } :=
  fun _ _ inside => nomatch inside

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p} {o : Offsets} {s : Settings}
  {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
  {items : List UdpItem} {g told : Program} {r more : Records} {step : Step}

/-- The call that sets the address writes no frame. -/
private theorem setter_writes_none (shown : StepOf call step) {address : Option (Std.Array U8 6#usize)} {answer : Bool}
    (sets : step.call = .hardware address answer) : step.wrote = [] := by
  obtain ⟨_, -, -, device⟩ := shown.device
  rw [shown.said] at sets
  cases call <;> first | cases sets; done | exact device.2.2

/-- **Every call keeps it.** -/
theorem SynsFrom.kept (syns : SynsFrom s before g) (medium : s.medium = m.base.medium)
    (reached : PublicReached p before m) (low : call.LowerShown seen)
    (ordered : call.Ordered m next seen entries calls) (there : PublicReached p after next) (ran : RunStepOf call step)
    (tells : Tells o s (r.and more) more g told step) (tcpNow : Nat) :
    SynsFrom s after (told.after o s step (r.and more) more tcpNow) := by
  intro ethernet x inside flow seq carries
  obtain ⟨-, went, -⟩ := tells.dials
  simp only [Program.after, went] at inside
  split at inside
  next sets =>
    rw [setter_writes_none ran.shown sets] at inside
    simp at inside
  next other =>
    have still : ∀ address, .directSetAddress address ∉ PublicObservation.linkSteps seen := fun address here => by
      obtain ⟨_, sets, -⟩ := (StackAcceptJoin.link_setting_asked low _ here).1 address rfl
      exact other _ (ran.shown.said.trans sets)
    rw [tells.moved, List.drop_append] at inside
    rw [station_still reached there ordered.valid.follows still (medium ▸ ethernet)]
    rcases List.mem_append.mp inside with old | new
    · exact syns ethernet x old flow seq carries
    · obtain ⟨frame, wrote, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop new)
      rw [medium] at carries
      obtain ⟨_, _, _, within, follows, at_, source⟩ :=
        syn_source ordered ran wrote carries (medium ▸ ethernet)
      rw [source, station_still reached at_ follows (fun address here => still address ?_) (medium ▸ ethernet)]
      exact ((within.sublist.filterMap _).subset here :)

#print axioms SynsFrom.kept

end StackAccept

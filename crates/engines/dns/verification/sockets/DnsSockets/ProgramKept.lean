import DnsEngine.Top.Loaded.Returns
import DnsSockets.Program

/-! # What the documented program keeps

It loads nothing while it answers, so after each call its server has the same loads (`Documented.loads`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsLoaded
open StackAccept (ProgramCall Step)

set_option autoImplicit false

namespace DnsSockets

variable {S : Type} {server : Calls S} {service : Service}

/-- What a program loaded came by its calls. -/
theorem reached_of_given {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S} (loaded : Given server limits udp loads s) :
    Reached server s := by
  induction loaded with
  | made made => exact .made made
  | zone _ origin call before | zoneRefused _ origin call before => exact .zone before origin call
  | record _ _ owner call before | recordRefused _ owner call before => exact .record before owner call
  | blocked _ isName call before | blockRefused _ isName call before => exact .blocked before isName call
  | answered _ call before => exact .answered before call
  | truncated _ call before => exact .truncated before call
  | served _ call before => exact .served before call

theorem Documented.loads {limits : responder.Limits} {udp : Nat} {loads : Loads} {doing doing' : Doing S} {call : ProgramCall}
    (may : Documented server service doing call doing') (loaded : Given server limits udp loads doing.server) :
    Given server limits udp loads doing'.server := by
  cases may with
  | query _ _ _ _ ran | noReply _ _ _ _ ran => exact .answered loaded ran
  | serve _ _ _ _ _ ran => exact .served loaded ran
  | _ => exact loaded

theorem Follows.none {program : Program S} {start doing : Doing S} (follows : Follows program start [] doing) : doing = start := by
  generalize is : [] = steps at follows
  cases follows with
  | nil => rfl
  | next => simp at is

/-- The last call of a program. -/
theorem Follows.last {program : Program S} {start doing' : Doing S} {steps : List Step} {step : Step}
    (follows : Follows program start (steps ++ [step]) doing') : ∃ doing, Follows program start steps doing ∧ program doing step.call doing' := by
  generalize is : steps ++ [step] = all at follows
  cases follows with
  | nil => simp at is
  | next before may =>
    obtain ⟨rfl, last⟩ := List.append_inj' is rfl
    obtain rfl := List.singleton_inj.mp last
    exact ⟨_, before, may⟩

end DnsSockets

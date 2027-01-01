import DnsEngine.Effect.Resolver.Wakes
import DnsEngine.Lemmas.Resolver.Story.Below
import DnsEngine.Lemmas.Resolver.Story.Given
import DnsEngine.Lemmas.Resolver.Story.New
import DnsEngine.Top.Resolver.Returns

/-! # Every run of a resolver keeps the rules -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type}

/-- Every resolver that a program can have agrees with a run of its calls. -/
theorem Ran.agrees {mem : resolver.Memory M L S T C R D P} (lawful : MemoryLawful mem)
    {b : builder.Builder A} (sound : SettingsOk b) {did : List Did}
    {r : resolver.Resolver M L S T C R D P} (ran : Ran mem b did r)
    (named : ∀ asked answer, Did.above (.Lookup asked) answer ∈ did →
      DnsResponderRun.NameOk asked.question.name) :
    ∃ run t, Shows b.addresses did run ∧ TablesOf mem r t ∧ Shape r t ∧
      Agrees b sound r t run none := by
  induction ran with
  | built now arenas r call =>
    obtain ⟨t, tables, shape⟩ := build_in_shaped lawful b now arenas call
    exact ⟨_, t, .built now, tables, shape, agrees_new lawful call tables⟩
  | call before did r r' _ call ih =>
    obtain ⟨run, t, shows_, tables, shape, agrees⟩ := ih fun asked answer mem =>
      named asked answer (List.mem_append_left _ mem)
    cases call with
    | step now taken call =>
      obtain ⟨_, _, call', t', tables', shape'⟩ := step_returns lawful ⟨t, tables, shape⟩ now
      cases ok_inj (call.symm.trans call')
      exact ⟨_, t', shows_.step _ _ now taken, tables', shape',
        agrees.clock lawful tables tables' call⟩
    | reply now route octets msg m read taken call =>
      obtain ⟨_, _, call', t', tables', shape'⟩ :=
        have ⟨⟨_, _, is_⟩, _⟩ := read
        take_below_returns lawful ⟨t, tables, shape⟩ now route is_
      cases ok_inj (call.symm.trans call')
      have agrees := agrees.below lawful tables tables' shape read call
      cases taken with
      | Err => exact ⟨run, t', shows_.late _ _ now route octets m, tables', shape', agrees⟩
      | Ok taken =>
        obtain ⟨seen, shown, agrees⟩ := agrees
        exact ⟨_, t', shows_.reply _ _ now route octets m taken seen shown, tables', shape', agrees⟩
    | above input answer call =>
      have named : ∀ asked, input = .Lookup asked →
          DnsResponderRun.NameOk asked.question.name := by
        rintro asked rfl
        exact named asked answer (by simp)
      obtain ⟨_, _, call', t', tables', shape'⟩ :=
        take_above_returns lawful ⟨t, tables, shape⟩ input named
      cases ok_inj (call.symm.trans call')
      obtain ⟨seen, shown, agrees⟩ := agrees.above lawful tables tables' shape
        (fun asked is_ => (named asked is_).imp fun _ is_ =>
          ⟨is_.valid, DnsQueryWire.nameOf_eq is_⟩) call
      exact ⟨_, t', shows_.above _ _ input answer seen shown, tables', shape', agrees⟩
    | give output call =>
      obtain ⟨_, _, call', t', tables', shape'⟩ := give_returns lawful ⟨t, tables, shape⟩
      cases ok_inj (call.symm.trans call')
      obtain ⟨seen, shown, agrees⟩ := agrees.gives lawful tables tables' shape call
      exact ⟨_, t', shows_.give _ _ output seen shown, tables', shape', agrees⟩

/-- Whatever a program calls, and whatever comes from the network, each query of the
resolver keeps `SentOk`, each lookup `LookupOk`, and the closes keep `ClosesOk`. The one thing
asked of the program is that the names it asks for are valid, as every `Name` a program can have
is (`Top/Responder/Names.lean`). -/
theorem resolver_rfc (mem : resolver.Memory M L S T C R D P) (lawful : MemoryLawful mem)
    (b : builder.Builder A) (sound : SettingsOk b) (did : List Did)
    (r : resolver.Resolver M L S T C R D P) (ran : Ran mem b did r)
    (named : ∀ asked answer, Did.above (.Lookup asked) answer ∈ did →
      DnsResponderRun.NameOk asked.question.name) :
    ∃ run, Shows b.addresses did run ∧ SendsOk (hostOf b) run ∧
      LookupsOk (settingsOf b sound) run ∧ ClosesOk (settingsOf b sound) run := by
  obtain ⟨run, _, shows_, -, -, agrees⟩ := ran.agrees lawful sound named
  exact ⟨run, shows_, agrees.sends, agrees.book.lookups, agrees.closes⟩

/-- `now` gives the last reading of the clock that the resolver took, in whole milliseconds. -/
theorem now_rfc (mem : resolver.Memory M L S T C R D P) (lawful : MemoryLawful mem)
    (b : builder.Builder A) (sound : SettingsOk b) (did : List Did)
    (r : resolver.Resolver M L S T C R D P) (ran : Ran mem b did r)
    (named : ∀ asked answer, Did.above (.Lookup asked) answer ∈ did →
      DnsResponderRun.NameOk asked.question.name) :
    ∃ run now, Shows b.addresses did run ∧ resolver.Resolver.impl.now mem r = ok now ∧
      now.micros.val = timeAt run run.length * 1000 := by
  obtain ⟨run, t, shows_, tables, shape, agrees⟩ := ran.agrees lawful sound named
  obtain ⟨now, call⟩ := now_returns ⟨t, tables, shape⟩
  exact ⟨run, now, shows_, call, agrees.time ▸ now_ok call shape.now.2⟩

end DnsResolver

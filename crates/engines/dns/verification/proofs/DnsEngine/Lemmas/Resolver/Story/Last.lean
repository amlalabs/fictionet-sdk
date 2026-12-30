import DnsEngine.Lemmas.Resolver.Story.Other

/-! # The last event of a lookup -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run : List Event} {h a : Nat} {request : Request}
  {path : Path} {x : Held}

/-- The lookup ended, and its handle is free. -/
theorem Kept.ended (kept : Kept set run h a request path) (known : Known run h a request path)
    {used : Option Dns.Message} {result : Dns.Resolver.Result}
    (fails : used = none → result = .temporaryFailure ∧
      MayFail set run h a request (path.since a run.length) run.length)
    (tells : ∀ r, used = some r → Told run h a request path r result) :
    Kept set (run ++ [.ended h used result]) h a request path := by
  have same := Same.append run [Event.ended h used result]
  have young := known.young
  have place : PlaceOk set (run ++ [.ended h used result]) h a request path run.length := {
    asks := fun route s sent => by simp at sent
    ends := ⟨fun goes => by simp [GoesOn] at goes, fun spends => by simp at spends⟩
    fails := fun result' ended => by
      simp only [List.getElem?_concat_length, Option.some.injEq, Event.ended.injEq] at ended
      obtain ⟨-, none_, rfl⟩ := ended
      exact (fails none_).imp_right (same.mayFail le_rfl young.le)
    tells := fun r result' ended => by
      simp only [List.getElem?_concat_length, Option.some.injEq, Event.ended.injEq] at ended
      obtain ⟨-, some_, rfl⟩ := ended
      obtain ⟨p, j, route, s, after, before, use, -, -, -, right⟩ := tells r some_
      exact ⟨⟨j, after, before, same.uses before use⟩, right⟩ }
  simpa using kept.snoc (next := []) (fun _ => {
    steps := by simp
    follows := fun p r t use => by
      obtain ⟨_, _, ⟨-, -, -, ⟨_, got, -⟩, -⟩, -⟩ := use.reply
      simp at got
    avoids := by simp
    place }) fun _ => rfl

theorem Lapsed.mayFail (lapsed : Lapsed set run h a request) (b : Nat) :
    MayFail set run h a request b run.length :=
  lapsed.imp_right (.imp_right (.imp_right (.imp_right .inl)))

/-- The program is told how a lookup ended. -/
theorem Done.ended {why : Failure} (kept : Kept set run h a request path)
    (done : Done set run h a request path x why) : ∃ used,
    Kept set (run ++ [.ended h used (resultOf why)]) h a request path ∧
      (¬ FromReply why ∧ used = none ∨ FromReply why ∧ ∃ r, used = some r ∧
        ∃ route octets, .received route r octets ∈ run) := by
  rcases done.cause with ⟨own, lapsed⟩ | ⟨from_, r, told⟩
  · refine ⟨none, kept.ended done.known (fun _ => ⟨?_, lapsed.mayFail _⟩) nofun,
      .inl ⟨own, rfl⟩⟩
    cases why <;> simp [FromReply] at own <;> rfl
  · refine ⟨some r, kept.ended done.known nofun fun _ is_ => by cases is_; exact told,
      .inr ⟨from_, r, rfl, ?_⟩⟩
    obtain ⟨p, j, route, s, -, -, -, ⟨-, -, -, ⟨octets, got, -⟩, -⟩, -⟩ := told
    exact ⟨route, octets, List.mem_of_getElem? got⟩

end DnsResolver

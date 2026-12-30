import DnsEngine.Lemmas.Resolver.Story.Now

/-! # No server is left to ask -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run : List Event} {h a : Nat} {request : Request}
  {path : Path} {x : Held} {ps : List Nat} {sends : U32}

/-- While a server may be asked, one is the next. -/
private theorem none_askable (short : x.servers.length ≤ Usize.max)
    (prefers : ∀ place, x.row.preferred = some place →
      ∃ s, x.servers[place.val]? = some s ∧ askable x.row.tcp sends s = true)
    (none_ : ∀ k s, ¬ Next x.row x.servers sends k s) :
    ∀ s ∈ x.servers, askable x.row.tcp sends s = false := by
  by_contra some_
  simp only [not_forall, Bool.not_eq_false] at some_
  obtain ⟨s, mem, may⟩ := some_
  cases preferred : x.row.preferred with
  | some place =>
    obtain ⟨s, at_, may⟩ := prefers place preferred
    exact none_ place s ⟨at_, List.mem_filter.2 ⟨List.mem_of_getElem? at_, may⟩, by rw [preferred]⟩
  | none =>
    have next : ∃ s ∈ x.servers.filter (askable x.row.tcp sends),
        Dns.Resolver.NextAddressRecommended (endpoints (x.servers.filter (askable x.row.tcp sends)))
          (endpoints (x.servers.filter (·.tried))) epOf(s.remote) := by
      by_cases all : ∀ e ∈ endpoints (x.servers.filter (askable x.row.tcp sends)),
          e ∈ endpoints (x.servers.filter (·.tried))
      · have mem := List.mem_filter.2 ⟨mem, may⟩
        exact ⟨s, mem, List.mem_map_of_mem mem, .inr all⟩
      · simp only [not_forall] at all
        obtain ⟨_, mem, fresh⟩ := all
        obtain ⟨s, mem', rfl⟩ := List.mem_map.1 mem
        exact ⟨s, mem', mem, .inl fresh⟩
    obtain ⟨s, mem, next⟩ := next
    obtain ⟨k, inside, at_⟩ := List.getElem_of_mem (List.mem_of_mem_filter mem)
    have fits : k < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    refine none_ (UScalar.ofNatCore k fits) s ⟨?_, mem, by rw [preferred]; exact next⟩
    rw [UScalar.ofNatCore_val_eq, List.getElem?_eq_getElem inside, at_]

/-- A lookup that is due and has no server to ask next has asked each as often as set, or got
a fault from it. -/
theorem Going.no_servers (going : Going set opened run h a request path x ps)
    (waited : Waited set run h a request.question run.length) (fits : set.sends = sends.val)
    (short : x.servers.length ≤ Usize.max)
    (prefers : ∀ place, x.row.preferred = some place →
      ∃ s, x.servers[place.val]? = some s ∧ askable x.row.tcp sends s = true)
    (none_ : ∀ k s, ¬ Next x.row x.servers sends k s) :
    MayFail set run h a request (path.since a run.length) run.length := by
  refine .inr (.inr (.inr ⟨waited, .inr fun server wanted => ?_⟩))
  obtain ⟨s, mem, rfl, failed⟩ := going.serving.servers server wanted
  have asked := none_askable short prefers none_ s mem
  have counted := going.counted s mem
  have tcp := going.tcp
  unfold askable at asked
  cases removed : s.removed
  · refine .inl ?_
    cases way : x.row.tcp <;> simp [removed, way] at asked tcp
    · refine (counted.1.mono le_rfl (count' := set.sends) (by omega)).imp fun places => ?_
      rintro ⟨apart, enough, all⟩
      refine ⟨apart, enough, fun k mem => (all k mem).imp_right ?_⟩
      rintro ⟨after, route, s, sent, goes, over⟩
      exact ⟨after, route, s, sent, goes, over.trans (iff_of_false id tcp)⟩
    · refine (counted.2.mono le_rfl (count' := set.sends) (by omega)).imp fun places => ?_
      rintro ⟨apart, enough, all⟩
      refine ⟨apart, enough, fun k mem => (all k mem).imp_right ?_⟩
      rintro ⟨after, route, s, sent, goes, over⟩
      exact ⟨after, route, s, sent, goes, over.trans (iff_of_true trivial tcp)⟩
  · exact .inr (failed removed)

end DnsResolver

import DnsEngine.Effect.Resolver.Gives
import DnsEngine.Lemmas.Resolver.Story.Agrees
import DnsEngine.Lemmas.Resolver.Story.Last
import DnsEngine.Lemmas.Resolver.Story.NoServers

/-! # The end of a lookup agrees with the run -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type} {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables}
  {b : builder.Builder A} {ok_ : SettingsOk b} {run : List Event}

/-- Why the resolver may give up the lookup `x` at `now`: it has ended, it is over, or it is due
and has no server to ask. -/
def Fails (now : U64) (sends : U32) (x : Held) (why : Failure) : Prop :=
  x.row.state = .Ended why ∨ x.row.state = .Live ∧ (lookup.over x.row now = ok (some why) ∨
    x.row.next.val ≤ now.val ∧ why = .NoServers ∧ x.servers.length ≤ Usize.max ∧
      ∀ k s, ¬ Next x.row x.servers sends k s)

theorem Stands.fails {set : Settings} {opened h a : Nat} {request : Request} {x : Held} {now : U64}
    {sends : U32} {why : Failure} (stands : Stands set opened run h a request x)
    (time : timeAt run run.length = opened + now.val) (fits : set.sends = sends.val)
    (prefers : x.row.state = .Live → ∀ place, x.row.preferred = some place →
      ∃ s, x.servers[place.val]? = some s ∧ askable x.row.tcp sends s = true)
    (fails : Fails now sends x why) : ∃ used path,
      Kept set (run ++ [.ended h used (resultOf why)]) h a request path ∧
        (¬ FromReply why ∧ used = none ∨ FromReply why ∧ ∃ r, used = some r ∧
          ∃ route octets, .received route r octets ∈ run) := by
  obtain ⟨path, kept, ⟨ps, going⟩ | ⟨why', done⟩⟩ := stands
  · rcases fails with ended | ⟨live, over | ⟨due, rfl, short, none_⟩⟩
    · cases ended.symm.trans going.state
    · rcases going.aged time ⟨some why, over, rfl⟩ with going | ⟨why', done⟩
      · cases going.state
      · cases done.state
        exact (done.ended kept).imp fun _ both => ⟨path, both⟩
    · exact ⟨none, path, kept.ended going.known (fun _ => ⟨rfl, going.no_servers
        (going.next.waited time due) fits short (prefers live) none_⟩) nofun,
        .inl ⟨by simp [FromReply], rfl⟩⟩
  · rcases fails with ended | ⟨live, -⟩
    · cases ended.symm.trans done.state
      exact (done.ended kept).imp fun _ both => ⟨path, both⟩
    · cases live.symm.trans done.state

/-- `give` tells the end of a lookup. -/
theorem Agrees.fails (agrees : Agrees b ok_ r t run none) (keeps : Keeps r r' t t')
    (now : r'.now = r.now) (draw : r'.draw = r.draw) (connections : t'.connections = t.connections)
    {slot : Usize} {x : Held} (at_ : t.held r.settings slot = some x)
    (alone : OnlyAt r.settings t t' slot (x.become .Free)) {why : Failure}
    (fails : Fails r.now r.settings.sends_per_server x why) :
    ∃ seen, ShowsGive run (some (.Failed x.row.handle why)) seen ∧
      Agrees b ok_ r' t' (run ++ seen) none := by
  have used : x.row.state ≠ .Free := by rcases fails with is_ | ⟨is_, -⟩ <;> simp [is_]
  obtain ⟨a, request, stands⟩ := agrees.book.stories slot x at_ used
  obtain ⟨told, path, kept, from_⟩ := stands.fails agrees.time agrees.built.fits.sends
    (agrees.sound slot x at_ used).prefers fails
  refine ⟨[.ended x.row.handle.val told (resultOf why)], ?_,
    (agrees.leaves keeps now draw connections at_ used alone).ends (.inr ⟨_, _, rfl⟩)
      stands.known.1 stands.known.2 kept.ok⟩
  rcases from_ with ⟨own, rfl⟩ | ⟨from_, m, rfl, route, octets, got⟩
  · cases why <;> first | rfl | simp [FromReply] at own
  · rcases from_ with rfl | rfl | rfl <;> exact ⟨route, m, octets, got, rfl⟩

end DnsResolver

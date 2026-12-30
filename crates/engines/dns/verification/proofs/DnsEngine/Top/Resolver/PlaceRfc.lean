import DnsEngine.Top.Resolver.Calls
import DnsEngine.Top.Resolver.Places

/-! # The resolver gives up a connection only for a place -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables}

/-- What the resolver may close after lookups waited, it could close before. -/
private theorem Waits.mayClose (waits : Waits r r' t t') {key : U64}
    (may : MayClose r'.settings t' r'.now key) : MayClose r.settings t r.now key := by
  simp only [MayClose, Unconnected, waits.settings, waits.now, waits.connections] at may ⊢
  have on {slot : Usize} {x : Held} (at_ : t.held r.settings slot = some x) :
      ∃ next, t'.held r.settings slot = some { x with row := { x.row with next } } :=
    let ⟨_, at', next, _, _, is_⟩ := waits.held.at at_
    ⟨next, is_ ▸ at'⟩
  obtain ⟨conn, mem, why⟩ := may
  refine ⟨conn, mem, why.imp_right fun ⟨link, unused, rest⟩ => ⟨link, mt ?_ unused,
    rest.imp (mt ?_) fun ⟨full, slot, x', at', live, tcp, due, asks, none_⟩ => ?_⟩⟩
  · rintro ⟨slot, x, at_, live, tcp, way⟩
    exact (on at_).elim fun _ at' => ⟨slot, _, at', live, tcp, way⟩
  · rintro ⟨slot, x, at_, live, tcp, way⟩
    exact (on at_).elim fun _ at' => ⟨slot, _, at', live, tcp, way⟩
  · obtain ⟨x, at_, next, more, -, rfl⟩ := waits.held.back at'
    exact ⟨full, slot, x, at_, live, tcp, more.trans due, asks, none_⟩

/-- RFC 7766 6.2.3: a connection that a lookup can still use is closed only when a lookup needs its
place. -/
theorem place_rfc (mem : resolver.Memory M L S T C R D P) (lawful : MemoryLawful mem)
    (b : builder.Builder A) (sound : SettingsOk b) :
    MakesPlace mem b (resolver.Resolver.give mem) := by
  intro did r r' key ran named gives
  obtain ⟨_, t, -, tables, shape, -⟩ := ran.agrees lawful sound named
  obtain ⟨_, _, call, t', tables', -⟩ := give_returns lawful ⟨t, tables, shape⟩
  cases ok_inj (gives.symm.trans call)
  obtain ⟨_, _, _, _, _, _, none_, -⟩ | ⟨-, r₁, t₁, -, -, waits, -, -, -, -, -, may⟩ :=
    give_ok lawful tables tables' shape gives
  · cases none_
  · exact ⟨t, tables, waits.mayClose may⟩

end DnsResolver

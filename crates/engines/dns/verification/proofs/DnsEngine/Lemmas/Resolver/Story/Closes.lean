import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Lemmas.Resolver.Story.Agrees
import DnsEngine.Record.Resolver.Blocked

/-! # A connection that is not in use is idle -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type} {r : resolver.Resolver M L S T C R D P} {t : Tables}
  {b : builder.Builder A} {ok_ : SettingsOk b} {run : List Event}

theorem Shape.apart (shape : Shape r t) {slot : Usize} {x : Held}
    (at_ : t.held r.settings slot = some x) : (endpoints x.servers).Nodup := by
  obtain ⟨row, there, rfl⟩ := Option.map_eq_some_iff.1 at_
  exact (shape.rows slot row there).apart

/-- While no lookup is over, a connection that is not in use has no reply to come, and no lookup
has a query for it. -/
theorem Agrees.idle (agrees : Agrees b ok_ r t run none) (shape : Shape r t) {key : U64}
    {remote : fictionet_core.addresses.Endpoint}
    (goes : GoesTo run run.length epOf(remote) (.tcp key.val))
    (inTime : ∀ slot x, t.held r.settings slot = some x → x.row.state ≠ .Free →
      x.row.state = .Live ∧ r.now.val < x.row.deadline.val)
    (unused : ¬ InUse r.settings t r.now key remote) :
    NoneOutstanding (settingsOf b ok_) run run.length key.val ∧
      NonePending run run.length key.val := by
  have found : ∀ a h request, run[a]? = some (.asked h request) → Live run h a run.length →
      ∃ slot x path ps, t.held r.settings slot = some x ∧
        Going (settingsOf b ok_) r.opened.val run h a request path x ps := by
    intro a h request asked live
    obtain ⟨slot, x, at_, used, rfl⟩ := (agrees.book.known a h request asked live).resolve_left nofun
    obtain ⟨a', request', path, -, ⟨ps, going⟩ | ⟨why, done⟩⟩ := agrees.book.stories slot x at_ used
    · have known := going.known
      obtain rfl := agrees.book.lookups.one asked known.asked live known.live
      cases asked.symm.trans known.asked
      exact ⟨slot, x, path, ps, at_, going⟩
    · cases (inTime slot x at_ used).1.symm.trans done.state
  have fits := agrees.built.fits (ok_ := ok_)
  constructor
  · intro a h request p s asked live after before sent
    obtain ⟨slot, x, path, ps, at_, going⟩ := found a h request asked live
    refine (going.flying.gone p _ s after sent).imp_left fun mem => ?_
    obtain ⟨flight, mem, -, time, ⟨_, -, sent', -⟩, -⟩ := pairs_mem going.flying.flights mem
    have way : flight.route = .Tcp key := by
      have same := (Event.sent.inj (Option.some.inj (sent'.symm.trans sent))).2.1
      cases route : flight.route <;> rw [route] at same
      · cases same
      · exact congrArg _ (UScalar.eq_of_val_eq (Route.tcp.inj same))
    by_contra early
    refine unused ⟨slot, x, at_, going.state, (going.flying.ways flight mem).1 ⟨key, way⟩,
      .inr ⟨flight, mem, way, ?_⟩⟩
    rw [agrees.time, time, fits.tcpWait] at early
    omega
  · intro a h request c server asked live after before connect goes'
    obtain ⟨slot, x, path, ps, at_, going⟩ := found a h request asked live
    refine (going.pending c server after connect).resolve_left fun asks => unused ?_
    obtain ⟨tcp, k, s, next, same⟩ := (stillAsks_iff fits.sends (shape.apart at_)).1 asks
    exact ⟨slot, x, at_, going.state, tcp,
      .inl ⟨k, s, next, (DnsEngineConfig.endpoint_inj _ _).1 (same.trans (goes'.unique goes))⟩⟩

end DnsResolver

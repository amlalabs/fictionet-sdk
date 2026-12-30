import DnsEngine.Lemmas.Resolver.Story.Above
import DnsEngine.Lemmas.Resolver.Story.Asked
import DnsEngine.Lemmas.Resolver.Story.Fails

/-! # What `give` gives agrees with the run -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables} {b : builder.Builder A}
  {ok_ : SettingsOk b} {run : List Event}

/-- Lookups that wait on show nothing. -/
private theorem Agrees.waits (agrees : Agrees b ok_ r t run none) (waits : Waits r r' t t') :
    Agrees b ok_ r' t' run none :=
  agrees.same waits.toKeeps waits.now
    (agrees.book.tables (waits.held.imp fun _ _ _ _ later => .of later.stays fun _ _ _ _ => id)
      (agrees.book.ways.fewer (waits.held.imp fun _ _ _ _ ⟨_, _, is_⟩ => by
        subst is_; exact .refl _)) nofun)
    (fun _ mem _ _ => waits.connections ▸ mem)
    (fun _ is_ => waits.draw.elim (fun same => same ▸ is_) fun none_ => by rw [none_] at is_; cases is_)
    (waits.held.keep agrees.sound fun _ _ later used =>
      ⟨by obtain ⟨_, _, rfl⟩ := later; exact used, fun sound => sound.later later⟩)

/-- `give` shows what it gives. -/
theorem Agrees.gives (agrees : Agrees b ok_ r t run none) (lawful : MemoryLawful mem)
    (tables : TablesOf mem r t) (tables' : TablesOf mem r' t') (shape : Shape r t)
    {out : Option Output} (call : resolver.Resolver.give mem r = ok (out, r')) :
    ∃ seen, ShowsGive run out seen ∧ Agrees b ok_ r' t' (run ++ seen) none := by
  rcases give_ok lawful tables tables' shape call with
    ⟨slot, x, why, at_, -, over, rfl, keeps, now, draw, conns, alone⟩ |
      ⟨noneOver, r₁, t₁, tables₁, shape₁, waits, keeps, now, gave⟩
  · exact agrees.fails keeps now draw conns at_ alone
      (over.imp_right fun ⟨live, over⟩ => ⟨live, .inl over⟩)
  have agrees₁ := agrees.waits waits
  have goesOn : ∀ slot x, t₁.held r₁.settings slot = some x → x.row.state ≠ .Free →
      (x.row.state = .Live ∧ r₁.now.val < x.row.deadline.val) ∧
        ¬ (x.row.remaining.val = 0 ∧ x.row.next.val ≤ r₁.now.val) := fun slot x at_ used => by
    rw [waits.settings] at at_
    obtain ⟨y, at', next, later, rfl⟩ := waits.held.back at_
    obtain ⟨live, goes⟩ := (noneOver slot y at').resolve_left used
    obtain ⟨_, is_, -, -, none_, -⟩ := over_rfc y.row r.now live
    cases ok_inj (goes.symm.trans is_)
    obtain ⟨time, work⟩ := none_.1 rfl
    rw [waits.now]
    exact ⟨⟨live, time⟩, fun ⟨none_, due⟩ => work ⟨none_, later.trans due⟩⟩
  have inTime := fun slot x at_ used => (goesOn slot x at_ used).1
  cases out with
  | none =>
    subst gave
    cases tables₁.unique tables'
    exact ⟨_, rfl, agrees₁.alike keeps rfl rfl (fun _ mem _ _ => mem) (by simp) (by simp)
      (agrees₁.book.passes (fun _ => ⟨by simp, by simp, by simp, by simp [Frees]⟩) (by simp)
        ⟨fun _ => inTime, fun _ _ _ _ _ _ _ _ _ _ got => (nomatch got), by simp [timeAt_snoc]⟩
        agrees₁.time (.refl .refl)
        agrees₁.book.ways) agrees₁.sound (by simp)⟩
  | some out =>
  cases out with
  | Close key =>
    obtain ⟨draw, opened, forgot⟩ := gave
    exact ⟨_, rfl, agrees₁.closed keeps now draw opened forgot⟩
  | Failed handle why =>
    obtain ⟨slot, x, _, at_, live, due, alone, rfl, rfl, none_, rfl, draw, conns⟩ := gave
    refine agrees₁.fails keeps now draw conns at_ alone (.inr ⟨live, .inr ⟨due, rfl, ?_, none_⟩⟩)
    obtain ⟨row, -, rfl⟩ := Option.map_eq_some_iff.1 at_
    have := t₁.servers.property
    simp only [Tables.serversOf, List.length_take, List.length_drop]
    omega
  | Connect handle _ _ =>
    obtain ⟨slot, x, _, at_, live, due, alone, rfl, draw, opened, left, less, rfl⟩ := gave
    refine ⟨_, rfl, agrees₁.spends keeps now draw opened at_ live less le_rfl alone (.inl ⟨rfl, ?_⟩)
      fun _ => inTime⟩
    have := (goesOn slot x at_ (by simp [live])).2
    omega
  | Query handle route id question opt =>
    obtain ⟨slot, x, x', at_, live, due, alone, server, flight, wait, may, rfl, rfl, rfl, rfl,
      cased, is_, sent, draw, conns⟩ := gave
    refine ⟨_, rfl, agrees₁.sent shape₁ keeps now draw conns at_ live alone may sent ?_ inTime⟩
    rw [is_] at cased ⊢
    exact ⟨question.name, cased, rfl⟩

end DnsResolver

import DnsEngine.Lemmas.Resolver.Story.Above
import DnsEngine.Lemmas.Resolver.Story.Asked
import DnsEngine.Lemmas.Resolver.Story.Closes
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
      (agrees.book.ways.fewer (waits.held.imp fun _ _ _ _ ⟨_, _, _, is_⟩ => by
        subst is_; exact .refl _)) nofun)
    (waits.connections ▸ agrees.connections)
    (fun _ is_ => waits.draw.elim (fun same => same ▸ is_) fun none_ => by rw [none_.1] at is_; cases is_)
    (waits.held.keep agrees.sound fun _ _ later used =>
      ⟨by obtain ⟨_, _, _, rfl⟩ := later; exact used, fun sound => sound.later later⟩)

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
      x.row.state = .Live ∧ r₁.now.val < x.row.deadline.val ∧
        (0 < x.row.remaining.val ∨ r₁.now.val < x.row.next.val) := fun slot x at_ used =>
    let ⟨live, goes⟩ := (noneOver.waits waits slot x at_).resolve_left used
    ⟨live, (goes_iff live).1 goes⟩
  have inTime := fun slot x at_ used => (goesOn slot x at_ used).imp_right And.left
  cases out with
  | none =>
    obtain ⟨rfl, -⟩ := gave
    cases tables₁.unique tables'
    exact ⟨_, rfl, agrees₁.alike keeps rfl rfl (agrees₁.connections.passes (by simp)) (by simp)
      (agrees₁.book.passes (fun _ => ⟨by simp, by simp, by simp, by simp [Frees]⟩) (by simp)
        ⟨fun _ => inTime, fun _ _ _ _ _ _ _ _ _ _ got => (nomatch got), by simp [timeAt_snoc]⟩
        agrees₁.time (.refl .refl)
        agrees₁.book.ways) agrees₁.sound (by simp)⟩
  | some out =>
  cases out with
  | Close key =>
    obtain ⟨draw, frees, forgot, conn, mem, why⟩ := gave
    obtain ⟨own, has, puts⟩ := frees agrees₁.connections.distinct
    have ok := agrees₁.connections.each conn mem
    have links := agrees₁.connections.frees puts
    have gone := agrees₁.connections.gone puts has
    have links' := links.snoc (e := .close key.val) fun other mem own => ⟨fun _ => by simp,
      fun link => ⟨fun same => gone other mem
        (UScalar.eq_of_val_eq (Event.close.inj same) ▸ .inr link), by simp⟩⟩
    have may : Closable (settingsOf b ok_) run key.val :=
      why.imp (ok.aborted key) fun ⟨link, unused, _⟩ =>
        ⟨ok.opened key link, agrees₁.idle shape₁ (ok.goes key link) inTime unused⟩
    have closed := (agrees₁.tells links' (.inr ⟨rfl, may⟩)).closed (t' := t') { keeps with } now draw
      links' (fun other mem link => gone other mem (.inl link)) forgot
    exact ⟨_, rfl, by simpa using closed⟩
  | Failed handle why =>
    obtain ⟨slot, x, _, at_, live, due, alone, rfl, rfl, none_, rfl, draw, conns⟩ := gave
    refine agrees₁.fails keeps now draw conns at_ alone (.inr ⟨live, .inr ⟨due, rfl, ?_, none_⟩⟩)
    obtain ⟨row, -, rfl⟩ := Option.map_eq_some_iff.1 at_
    have := t₁.servers.property
    simp only [Tables.serversOf, List.length_take, List.length_drop]
    omega
  | Connect handle _ _ =>
    obtain ⟨slot, x, _, at_, live, due, alone, rfl, draw, tcp, ⟨k, s, chosen, rfl⟩, -,
      ⟨conn, deadline, -, late, puts⟩, left, less, rfl⟩ := gave
    refine ⟨_, rfl, agrees₁.spends keeps now draw ((agrees₁.connections.passes (by simp)).puts puts
      (by simp [HasKey]) ?_) at_
      live less le_rfl alone (.inl ⟨⟨_, rfl, (stillAsks_iff agrees₁.built.fits.sends
        (shape₁.apart at_)).2 ⟨tcp, k, s, chosen, rfl⟩⟩, ?_⟩) fun _ => inTime⟩
    · have := shape₁.settings.tcpWait.1
      constructor <;> simp only [reduceCtorEq, false_implies, implies_true,
        connections.Link.Opening.injEq]
      rintro _ rfl
      omega
    have := (goesOn slot x at_ (by simp [live])).2.2
    omega
  | Query handle route id question opt =>
    obtain ⟨slot, x, x', at_, live, due, alone, server, flight, wait, may, rfl, rfl, rfl, rfl,
      cased, is_, sent, draw, conns⟩ := gave
    refine ⟨_, rfl, agrees₁.sent shape₁ keeps now draw conns at_ live alone may sent due ?_ inTime⟩
    rw [is_] at cased ⊢
    exact ⟨question.name, cased, rfl⟩

end DnsResolver

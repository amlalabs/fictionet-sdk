import DnsEngine.Effect.Resolver.Clock
import DnsEngine.Effect.Resolver.Gives
import DnsEngine.Effect.Resolver.Takes
import DnsEngine.Lemmas.Resolver.Sound
import DnsEngine.Lemmas.Resolver.Story.Pairs

/-! # A resolver that has nothing to give for a while -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables} {early : Nat → Prop}

/-- As long as the clock is `early`, the resolver `r` has nothing to give, with a draw or without:
each lookup has time left and is not due, or it is blocked, and no connection is one to close. -/
structure Asleep (early : Nat → Prop) (r : resolver.Resolver M L S T C R D P) (t : Tables) :
    Prop where
  now : early r.now.val
  rows : ∀ slot x, t.held r.settings slot = some x → x.row.state ≠ .Free →
    x.row.state = .Live ∧ (∀ n, early n → n < x.row.deadline.val) ∧
      ((∀ n, early n → n < x.row.next.val) ∨ x.row.next.val ≤ r.now.val ∧
        0 < x.row.remaining.val ∧ Blocked r.settings t r.now x)
  links : ∀ conn ∈ t.connections.val,
    (∀ deadline, conn.link = .Opening deadline → ∀ n, early n → n < deadline.val) ∧
      (∀ key, conn.link ≠ .Closing key) ∧
      ∀ key, conn.link = .Open key → Serves r.settings t key conn.remote
  paced : ∀ slot x, t.held r.settings slot = some x → x.row.state = .Live → x.row.tcp = true →
    Paced r.settings.tcp_wait_ms.val r.now.val x.row.next.val x.attempts

/-- While it is early, the clock may go on, and lookups may wait longer. -/
theorem Asleep.on (asleep : Asleep early r t) (settings : r'.settings = r.settings)
    (connections : t'.connections = t.connections) (held : Each r.settings t t' Held.Later)
    (later : r.now.val ≤ r'.now.val) (now : early r'.now.val) : Asleep early r' t' := by
  have uses : ∀ key remote, InUse r.settings t r.now key remote →
      InUse r.settings t' r'.now key remote := by
    rintro key remote ⟨slot, x, at_, live, tcp, way⟩
    obtain ⟨_, at', _, -, -, rfl⟩ := held.at at_
    refine ⟨slot, _, at', live, tcp, way.imp_right fun ⟨a, mem, route, waits⟩ =>
      ⟨a, mem, route, ?_⟩⟩
    have ends := (asleep.paced slot x at_ live tcp).waits mem waits
    rcases (asleep.rows slot x at_ (by simp [live])).2.2 with sleeps | ⟨due, -⟩
    · rw [ends]; exact sleeps _ now
    · omega
  constructor
  · exact now
  all_goals rw [settings]
  · intro slot x' at' used
    obtain ⟨x, at_, next, more, same, rfl⟩ := held.back at'
    obtain ⟨live, deadline, rests⟩ := asleep.rows slot x at_ used
    refine ⟨live, deadline, rests.imp (fun sleeps n is_ => (sleeps n is_).trans_le more) ?_⟩
    rintro ⟨due, work, blocked⟩
    refine ⟨?_, work, blocked.stays connections uses⟩
    rw [same blocked.1]
    exact due.trans later
  · rw [connections]
    refine fun conn mem => (asleep.links conn mem).imp_right (.imp_right fun serves key link => ?_)
    obtain ⟨slot, x, at_, live, tcp, way⟩ := serves key link
    obtain ⟨_, at', _, -, -, rfl⟩ := held.at at_
    exact ⟨slot, _, at', live, tcp, way⟩
  · intro slot x' at' live tcp
    obtain ⟨x, at_, next, -, same, rfl⟩ := held.back at'
    rw [same tcp]
    exact (asleep.paced slot x at_ live tcp).clock later

theorem Asleep.goes (asleep : Asleep early r t) {now : U64} (is_ : early now.val)
    {slot : Usize} {x : Held}
    (at_ : t.held r.settings slot = some x) (used : x.row.state ≠ .Free) : x.Goes now :=
  let ⟨live, deadline, rests⟩ := asleep.rows slot x at_ used
  (goes_iff live).2 ⟨deadline _ is_, rests.symm.imp (·.2.1) (· _ is_)⟩

/-- `step` ends nothing. -/
theorem Asleep.step (asleep : Asleep early r t) (lawful : MemoryLawful mem)
    (tables : TablesOf mem r t) (tables' : TablesOf mem r' t') {now : fictionet_core.Time}
    (is_ : ∀ n, r.opened.val + n = now.micros.val / 1000 → early n) {taken : Bool}
    (call : resolver.Resolver.step mem r now = ok (taken, r')) :
    r'.opened = r.opened ∧ Asleep early r' t' := by
  rcases step_ok lawful tables tables' call with
    ⟨-, rfl, -⟩ | ⟨-, keeps, -, now_, later, aged, opened⟩
  · cases tables.unique tables'
    exact ⟨rfl, asleep⟩
  have now' : early r'.now.val := is_ _ (keeps.opened ▸ now_)
  refine ⟨keeps.opened, asleep.on keeps.settings (Slice.ext _ _ ?_) (aged.imp fun slot x x' at_ => ?_)
    later now'⟩
  · rw [← List.forall₂_eq_eq_eq]
    refine pairs_imp opened.flip fun conn' conn mem timed => ?_
    rcases timed with ⟨same, -⟩ | ⟨-, deadline, link, over⟩
    · exact same
    · exact absurd ((asleep.links conn mem).1 deadline link _ now') (Nat.not_lt.2 over)
  · rintro ⟨over, asks, rfl⟩
    by_cases used : x.row.state = .Free
    · simp only [lookup.over, used, bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at asks
      subst asks
      exact .refl x
    · cases ok_inj ((asleep.goes now' at_ used).symm.trans asks)
      exact .refl x

/-- A draw changes nothing. -/
theorem Asleep.draw (asleep : Asleep early r t) (lawful : MemoryLawful mem)
    (tables : TablesOf mem r t) (tables' : TablesOf mem r' t') (shape : Shape r t) {draw : Draw}
    {answer : Answer} (call : resolver.Resolver.take_above mem r (.Entropy draw) = ok (answer, r')) :
    r'.opened = r.opened ∧ Asleep early r' t' := by
  have did := take_above_ok lawful tables tables' shape call
  cases answer with
  | Consumed =>
    obtain ⟨keeps, now, -, -, connections, held⟩ := did
    exact ⟨keeps.opened, asleep.on keeps.settings connections
      (by rw [Each, held]; exact .refl Held.Later.refl) now.ge (now ▸ asleep.now)⟩
  | _ =>
    cases did
    cases tables.unique tables'
    exact ⟨rfl, asleep⟩

/-- `give` gives nothing. -/
theorem Asleep.give (asleep : Asleep early r t) (lawful : MemoryLawful mem)
    (tables : TablesOf mem r t) (tables' : TablesOf mem r' t') (shape : Shape r t)
    {out : Option Output} (call : resolver.Resolver.give mem r = ok (out, r')) :
    out = none ∧ r'.opened = r.opened ∧ Asleep early r' t' := by
  rcases give_ok lawful tables tables' shape call with
    ⟨slot, x, why, at_, used, over, -⟩ | ⟨-, r₁, t₁, tables₁, shape₁, waits, -, -, gave⟩
  · obtain ⟨live, -⟩ := asleep.rows slot x at_ used
    rcases over with ended | ⟨-, over⟩
    · cases live.symm.trans ended
    · cases ok_inj ((asleep.goes asleep.now at_ used).symm.trans over)
  have asleep := asleep.on waits.settings waits.connections waits.held waits.now.ge
    (waits.now ▸ asleep.now)
  have blocked : ∀ slot x, t₁.held r₁.settings slot = some x → x.row.state = .Live →
      x.row.next.val ≤ r₁.now.val → Blocked r₁.settings t₁ r₁.now x := fun slot x at_ live due =>
    (asleep.rows slot x at_ (by simp [live])).2.2.elim
      (fun sleeps => absurd (sleeps _ asleep.now) (Nat.not_lt.2 due)) (·.2.2)
  cases out with
  | none =>
    obtain ⟨rfl, -⟩ := gave
    cases tables₁.unique tables'
    exact ⟨rfl, waits.opened, asleep⟩
  | some out =>
  exfalso
  cases out with
  | Close key =>
    obtain ⟨-, -, -, conn, mem, why⟩ := gave
    obtain ⟨-, shut, serves⟩ := asleep.links conn mem
    rcases why with link | ⟨link, unused, unserved | ⟨-, slot, x, at_, live, -, due, -, none_⟩⟩
    · exact shut key link
    · exact unserved (serves key link)
    · obtain ⟨-, -, -, ⟨k, s, chosen, way⟩ | full⟩ := blocked slot x at_ live due
      · exact none_.opening chosen way
      · exact unused ((full conn mem).2 key link)
  | Failed _ _ =>
    obtain ⟨slot, x, _, at_, live, due, -, -, -, none_, -⟩ := gave
    obtain ⟨-, ⟨k, s, chosen⟩, -⟩ := blocked slot x at_ live due
    exact none_ k s chosen
  | Connect _ _ _ =>
    obtain ⟨slot, x, _, at_, live, due, -, -, -, -, -, none_, ⟨conn, _, free, -, puts⟩,
      -⟩ := gave
    obtain ⟨-, -, -, ⟨k, s, chosen, way⟩ | full⟩ := blocked slot x at_ live due
    · exact none_.opening chosen way
    · exact (full conn puts.mem).1 free
  | Query _ route _ _ _ =>
    obtain ⟨slot, x, _, at_, live, due, -, s, flight, wait, may, -⟩ := gave
    obtain ⟨tcp, -, shut, -⟩ := blocked slot x at_ live due
    obtain ⟨-, -, -, chosen, way⟩ := may
    cases is_ : flight.route <;> rw [is_] at way
    · exact absurd (way.1.symm.trans tcp) nofun
    · obtain ⟨-, -, ⟨conn, mem, link, remote⟩, -⟩ := way
      obtain ⟨way, is_, shut⟩ := shut _ s chosen
      cases way with
      | Open key => exact shut key rfl
      | Opening => exact is_.1 conn mem remote _ link
      | None => exact (is_ conn mem remote).1 _ link

end DnsResolver

import DnsEngine.Lemmas.Resolver.Story.Books
import DnsEngine.Record.Resolver.Agrees

/-! # One more event, or none, for the whole resolver -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type} {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables}
  {b : builder.Builder A} {ok_ : SettingsOk b} {run : List Event} {e : Event} {out out' : Option Nat}
  {host : Host}

theorem GoesTo.snoc {server : Dns.Endpoint} {route : Route} (goes : GoesTo run run.length server route)
    (new : ∀ key, route = .tcp key → ∀ other, e ≠ .connected key other) :
    GoesTo (run ++ [e]) (run ++ [e]).length server route := by
  cases route with
  | udp => exact goes
  | tcp key =>
    obtain ⟨c, before, at_, last⟩ := goes
    refine ⟨c, by simp; omega, (List.getElem?_append_left before).trans at_,
      fun m other after _ got => ?_⟩
    rcases snoc_at got with ⟨low, got⟩ | ⟨-, is_⟩
    · exact last m other after low got
    · exact new key rfl other is_

theorem SendsOk.snoc (sends : SendsOk host run)
    (new : ∀ h route s, e = .sent h route s → SentOk host run route s) :
    SendsOk host (run ++ [e]) := by
  intro i h route s sent
  rcases snoc_at sent with ⟨low, sent⟩ | ⟨rfl, is_⟩
  · rw [List.take_append_of_le_length low.le]
    exact sends i h route s sent
  · rw [List.take_left' rfl]
    exact new h route s is_

theorem BuiltBy.keeps (built : BuiltBy b r t) (keeps : Keeps r r' t t') : BuiltBy b r' t' :=
  ⟨keeps.settings.trans built.settings, keeps.addresses.trans built.addresses,
    keeps.ports.trans built.ports⟩

theorem BuiltBy.fits (built : BuiltBy b r t) : Fits (settingsOf b ok_) r.settings := by
  rw [built.settings]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- What holds of each lookup before a change of the slots holds after it. -/
theorem EachSlot.keep {held held' : Usize → Option Held} {Changed : Held → Held → Prop}
    {Holds : Held → Prop} (each : EachSlot held held' Changed)
    (old : ∀ slot x, held slot = some x → x.row.state ≠ .Free → Holds x)
    (step : ∀ x x', Changed x x' → x'.row.state ≠ .Free →
      x.row.state ≠ .Free ∧ (Holds x → Holds x')) :
    ∀ slot x', held' slot = some x' → x'.row.state ≠ .Free → Holds x' := fun slot x' at_ used =>
  let ⟨x, was, changed⟩ := each.back at_
  let ⟨used, holds⟩ := step x x' changed used
  holds (old slot x was used)

/-- The run stays. -/
theorem Agrees.same (agrees : Agrees b ok_ r t run out) (keeps : Keeps r r' t t')
    (now : r'.now = r.now)
    (book : Book (settingsOf b ok_) r.opened.val run (t'.held r.settings) out')
    (connections : NoneOpened t t') (draw : ∀ draw, r'.draw = some draw → r.draw = some draw)
    (sound : ∀ slot x, t'.held r.settings slot = some x → x.row.state ≠ .Free →
      Sound (hostOf b) r.settings.sends_per_server x) : Agrees b ok_ r' t' run out' where
  built := agrees.built.keeps keeps
  time := by rw [agrees.time, keeps.opened, now]
  book := by rw [keeps.opened, keeps.settings]; exact book
  connections conn mem key link := agrees.connections conn (connections conn mem key link) key link
  draw d is_ := agrees.draw d (draw d is_)
  sound := by rw [keeps.settings]; exact sound
  sends := agrees.sends

/-- The run goes on with the event `e`. -/
theorem Agrees.next (agrees : Agrees b ok_ r t run out) (keeps : Keeps r r' t t')
    (time : timeAt (run ++ [e]) (run ++ [e]).length = r.opened.val + r'.now.val)
    (book : Book (settingsOf b ok_) r.opened.val (run ++ [e]) (t'.held r.settings) out')
    (connections : ∀ conn ∈ t'.connections.val, ∀ key, conn.link = .Open key →
      conn ∈ t.connections.val ∧ (∀ other, e ≠ .connected key.val other) ∨
        e = .connected key.val epOf(conn.remote))
    (draw : ∀ draw, r'.draw = some draw → r.draw = some draw ∨ e = .draw draw.id draw.port)
    (sound : ∀ slot x, t'.held r.settings slot = some x → x.row.state ≠ .Free →
      Sound (hostOf b) r.settings.sends_per_server x)
    (sends : ∀ h route s, e = .sent h route s → SentOk (hostOf b) run route s) :
    Agrees b ok_ r' t' (run ++ [e]) out' where
  built := agrees.built.keeps keeps
  time := by rw [time, keeps.opened]
  book := by rw [keeps.opened, keeps.settings]; exact book
  connections conn mem key link := by
    rcases connections conn mem key link with ⟨old, new⟩ | rfl
    · refine (agrees.connections conn old key link).snoc fun _ is_ => ?_
      cases is_
      exact new
    · exact ⟨run.length, by simp, by simp, fun m other after before => by simp at before; omega⟩
  draw d is_ := by
    rcases draw d is_ with old | rfl
    · exact List.mem_append_left _ (agrees.draw d old)
    · simp
  sound := by rw [keeps.settings]; exact sound
  sends := agrees.sends.snoc sends

/-- An event that leaves the resolver as it is, but for the lookups. -/
theorem Agrees.alike (agrees : Agrees b ok_ r t run out) (keeps : Keeps r r' t t')
    (now : r'.now = r.now) (draw : r'.draw = r.draw) (connections : NoneOpened t t')
    (clock : ∀ now, e ≠ .clock now) (opens : ∀ key other, e ≠ .connected key other)
    (book : Book (settingsOf b ok_) r.opened.val (run ++ [e]) (t'.held r.settings) out')
    (sound : ∀ slot x, t'.held r.settings slot = some x → x.row.state ≠ .Free →
      Sound (hostOf b) r.settings.sends_per_server x)
    (sends : ∀ h route s, e ≠ .sent h route s) : Agrees b ok_ r' t' (run ++ [e]) out' := by
  refine agrees.next keeps ?_ book (fun conn mem key link =>
    .inl ⟨connections conn mem key link, opens key.val⟩) (fun _ is_ => .inl (draw ▸ is_)) sound
    fun h route s is_ => absurd is_ (sends h route s)
  rw [snoc_length, timeAt_snoc, now, ← agrees.time]
  split
  · exact absurd rfl (clock _)
  · rfl

/-- The lookup at `slot` leaves the tables. -/
theorem Agrees.leaves (agrees : Agrees b ok_ r t run none) (keeps : Keeps r r' t t')
    (now : r'.now = r.now) (draw : r'.draw = r.draw) (connections : t'.connections = t.connections)
    {slot : Usize} {x : Held} (at_ : t.held r.settings slot = some x)
    (used : x.row.state ≠ .Free) (alone : OnlyAt r.settings t t' slot (x.become .Free)) :
    Agrees b ok_ r' t' run (some x.row.handle.val) :=
  agrees.same keeps now (agrees.book.leaves at_ used alone)
    (fun conn mem _ _ => connections ▸ mem) (fun _ is_ => draw ▸ is_)
    (EachSlot.keep (.only at_ alone (Changed := fun x x' => x'.row.state = .Free ∨ x' = x)
      (.inl rfl) fun _ _ _ _ => .inr rfl) agrees.sound fun x x' same used => by
        rcases same with free | rfl
        · exact absurd free used
        · exact ⟨used, id⟩)

/-- The run shows its end. -/
theorem Agrees.ends {h a : Nat} {request : Request} (agrees : Agrees b ok_ r t run (some h))
    (frees : Frees h e) (asked : run[a]? = some (.asked h request))
    (live : Live run h a run.length)
    (ok : LookupOk (settingsOf b ok_) (run ++ [e]) h a request) :
    Agrees b ok_ r t (run ++ [e]) none := by
  have shape : e = .cancelled h ∨ ∃ used result, e = .ended h used result := frees
  refine agrees.alike ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ mem _ _ => mem) ?_ ?_
    (agrees.book.ends frees agrees.time asked live ok) agrees.sound ?_ <;>
  rcases shape with rfl | ⟨_, _, rfl⟩ <;> simp

/-- A connection is no more, and maybe the queries on it. -/
theorem Agrees.closed (agrees : Agrees b ok_ r t run none) (keeps : Keeps r r' t t')
    (now : r'.now = r.now) (draw : r'.draw = r.draw) (connections : NoneOpened t t') {key : U64}
    (forgot : t'.held r.settings = t.held r.settings ∨
      Each r.settings t t' (Held.Forgot r.now · · key)) :
    Agrees b ok_ r' t' (run ++ [.closed key.val]) none := by
  have each : Each r.settings t t' fun x x' => x' = x ∨ x.Forgot r.now x' key := by
    rcases forgot with same | forgot
    · rw [Each, same]
      exact .refl fun _ => .inl rfl
    · exact forgot.imp fun _ _ _ _ => .inr
  have time : timeAt (run ++ [.closed key.val]) (run ++ [Event.closed key.val]).length =
      r.opened.val + r.now.val := by simp [timeAt_snoc, agrees.time]
  refine agrees.alike keeps now draw connections (by simp) (by simp)
    (agrees.book.passes (fun _ => ⟨by simp, by simp, by simp, by simp [Frees]⟩) (by simp)
      ⟨fun goes => by simp [GoesOn] at goes, fun _ _ _ _ _ _ _ _ _ _ is_ => (nomatch is_),
        by rw [time, agrees.time]⟩ agrees.time (each.imp fun _ _ _ _ => ?_)
      (agrees.book.ways.fewer (each.imp fun _ _ _ _ => ?_)))
    (each.keep agrees.sound fun _ _ which used => ?_) (by simp)
  · rintro (rfl | forgot)
    · exact .refl _
    · exact forgot.stays time (by simp)
  · rintro (rfl | ⟨_, _, rfl, -⟩)
    · exact .refl _
    · exact fun live => .inr ⟨live, List.filter_sublist⟩
  · rcases which with rfl | forgot
    · exact ⟨used, id⟩
    · refine ⟨?_, fun sound => sound.forgot forgot⟩
      obtain ⟨_, _, rfl, -⟩ := forgot
      exact used

end DnsResolver

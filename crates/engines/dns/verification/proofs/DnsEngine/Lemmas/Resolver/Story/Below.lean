import DnsEngine.Effect.Resolver.Clock
import DnsEngine.Effect.Resolver.Replies
import DnsEngine.Lemmas.Resolver.Stepped
import DnsEngine.Lemmas.Resolver.Story.Agrees
import DnsEngine.Lemmas.Resolver.Story.Answered
import DnsEngine.Lemmas.Resolver.Story.Last
import DnsEngine.Top.Resolver.Answered

/-! # The clock and a reply agree with the run -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables} {b : builder.Builder A}
  {ok_ : SettingsOk b} {run : List Event}

/-- `step` shows the time that it takes. -/
theorem Agrees.clock (agrees : Agrees b ok_ r t run none) (lawful : MemoryLawful mem)
    (tables : TablesOf mem r t) (tables' : TablesOf mem r' t') {now : fictionet_core.Time}
    {taken : Bool} (call : resolver.Resolver.step mem r now = ok (taken, r')) :
    Agrees b ok_ r' t' (run ++ if taken then [.clock (now.micros.val / 1000)] else []) none := by
  rcases step_ok lawful tables tables' call with
    ⟨rfl, rfl, -⟩ | ⟨rfl, keeps, draw, now_, later, aged, opened⟩
  · cases tables.unique tables'
    simpa using agrees
  have time : timeAt (run ++ [Event.clock (now.micros.val / 1000)]) (run ++ [Event.clock (now.micros.val / 1000)]).length =
      r.opened.val + r'.now.val := by simp [timeAt_snoc, ← now_, keeps.opened]
  refine agrees.next keeps time (agrees.book.passes
      (fun _ => ⟨by simp, by simp, by simp, by simp [Frees]⟩) (by simp)
      ⟨fun goes => by simp [GoesOn] at goes, fun _ _ _ _ _ _ _ _ _ _ is_ => (nomatch is_),
        by rw [time, agrees.time]; omega⟩ agrees.time (aged.imp fun _ _ _ _ aged => aged.stays time)
      (agrees.book.ways.fewer (aged.imp fun _ _ _ _ aged live => ?_)))
    ⟨agrees.connections.distinct.timed opened, fun conn there => ?_⟩
    (fun _ is_ => .inl (draw ▸ is_))
    (aged.keep agrees.sound fun _ _ aged used => ⟨?_, fun sound => sound.aged (by omega) aged⟩) (by simp)
  · obtain ⟨_ | _, -, rfl⟩ := aged
    · exact .inr ⟨live, .refl _⟩
    · cases live
  · obtain ⟨_, there, ⟨rfl, late⟩ | ⟨free, -⟩⟩ := pairs_mem opened.flip there
    · exact (agrees.connections.each _ there).snoc (by simp [Silent]) late
    · exact .free free
  · intro free
    obtain ⟨over, is_, rfl⟩ := aged
    simp only [lookup.over, free, bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at is_
    subst is_
    exact used free

/-- A reply has the ID of a query that it answers. -/
private theorem answers_id {s : Sent} {route : Route} {m : Dns.Message} {octets : Nat}
    (answers : Answers s route m octets) : m.header.id = DnsQueryWire.u16Fin s.id := by
  obtain ⟨⟨_, named, -⟩, -⟩ := id answers
  exact ((answers_iff named).1 answers).2.2.1

/-- A reply answers no two queries that differ. -/
private theorem unheard_of_differ {one two : lookup.Attempt} {q q' : Question} {m : Dns.Message}
    {octets : Nat} (differ : Differ one two)
    (answers : ∃ s, SentBy q two s ∧ Answers s (wayOf two.route) m octets) :
    Unheard q' (.received (wayOf two.route) m octets) one := by
  obtain ⟨s, ⟨_, -, rfl⟩, answers⟩ := answers
  rintro s' r octets' ⟨_, -, rfl⟩ got answers'
  obtain ⟨way, rfl, rfl⟩ := Event.received.inj got
  refine differ way.symm (UScalar.eq_of_val_eq ?_)
  exact congrArg Fin.val ((answers_id answers').symm.trans (answers_id answers))

/-- A row has as many queries as it counts. -/
private theorem count_ok (shape : Shape r t) {slot : Usize} {x : Held}
    (at_ : t.held r.settings slot = some x) : x.row.attempts.val = x.attempts.length := by
  obtain ⟨row, there, rfl⟩ := Option.map_eq_some_iff.1 at_
  have := shape.attempt_places (List.getElem?_eq_some_iff.1 there).1
  have := (shape.rows slot row there).work
  simp only [Tables.attemptsOf, List.length_take, List.length_drop]
  omega

/-- What a reply leaves of a lookup that it does not free. -/
private theorem replied_keeps {x x' : Held} {now : U64} {sends : U32} {flight : lookup.Attempt}
    {place : Usize} {m : Dns.Message} {msg : message.Message} {taken : Taken}
    (replied : x.Replied now sends flight place m msg taken x') (live : x.row.state = .Live) :
    Fewer x x' ∧ ((∃ handle new, taken = .Answer handle new) ∨
      x'.row.state ≠ .Free ∧ x'.row.handle = x.row.handle) := by
  have over {state : lookup.State} (over : state ≠ .Live) : Fewer x (x.become state) :=
    fun live => absurd live over
  cases replied with
  | overTcp | withoutEdns => exact ⟨fun _ => .inl rfl, .inr ⟨by simp [live], rfl⟩⟩
  | cut | noEdns => exact ⟨over nofun, .inr ⟨nofun, rfl⟩⟩
  | fault _ _ _ _ _ _ _ _ goes =>
    rcases goes with ⟨-, -, row, -⟩ | ⟨-, -, _, _, -, row, attempts⟩
    · exact ⟨fun live => (by rw [row] at live; cases live), .inr ⟨by rw [row]; nofun, by rw [row]⟩⟩
    · exact ⟨fun _ => .inr ⟨live, attempts ▸ List.eraseIdx_sublist _ _⟩,
        .inr ⟨by rw [row]; simp [live], by rw [row]⟩⟩
  | found _ _ found _ _ _ _ goes =>
    cases found with
    | Bizarre => exact goes.elim
    | Data => obtain ⟨rfl, rfl⟩ := goes; exact ⟨over nofun, .inl ⟨_, _, rfl⟩⟩
    | LeadsTo => obtain ⟨-, rfl⟩ := goes; exact ⟨fun _ => .inl rfl, .inr ⟨by simp [live], rfl⟩⟩
    | NameError | NoData | Loop =>
      obtain ⟨-, rfl⟩ := goes; exact ⟨over nofun, .inr ⟨nofun, rfl⟩⟩

/-- The program is given the data of the lookup that left. -/
private theorem Agrees.answers {h a : Nat} {request : Request} {m : Dns.Message}
    {new : names.Name} (agrees : Agrees b ok_ r t run (some h))
    (gives : DataFor (settingsOf b ok_) run h a request m new) :
    ∃ owner rs, DnsResponderRun.IsName new owner ∧
      (∀ record, record ∈ rs ↔ record ∈ m.answer ∧ Dns.Name.Equiv record.name owner ∧
        (request.question.qclass.val = Dns.RRClass.any ∨
          record.rclass = request.question.qclass) ∧
        Dns.QuestionSelectsType request.question.qtype.val record.type.val) ∧
      Agrees b ok_ r t (run ++ [.ended h (some m) (.data rs)]) none := by
  classical
  obtain ⟨path, owner, kept, known, named, told⟩ := gives
  have all : ∀ record, record ∈ m.answer.filter (fun record =>
      Dns.Name.Equiv record.name owner ∧ Selected request.question record) ↔
      record ∈ m.answer ∧ Dns.Name.Equiv record.name owner ∧ Selected request.question record :=
    fun record => by rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨owner, _, named, all, agrees.ends (.inr ⟨_, _, rfl⟩) known.asked known.live
    (kept.ended (used := some m) known nofun fun _ is_ => Option.some.inj is_ ▸ told _ all).ok⟩

/-- A reply shows in the run, and with it the data that the program is given. -/
private theorem Agrees.received (agrees : Agrees b ok_ r t run none) (lawful : MemoryLawful mem)
    (tables : TablesOf mem r t) (tables' : TablesOf mem r' t') (shape : Shape r t)
    {route : fictionet_engine_dns.Route} {octets : Slice U8} {msg : message.Message}
    {m : Dns.Message} (read : ReadFrom octets msg m) {found : Option (Usize × Usize)}
    (answered : resolver.Resolver.answered mem r route msg = ok found) {taken : Taken}
    (call : found = none ∧ taken = .Unmatched ∧ r' = r ∨ ∃ slot place, found = some (slot, place) ∧
      resolver.Resolver.reply mem r slot place msg = ok (taken, r')) :
    ∃ seen, ShowsBelow run m taken seen ∧
      Agrees b ok_ r' t' (run ++ .received (wayOf route) m octets.val.length :: seen) none := by
  have here := answered_rfc mem r t tables route octets msg m read (fun slot row going =>
    (shape.rows slot row going.1).named (by simp [going.2])) found answered
  have other : ∀ h, Other h (.received (wayOf route) m octets.val.length) :=
    fun _ => ⟨by simp, by simp, by simp, by simp [Frees]⟩
  have time : timeAt run run.length ≤ timeAt (run ++ [.received (wayOf route) m octets.val.length])
      (run ++ [Event.received (wayOf route) m octets.val.length]).length := by simp [timeAt_snoc]
  rcases call with ⟨rfl, rfl, rfl⟩ | ⟨slot, place, rfl, call⟩
  · cases tables.unique tables'
    refine ⟨[], rfl, agrees.alike ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
      (agrees.connections.passes (by simp)) (by simp) (agrees.book.passes other (by simp)
        ⟨fun goes => by simp [GoesOn] at goes, ?_, time⟩
        agrees.time (.refl .refl)
        agrees.book.ways) agrees.sound (by simp)⟩
    intro slot x at_ live flight mem s r octets' by_ got answers
    obtain ⟨row, there, rfl⟩ := Option.map_eq_some_iff.1 at_
    obtain ⟨way, rfl, rfl⟩ := Event.received.inj got
    exact here slot row flight ⟨⟨there, live⟩, mem, way.symm, s, by_, way ▸ answers⟩
  · obtain ⟨row, flight, ⟨⟨at_, live⟩, mem, way, answers⟩, asked⟩ := here
    have held : t.held r.settings slot =
        some ⟨row, t.serversOf r.settings slot row, t.attemptsOf r.settings slot row⟩ := by
      rw [Tables.held, at_]; rfl
    generalize is_ : (⟨row, t.serversOf r.settings slot row, t.attemptsOf r.settings slot row⟩ :
      Held) = x at held
    obtain ⟨rfl, live, asked⟩ : row = x.row ∧ x.row.state = .Live ∧
        x.attempts[place.val]? = some flight := by subst is_; exact ⟨rfl, live, asked⟩
    obtain ⟨keeps, now, draw, conns, x', replied, alone⟩ :=
      reply_ok lawful tables tables' shape read held asked call
    rw [← way] at answers other time ⊢
    have used : x.row.state ≠ .Free := by simp [live]
    -- What the reply makes of the lookup.
    have story : ∀ a request, Stands (settingsOf b ok_) r.opened.val run x.row.handle.val a request x →
        match (generalizing := false) taken with
        | .Answer handle new => handle = x.row.handle ∧ x' = x.become .Free ∧
            DataFor (settingsOf b ok_) (run ++ [.received (wayOf flight.route) m octets.val.length])
              x.row.handle.val a request m new
        | _ => Stands (settingsOf b ok_) r.opened.val
            (run ++ [.received (wayOf flight.route) m octets.val.length]) x.row.handle.val a request
              x' := by
      rintro a request ⟨path, kept, ⟨ps, going⟩ | ⟨why, done⟩⟩
      swap
      · cases live.symm.trans done.state
      obtain ⟨p, s, heard⟩ := going.heard asked answers fun k flight' at' apart => by
        have pairs := List.pairwise_iff_getElem.1 (agrees.book.ways.own slot x held live)
        obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 asked
        obtain ⟨inside', rfl⟩ := List.getElem?_eq_some_iff.1 at'
        refine unheard_of_differ ?_ answers
        rcases Nat.lt_or_gt_of_ne apart with low | high
        · exact pairs k place inside' inside low
        · exact fun same => (pairs place k inside inside' high same.symm).symm
      have := heard.replied kept going (count_ok shape held)
        ((agrees.sound slot x held used).fresh live) read replied
      cases taken <;> exact this
    obtain ⟨fewer, which⟩ := replied_keeps replied live
    -- The reply without what the program is given.
    have shown : ∀ out, Turn (settingsOf b ok_) r.opened.val run
        (run ++ [.received (wayOf flight.route) m octets.val.length]) out x x' →
        (∀ h, out = some h → h = x.row.handle.val ∧ x'.row.state = .Free) →
        Agrees b ok_ r' t' (run ++ [.received (wayOf flight.route) m octets.val.length]) out :=
      fun out turn left => agrees.alike keeps now draw
        (conns ▸ agrees.connections.passes (by simp)) (by simp)
        (agrees.book.acts held used alone (fun h => (other h).frees) (by simp) (by simp)
          turn (fun other_ y at' used' apart _ a request stands => stands.other (other _)
            agrees.time (fun goes => by simp [GoesOn] at goes) (fun live' flight' mem' =>
              unheard_of_differ (agrees.book.ways.others other_ slot y x apart at' held live' live
                flight' mem' flight (List.mem_of_getElem? asked)) answers) time)
          (agrees.book.ways.fewer (.only held alone fewer fun _ y _ _ => .refl y)) left)
        (EachSlot.keep (.only held alone (Changed := fun y y' =>
            y.row.state ≠ .Free ∧ (Sound (hostOf b) r.settings r.now y →
              Sound (hostOf b) r.settings r.now y') ∨ y' = y)
          (.inl ⟨used, fun sound => sound.replied live (count_ok shape held) replied⟩) fun _ _ _ _ => .inr rfl) agrees.sound
          fun _ _ same used' => same.elim id fun is_ => by subst is_; exact ⟨used', id⟩) (by simp)
    obtain ⟨a, request, stands⟩ := agrees.book.stories slot x held used
    rcases which with ⟨handle, new, rfl⟩ | ⟨used', handle⟩
    · obtain ⟨rfl, rfl, gives⟩ := story a request stands
      obtain ⟨owner, rs, named, all, agrees'⟩ := (shown (some x.row.handle.val)
        (.leaves used rfl rfl fun a request stands => by
          obtain ⟨-, -, path, _, kept, -⟩ := story a request stands
          exact ⟨path, kept⟩) (by simp [Held.become])).answers gives
      refine ⟨_, ⟨a, request, owner, rs, stands.known.1, stands.known.2, named, all, rfl⟩, ?_⟩
      simpa using agrees'
    · have none_ : ∀ handle new, taken ≠ .Answer handle new := by
        rintro _ _ rfl
        obtain ⟨-, rfl, -⟩ := story a request stands
        exact used' rfl
      refine ⟨[], ?_, shown none (.stays used used' handle fun a request stands => ?_) nofun⟩
      · cases taken <;> first | rfl | exact absurd rfl (none_ _ _)
      · have := story a request stands
        cases taken <;> first | exact this | exact absurd rfl (none_ _ _)

/-- `take_below` shows the time, the reply and what it is for the program. -/
theorem Agrees.below (agrees : Agrees b ok_ r t run none) (lawful : MemoryLawful mem)
    (tables : TablesOf mem r t) (tables' : TablesOf mem r' t') (shape : Shape r t)
    {now : fictionet_core.Time} {route : fictionet_engine_dns.Route} {octets : Slice U8}
    {msg : message.Message} {m : Dns.Message} (read : ReadFrom octets msg m)
    {taken : core.result.Result Taken fictionet_engine_dns.Refused}
    (call : resolver.Resolver.take_below mem r now route msg = ok (taken, r')) :
    match (generalizing := false) taken with
    | .Err _ => Agrees b ok_ r' t' run none
    | .Ok taken => ∃ seen, ShowsBelow run m taken seen ∧
        Agrees b ok_ r' t'
          (run ++ .clock (now.micros.val / 1000) :: .received (wayOf route) m octets.val.length :: seen) none := by
  unfold resolver.Resolver.take_below at call
  obtain ⟨⟨goes, r₁⟩, step, call⟩ := bind_ok_inv call
  obtain ⟨_, step', t₁, tables₁, shape₁⟩ := ok_of_spec (step_shape lawful ⟨t, tables, shape⟩ now)
  cases ok_inj (step.symm.trans step')
  have agrees₁ := agrees.clock lawful tables tables₁ step
  cases goes with
  | false =>
    cases ok_inj call
    cases tables₁.unique tables'
    simpa using agrees₁
  | true =>
  simp only [↓reduceIte] at call agrees₁
  obtain ⟨found, answered, call⟩ := bind_ok_inv call
  obtain ⟨taken', rfl, did⟩ : ∃ taken', taken = .Ok taken' ∧
      (found = none ∧ taken' = .Unmatched ∧ r' = r₁ ∨ ∃ slot place, found = some (slot, place) ∧
        resolver.Resolver.reply mem r₁ slot place msg = ok (taken', r')) := by
    cases found with
    | none => cases ok_inj call; exact ⟨_, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | some at_ =>
      obtain ⟨⟨taken', r₂⟩, reply, call⟩ := bind_ok_inv call
      cases ok_inj call
      exact ⟨taken', rfl, .inr ⟨_, _, rfl, reply⟩⟩
  obtain ⟨seen, shows, agrees'⟩ := agrees₁.received lawful tables₁ tables' shape₁ read answered did
  refine ⟨seen, ?_, by simpa using agrees'⟩
  cases taken' with
  | Answer handle new =>
    obtain ⟨a, request, owner, rs, asked, live, rest⟩ := shows
    rcases snoc_at asked with ⟨inside, asked⟩ | ⟨-, is_⟩
    · exact ⟨a, request, owner, rs, asked, (Same.append run _).symm.live le_rfl
        (live.shorter inside (by simp)), rest⟩
    · cases is_
  | _ => exact shows

end DnsResolver

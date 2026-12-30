import DnsEngine.Effect.Resolver.Acts
import DnsEngine.Lemmas.Resolver.Cased
import DnsEngine.Lemmas.Resolver.SentMessage
import DnsEngine.Lemmas.Resolver.Story.Agrees
import DnsEngine.Lemmas.Resolver.Story.Sending

/-! # A query agrees with the run -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type} {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables}
  {b : builder.Builder A} {ok_ : SettingsOk b} {run : List Event} {x : Held}
  {server : lookup.ServerRow} {flight : lookup.Attempt} {wait : U64}

/-- A query that may go now is like no other one in flight. -/
private theorem MaySend.differs (may : MaySend r t x server flight wait) {slot : Usize} {y : Held}
    (at_ : t.held r.settings slot = some y) (live : y.row.state = .Live) {one : lookup.Attempt}
    (mem : one ∈ y.attempts) : Differ one flight := by
  obtain ⟨-, -, -, -, way⟩ := may
  intro same
  obtain ⟨route, draw, opt, sent, place⟩ := flight
  obtain ⟨route', draw', opt', sent', place'⟩ := one
  cases route <;> cases route' <;>
    simp only [wayOf, reduceCtorEq, Route.udp.injEq, Route.tcp.injEq] at same way ⊢
  · rename_i host remote host' remote'
    obtain ⟨-, rfl, -, ⟨-, -, free⟩, -⟩ := way
    obtain ⟨row, there, rfl⟩ := Option.map_eq_some_iff.1 at_
    refine absurd ⟨slot, row, _, host', remote', ⟨there, live⟩, mem, rfl, ?_⟩ free
    exact UScalar.eq_of_val_eq (congrArg (fun e : Dns.Endpoint => e.port.val) same.1)
  · cases UScalar.eq_of_val_eq same
    exact way.2.2.2 slot y at_ live _ mem rfl

/-- What a query is keeps the rules for the host. -/
private theorem MaySend.sentOk (may : MaySend r t x server flight wait)
    (agrees : Agrees b ok_ r t run none)
    (sound : Sound (hostOf b) r.settings r.now x)
    (named : ∃ n : Dns.Name, n.Valid ∧ DnsQueryWire.nameOf x.row.question = Dns.Name.flat n)
    {s : Sent} (by_ : SentBy x.row.question flight s) :
    SentOk (hostOf b) run (wayOf flight.route) s := by
  obtain ⟨drawn, -, opt, ⟨at_, asks, -⟩, way⟩ := may
  obtain ⟨cased, run_, rfl⟩ := by_
  obtain ⟨n, valid, named⟩ := named
  obtain ⟨n', valid', named', -⟩ := cased_named valid named run_
  have goes : server.removed = false := by
    have := (List.mem_filter.1 asks).2
    simpa using (Bool.and_eq_true_iff.1 this).1
  have own := sound.own server (List.mem_of_getElem? at_) goes
  refine ⟨⟨flight.draw.port, agrees.draw _ drawn, fun src dst is_ => ?_⟩, fun src dst is_ => ?_,
    query_message_ok { x.row.question with «name» := cased } _ _ rfl rfl rfl ⟨n', valid', named'⟩
      sound.type _ fun size is_ => ⟨ok_.2.2.2.2.2.2.1, ?_⟩⟩
  · cases route : flight.route <;> rw [route] at way is_ <;> cases is_
    rw [way.2.1]; rfl
  · cases route : flight.route <;> rw [route] at way is_ <;> cases is_
    obtain ⟨-, rfl, rfl, ⟨range, free, -⟩, -⟩ := way
    refine ⟨range, ?_, own.2 _, own.1⟩
    rw [agrees.built.ports] at free
    simp only [hostOf, List.mem_map, not_exists, not_and]
    intro port mem same
    have same : port.val = flight.draw.port.val := congrArg Fin.val same
    exact free (UScalar.eq_of_val_eq same ▸ mem)
  · simp only [opt] at is_
    split at is_ <;> cases is_
    exact sound.offer

/-- The lookup at `slot` sends a query. -/
theorem Agrees.sent (agrees : Agrees b ok_ r t run none) (shape : Shape r t)
    (keeps : Keeps r r' t t') (now : r'.now = r.now) (draw : r'.draw = none)
    (connections : t'.connections = t.connections) {slot : Usize} {x' : Held}
    (at_ : t.held r.settings slot = some x) (live : x.row.state = .Live)
    (alone : OnlyAt r.settings t t' slot x') (may : MaySend r t x server flight wait)
    (sent : x.Sent x' r.settings.sends_per_server flight wait)
    (due : x.row.next.val ≤ r.now.val) {s : Sent} (by_ : SentBy x.row.question flight s)
    (inTime : ∀ slot x, t.held r.settings slot = some x → x.row.state ≠ .Free →
      x.row.state = .Live ∧ r.now.val < x.row.deadline.val) :
    Agrees b ok_ r' t' (run ++ [.sent x.row.handle.val (wayOf flight.route) s]) none := by
  have used : x.row.state ≠ .Free := by simp [live]
  have sound := agrees.sound slot x at_ used
  obtain ⟨row, there, is_⟩ := Option.map_eq_some_iff.1 at_
  have fits := shape.rows slot row there
  obtain ⟨apart, named⟩ : (endpoints x.servers).Nodup ∧ ∃ n : Dns.Name, n.Valid ∧
      DnsQueryWire.nameOf x.row.question = Dns.Name.flat n := by
    subst is_; exact ⟨fits.apart, fits.named used⟩
  have sentOk := may.sentOk agrees sound named by_
  have differs := fun slot y at_ live one mem => may.differs (slot := slot) (y := y) at_ live
    (one := one) mem
  obtain ⟨-, sent_, opt, next, way⟩ := may
  have goes : server.removed = false := by
    have := (List.mem_filter.1 next.2.1).2
    simpa using (Bool.and_eq_true_iff.1 this).1
  obtain ⟨attempts, ⟨_, -, row_⟩, -⟩ := id sent
  have state : x'.row.state = .Live := by rw [row_]; exact live
  have passes : Passes (run := run) (e := .sent x.row.handle.val (wayOf flight.route) s)
      (held := t.held r.settings) r.now :=
    ⟨fun _ => inTime, fun _ _ _ _ _ _ _ _ _ _ got => (nomatch got), by simp [timeAt_snoc]⟩
  refine agrees.next keeps (by simp [timeAt_snoc, now, agrees.time])
    (agrees.book.acts at_ used alone (by simp [Frees]) (by simp) (by simp)
      (.stays used (by simp [state]) (by rw [row_]) fun a request stands => ?_)
      (fun other y at' used' _ apart a request stands => passes.stands agrees.time at' used'
        ⟨by simp [Ne.symm apart], by simp, by simp, by simp [Frees]⟩ stands)
      (agrees.book.ways.sent at_ live alone attempts differs) nofun)
    (fun conn mem => by
      have ok := agrees.connections conn (connections ▸ mem)
      exact ok.snoc (by simp) (now ▸ ok.opening))
    (fun _ is_ => by rw [draw] at is_; cases is_)
    (now ▸ EachSlot.keep (.only at_ alone (Changed := fun y y' => y.row.state ≠ .Free ∧
        (Sound (hostOf b) r.settings r.now y →
          Sound (hostOf b) r.settings r.now y') ∨ y' = y)
      (.inl ⟨used, fun sound => sound.sent sent live due sent_ fun tcp => ?_⟩) fun _ _ _ _ => .inr rfl) agrees.sound
      fun _ _ same used' => same.elim id fun is_ => by subst is_; exact ⟨used', id⟩)
    fun h route s' is_ => by cases is_; exact sentOk
  swap
  · cases route : flight.route <;> rw [route] at way
    · exact nomatch way.1.symm.trans tcp
    · exact way.2.1
  obtain ⟨path, kept, ⟨ps, going⟩ | ⟨why, done⟩⟩ := stands
  swap
  · cases live.symm.trans done.state
  have waits := agrees.built.fits (ok_ := ok_)
  have ways : ((∃ key, flight.route = .Tcp key) ↔ x.row.tcp = true) ∧
      (settingsOf b ok_).wait (wayOf flight.route) ≤ wait.val ∧
      GoesTo run run.length epOf(server.remote) (wayOf flight.route) := by
    cases route : flight.route <;> rw [route] at way
    · obtain ⟨udp, -, rfl, -, long⟩ := way
      exact ⟨by simp [udp], waits.udpWait.le.trans long, rfl⟩
    · obtain ⟨tcp, rfl, ⟨conn, mem, link, remote⟩, -⟩ := way
      exact ⟨by simp [tcp], waits.tcpWait.le, remote ▸ (agrees.connections conn mem).goes _ link⟩
  obtain ⟨kept, going⟩ := going.sends kept sent waits.sends next goes apart by_ (sent_ ▸ agrees.time)
    ways.2.2 ways.1 (by rw [opt]; cases x.row.edns <;> rfl) ways.2.1 fun _ over => by
      have := (going.bounds.over agrees.time).1 over
      have := (inTime slot x at_ used).2
      omega
  exact ⟨path, kept, .inl ⟨_, going⟩⟩

end DnsResolver

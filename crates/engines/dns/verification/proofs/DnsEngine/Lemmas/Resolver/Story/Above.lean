import DnsEngine.Lemmas.Resolver.Story.Agrees
import DnsEngine.Lemmas.Resolver.Story.Began
import DnsEngine.Lemmas.Resolver.Story.Own

/-! # What a program puts in agrees with the run -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables} {b : builder.Builder A}
  {ok_ : SettingsOk b} {run : List Event}

/-- The run has a request for each lookup with a valid name. -/
private theorem asks_some (addresses : Slice fictionet_core.addresses.Address)
    {asked : fictionet_engine_dns.Lookup}
    (named : ∃ n : Dns.Name, n.Valid ∧ DnsQueryWire.nameOf asked.question = Dns.Name.flat n) :
    ∃ request, Asks addresses asked request := by
  classical
  obtain ⟨n, valid, named⟩ := named
  refine ⟨{
    question := ⟨n, DnsQueryWire.u16Fin asked.question.qtype,
      DnsQueryWire.u16Fin asked.question.qclass⟩
    servers := (asked.servers.val.filter fun s => ∃ own ∈ addresses.val,
      (∀ port, Dns.Endpoint.SameFamily
        epOf((⟨own, port⟩ : fictionet_core.addresses.Endpoint)) epOf(s.remote)) ∧
      ∀ wanted, s.local = some wanted → addrOf(own) = addrOf(wanted)).map fun s => epOf(s.remote)
    deadline := asked.deadline.micros.val ⌈/⌉ 1000, needsEdns := decide (asked.edns = .Required)
    tcpFirst := asked.tcp_first }, valid, named, rfl, rfl, fun server => ?_, rfl, ?_, rfl⟩
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_iff, and_assoc]
    exact exists_congr fun s => and_congr_right fun _ => by rw [and_comm, eq_comm]
  · simp

private theorem Kept.cancelled {set : Settings} {h a : Nat} {request : Request} {path : Path}
    (kept : Kept set run h a request path) :
    Kept set (run ++ [.cancelled h]) h a request path := by
  simpa using kept.snoc (next := []) (fun _ => {
    steps := by simp
    follows := fun p r t use => by
      obtain ⟨_, _, ⟨-, -, -, ⟨_, got, -⟩, -⟩, -⟩ := use.reply
      simp at got
    avoids := by simp
    place := ⟨by simp, ⟨fun goes => by simp [GoesOn] at goes, by simp⟩, by simp, by simp⟩ })
      fun _ => rfl

/-- An event that the resolver does not act on, and that is no reply. -/
private theorem quiet {e : Event} {now : U64} {held : Usize → Option Held}
    (goes : ¬ GoesOn (run ++ [e]) run.length) (got : ∀ route m octets, e ≠ .received route m octets)
    (clock : ∀ now, e ≠ .clock now) : Passes (run := run) (e := e) (held := held) now where
  goes := fun on => absurd on goes
  unheard := fun _ _ _ _ _ _ _ _ _ _ is_ => absurd is_ (got _ _ _)
  later := by
    rw [snoc_length, timeAt_snoc]
    split
    · exact absurd rfl (clock _)
    · exact le_rfl

/-- A lookup is asked for. -/
private theorem Agrees.lookup (agrees : Agrees b ok_ r t run none) {asked : Lookup}
    (keeps : Keeps r r' t t') (now : r'.now = r.now) (draw : r'.draw = r.draw)
    (connections : t'.connections = t.connections) (askable : Askable r.settings asked)
    (new : ∀ slot x, t.held r.settings slot = some x → x.row.state ≠ .Free →
      x.row.handle ≠ asked.handle) {slot : Usize} {was x : Held}
    (at_ : t.held r.settings slot = some was) (free : was.row.state = .Free)
    (begun : Begun r t asked x) (alone : OnlyAt r.settings t t' slot x) {request : Request}
    (asks : Asks b.addresses asked request) :
    Agrees b ok_ r' t' (run ++ [.asked asked.handle.val request]) none := by
  obtain ⟨live, handle⟩ : x.row.state = .Live ∧ x.row.handle = asked.handle := by
    obtain ⟨-, -, _, _, row, -⟩ := begun
    rw [row]; exact ⟨rfl, rfl⟩
  have stands := begun.stands (agrees.built.fits (ok_ := ok_)) agrees.time (agrees.built.addresses ▸ asks)
  rw [← handle] at stands ⊢
  refine agrees.alike keeps now draw (connections ▸ agrees.connections.passes (by simp)) (by simp)
    (agrees.book.asks at_ free alone (by simp [live]) begun.1
      (fun other y at' used => handle ▸ new other y at' used) agrees.time stands) ?_ (by simp)
  intro other y at' used
  by_cases same : other = slot
  · subst same
    cases at'.symm.trans alone.1
    exact begun.sound askable (by rw [agrees.built.settings]; rfl)
      (by rw [agrees.built.addresses]; rfl)
  · exact agrees.sound other y ((alone.2 other same).symm.trans at') used

/-- A cancelled lookup is no more. -/
private theorem Agrees.cancel (agrees : Agrees b ok_ r t run none) (keeps : Keeps r r' t t')
    (now : r'.now = r.now) (draw : r'.draw = r.draw) (connections : t'.connections = t.connections)
    {slot : Usize} {x : Held} (at_ : t.held r.settings slot = some x)
    (used : x.row.state ≠ .Free) (alone : OnlyAt r.settings t t' slot (x.become .Free)) :
    Agrees b ok_ r' t' (run ++ [.cancelled x.row.handle.val]) none := by
  obtain ⟨a, request, stands⟩ := agrees.book.stories slot x at_ used
  obtain ⟨_, kept⟩ := stands.kept
  exact (agrees.leaves keeps now draw connections at_ used alone).ends (.inl rfl) stands.known.1
    stands.known.2 kept.cancelled.ok

/-- The lookup at `slot` spends a unit of its work on something that is no query. -/
theorem Agrees.spends (agrees : Agrees b ok_ r t run none) (keeps : Keeps r r' t t')
    (now : r'.now = r.now) (draw : r'.draw = r.draw) {e : Event}
    (connections : LinksOk (run ++ [e]) r.now t'.connections.val)
    {slot : Usize} {x : Held} (at_ : t.held r.settings slot = some x)
    (live : x.row.state = .Live) {left : Usize} {udp_bytes : U16}
    (less : left.val = x.row.remaining.val - 1) (few : udp_bytes.val ≤ x.row.udp_bytes.val)
    (alone : OnlyAt r.settings t t' slot
      { x with row := { x.row with remaining := left, udp_bytes } })
    (is_ : (∃ server, e = .connect x.row.handle.val server ∧
        StillAsks (settingsOf b ok_) x server) ∧ 0 < x.row.remaining.val ∨
      e = .reduced x.row.handle.val)
    (goes : GoesOn (run ++ [e]) run.length → ∀ slot x, t.held r.settings slot = some x →
      x.row.state ≠ .Free → x.row.state = .Live ∧ r.now.val < x.row.deadline.val) :
    Agrees b ok_ r' t' (run ++ [e]) none := by
  have other : ∀ h, h ≠ x.row.handle.val → Other h e := fun h apart => by
    rcases is_ with ⟨⟨_, rfl, -⟩, -⟩ | rfl <;> constructor <;> simp [Frees, Ne.symm apart]
  have quiet : (∀ now, e ≠ .clock now) ∧
      (∀ h route s, e ≠ .sent h route s) ∧ (∀ h request, e ≠ .asked h request) ∧
      (∀ route m octets, e ≠ .received route m octets) ∧ (∀ h, ¬ Frees h e) ∧
      ∀ key, e ≠ .close key := by
    rcases is_ with ⟨⟨_, rfl, -⟩, -⟩ | rfl <;> simp [Frees]
  obtain ⟨clock, sends, asks, got, frees, closes⟩ := quiet
  have passes : Passes (run := run) (e := e) (held := t.held r.settings) r.now := {
    goes, unheard := fun _ _ _ _ _ _ _ _ _ _ is_ => absurd is_ (got _ _ _)
    later := by
      rw [snoc_length, timeAt_snoc]
      split
      · exact absurd rfl (clock _)
      · exact le_rfl }
  have used : x.row.state ≠ .Free := by simp [live]
  refine agrees.alike keeps now draw connections clock
    (agrees.book.acts at_ used alone frees asks (fun h route s is_ => absurd is_ (sends h route s))
      (.stays used used rfl fun a request stands => ?_)
      (fun other_ y at' used' _ apart a request stands =>
        passes.stands agrees.time at' used' (other _ apart) stands)
      (agrees.book.ways.fewer (.only at_ alone (fun _ => .inr ⟨live, .refl _⟩)
        fun _ y _ _ => .refl y)) nofun)
    (EachSlot.keep (.only at_ alone (Changed := fun x x' => x'.row.state = x.row.state ∧
        (Sound (hostOf b) r.settings r.now x →
          Sound (hostOf b) r.settings r.now x'))
      ⟨rfl, fun sound => sound.spends few⟩ fun _ _ _ _ => ⟨rfl, id⟩) agrees.sound
      fun _ _ same used => ⟨same.1 ▸ used, same.2⟩) sends
    fun key is_ => absurd is_ (closes key)
  obtain ⟨path, kept, ⟨ps, going⟩ | ⟨why, done⟩⟩ := stands
  · obtain ⟨kept, going⟩ := going.spends kept is_ (fun on over => by
      have := (going.bounds.over agrees.time).1 over
      have := (passes.goes on slot x at_ used).2
      omega) less
    exact ⟨path, kept, .inl ⟨ps, going⟩⟩
  · cases live.symm.trans done.state

/-- `take_above` shows an event for what it takes in. -/
theorem Agrees.above (agrees : Agrees b ok_ r t run none) (lawful : MemoryLawful mem)
    (tables : TablesOf mem r t) (tables' : TablesOf mem r' t') (shape : Shape r t)
    {input : Application} {answer : Answer}
    (named : ∀ asked, input = .Lookup asked →
      ∃ n : Dns.Name, n.Valid ∧ DnsQueryWire.nameOf asked.question = Dns.Name.flat n)
    (call : resolver.Resolver.take_above mem r input = ok (answer, r')) :
    ∃ seen, ShowsAbove b.addresses input answer seen ∧ Agrees b ok_ r' t' (run ++ seen) none := by
  have did := take_above_ok lawful tables tables' shape call
  have alike : ∀ {e : Event}, (∀ h, Other h e) → (∀ h request, e ≠ .asked h request) →
      ¬ GoesOn (run ++ [e]) run.length → (∀ route m octets, e ≠ .received route m octets) →
      (∀ now, e ≠ .clock now) → t'.held r.settings = t.held r.settings →
        Book (settingsOf b ok_) r.opened.val (run ++ [e]) (t'.held r.settings) none :=
    fun other asks goes got clock same => by
      rw [same]
      exact agrees.book.passes other asks (quiet goes got clock) agrees.time
        (.refl .refl) agrees.book.ways
  by_cases taken : answer = .Consumed
  · subst taken
    obtain ⟨keeps, now, did⟩ := did
    cases input with
    | Lookup asked =>
      obtain ⟨draw, conns, askable, new, slot, was, x, at_, free, begun, alone⟩ := did
      obtain ⟨request, asks⟩ := asks_some b.addresses (named asked rfl)
      exact ⟨_, ⟨request, asks, rfl⟩,
        agrees.lookup keeps now draw conns askable new at_ free begun alone asks⟩
    | Cancel handle =>
      obtain ⟨draw, conns, slot, x, at_, used, rfl, alone⟩ := did
      exact ⟨_, rfl, agrees.cancel keeps now draw conns at_ used alone⟩
    | ReduceUdp handle bytes =>
      obtain ⟨draw, conns, slot, x, left, at_, live, rfl, few, less, alone⟩ := did
      exact ⟨_, rfl, agrees.spends keeps now draw
        (conns ▸ agrees.connections.passes (by simp)) at_ live less few alone (.inr rfl)
        fun goes => by simp [GoesOn] at goes⟩
    | Entropy draw =>
      obtain ⟨-, held, conns, same⟩ := did
      refine ⟨_, rfl, agrees.next keeps (by simp [timeAt_snoc, now, agrees.time])
        (alike (fun _ => ⟨by simp, by simp, by simp, by simp [Frees]⟩) (by simp)
          (by simp [GoesOn]) (by simp) (by simp) same)
        (by rw [conns, now]; exact agrees.connections.passes (by simp))
        (fun d is_ => .inr (by cases held.symm.trans is_; rfl)) (by rw [now, same]; exact agrees.sound) (by simp)⟩
    | Connected key host remote =>
      obtain ⟨draw, same, new, conn, ⟨-, -, rfl⟩, puts⟩ := did
      refine ⟨_, rfl, agrees.next keeps (by simp [timeAt_snoc, now, agrees.time])
        (alike (fun _ => ⟨by simp, by simp, by simp, by simp [Frees]⟩) (by simp)
          (by simp [GoesOn]) (by simp) (by simp) same)
        (now ▸ (agrees.connections.snoc fun other mem own => ?_).puts puts ?_
          (.connected (conn := { conn with link := .Open key }) rfl))
        (fun d is_ => .inl (draw ▸ is_)) (by rw [now, same]; exact agrees.sound) (by simp)⟩
      · have apart : HasKey own other → ∀ server, Event.connected key.val epOf(conn.remote) ≠
            .connected own.val server := fun has server same => new other mem
          (UScalar.eq_of_val_eq (Event.connected.inj same).1 ▸ has)
        exact ⟨fun link => ⟨by simp, apart (.inl link)⟩, fun link => ⟨by simp, apart (.inr link)⟩⟩
      · rintro own (link | link) <;> cases link
        exact .inr new
    | ConnectFailed _ _ =>
      obtain ⟨draw, same, conn, -, puts⟩ := did
      refine ⟨[], rfl, ?_⟩
      rw [List.append_nil]
      exact agrees.same keeps now (same ▸ agrees.book) (agrees.connections.frees puts)
        (fun _ is_ => draw ▸ is_) (same ▸ agrees.sound)
    | Closed key =>
      obtain ⟨draw, forgot, conn, link, puts⟩ := did
      exact ⟨_, rfl, agrees.closed keeps now draw (agrees.connections.frees puts)
        (fun other mem link' => agrees.connections.gone puts (.inl link) other mem (.inl link'))
        (.inr forgot)⟩
    | Abort key =>
      obtain ⟨draw, forgot, conn, link, puts⟩ := did
      have open_ := (agrees.connections.each conn puts.mem).opened key link
      have links := (agrees.connections.passes (e := .aborted key.val) (by simp)).puts puts
        (fun own has => .inl (.inl (by rcases has with link' | link' <;> cases link'; exact link)))
        (.closing rfl (.last open_))
      have closed := (agrees.tells links (.inl rfl)).closed (t' := t') { keeps with } now draw links
        (fun other mem link' => (puts.others agrees.connections.distinct (.inl link) mem).elim
          (by rintro rfl; cases link') (· (.inl link'))) (.inr forgot)
      exact ⟨_, rfl, by simpa using closed⟩
  · have same : r'.opened = r.opened ∧ r'.settings = r.settings ∧ r'.now = r.now ∧
        r'.draw = r.draw ∧ t' = t := by
      cases answer <;> cases input <;> first
        | contradiction
        | obtain ⟨rfl, is_⟩ := did; rw [is_]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | cases did; exact ⟨rfl, rfl, rfl, rfl, tables'.unique tables⟩
    obtain ⟨opened, settings, now, draw, rfl⟩ := same
    have keeps : Keeps r r' t' t' := ⟨opened, settings, rfl, rfl⟩
    have stays : Agrees b ok_ r' t' run none := agrees.same keeps now agrees.book
      agrees.connections (fun _ is_ => draw ▸ is_) agrees.sound
    by_cases busy : (∃ draw, input = .Entropy draw) ∧ answer = .Busy
    · obtain ⟨⟨_, rfl⟩, rfl⟩ := busy
      exact ⟨_, rfl, agrees.alike keeps now draw (agrees.connections.passes (by simp)) (by simp)
        (alike (fun _ => ⟨by simp, by simp, by simp, by simp [Frees]⟩) (by simp)
          (by simp [GoesOn]) (by simp) (by simp) rfl) agrees.sound (by simp)⟩
    · refine ⟨[], ?_, by rw [List.append_nil]; exact stays⟩
      cases input <;> cases answer <;> first | contradiction | rfl | simp at busy

end DnsResolver

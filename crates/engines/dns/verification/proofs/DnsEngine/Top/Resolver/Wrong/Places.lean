import DnsEngine.Top.Resolver.Places
import DnsEngine.Top.Resolver.Witness
import DnsEngine.Top.Resolver.Wrong.OneLookup
import Millis

/-! # A resolver that closes a connection although a place is free

A lookup needs a new connection. `hasty` gives up a connection that is not in use, and does not look
whether a place is free. `MakesPlace` refuses it (`hasty_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver.Wrong

variable {M L S T C R D P : Type} {slot : Usize} {x : Held}

/-- `give`, but a lookup that needs a connection takes the place of one that is not in use. -/
def hasty (mem : resolver.Memory M L S T C R D P) (r : resolver.Resolver M L S T C R D P) :
    Result (Option Output × resolver.Resolver M L S T C R D P) := do
  let (out, r') ← resolver.Resolver.give mem r
  match out with
  | some (.Connect ..) =>
    let unused ← resolver.Resolver.out_of_use mem r
    match unused with
    | some key => ok (some (.Close key), r')
    | none => ok (out, r')
  | _ => ok (out, r')

/-- A program with the sample resolver can have `r`. -/
private def Reached (r : resolver.Resolver Unit (Slice lookup.LookupRow) (Slice lookup.ServerRow)
    (Slice lookup.Attempt) (Slice connections.ConnectionRow) (Slice round_trips.RoundTrip)
    (Slice fictionet_core.addresses.Address) (Slice U16)) : Prop :=
  ∃ did, Ran sliceMemory Witness.builder did r ∧ ∀ asked answer,
    Did.above (.Lookup asked) answer ∈ did → DnsResponderRun.NameOk asked.question.name

private theorem Reached.call {r r'} (reached : Reached r) {did : Did}
    (call : Call sliceMemory r r' did) (named : ∀ asked answer,
      did = .above (.Lookup asked) answer → DnsResponderRun.NameOk asked.question.name) :
    Reached r' := by
  obtain ⟨before, ran, names_⟩ := reached
  refine ⟨_, .call _ _ _ _ ran call, fun asked answer mem => ?_⟩
  rcases List.mem_append.1 mem with mem | mem
  · exact names_ asked answer mem
  · exact named asked answer (List.mem_singleton.1 mem).symm

/-- The program gives a draw, and the lookup acts. -/
private theorem turns {r t} (reached : Reached r) (tables : TablesOf sliceMemory r t)
    (shape : Shape r t) (one : Alone r t slot x) (goes : x.Goes r.now)
    (due : x.row.next.val ≤ r.now.val) (asks : ∃ k s, x.Asks r.settings k s)
    (alone : ¬ Shared r.settings t x) (place : ∃ conn ∈ t.connections.val, conn.link = .Free)
    (serves : ∀ conn ∈ t.connections.val, conn.link = .Free ∨
      ∃ key, conn.link = .Open key ∧ Serves r.settings t key conn.remote) :
    ∃ held out r' t' x', Reached { r with draw := some held } ∧
      resolver.Resolver.give sliceMemory { r with draw := some held } = ok (some out, r') ∧
      Acted sliceMemory r r' t t' slot x x' out := by
  obtain ⟨_, held, draws⟩ := drawn sliceMemory r
    { id := 0#u16, port := 0#u16, case := Array.repeat 32#usize 0#u8 }
  obtain ⟨out, r', t', x', gives, tables', shape', keeps, acted⟩ :=
    acts sliceMemory_lawful (r := { r with draw := some held }) { tables with } { shape with }
      { one with } goes due asks nofun alone place serves
  exact ⟨held, out, r', t', x', reached.call (.above _ _ draws) (by simp), gives, tables', shape',
    { keeps with }, acted⟩

/-- A lookup asked one of its two servers, and got no reply. It needs a connection to the other one.
A place is free, and `hasty` closes the first connection, which the lookup can still use. -/
theorem hasty_refuted : ¬ MakesPlace sliceMemory Witness.builder (hasty sliceMemory) := by
  intro places
  have lawful := sliceMemory_lawful
  obtain ⟨r, built⟩ := Witness.made
  obtain ⟨r₀, takes⟩ := Witness.taken (.inr rfl) built
  obtain ⟨t, tables, shape⟩ := build_in_shaped lawful _ _ _ built
  obtain ⟨opened, now, -, t', tables', -, addresses, -, free, many, empty⟩ := built_ok lawful built
  cases tables.unique tables'
  have settings := (built_rfc _ _ _ _ _ built).2
  have named : ∀ asked, Application.Lookup Witness.askedBoth = .Lookup asked →
      DnsResponderRun.NameOk asked.question.name := fun _ is_ => by
    cases is_; exact DnsLoaded.Example.origin_ok
  have reached₀ : Reached r₀ := .call ⟨_, .built _ _ _ built, by simp⟩ (.above _ _ takes)
    fun asked _ is_ => named asked (Did.above.inj is_).1
  obtain ⟨_, _, call, t₀, tables₀, shape₀⟩ :=
    take_above_returns lawful ⟨t, tables, shape⟩ (.Lookup Witness.askedBoth) named
  cases ok_inj (takes.symm.trans call)
  obtain ⟨keeps, now₀, -, conns, -, -, slot, _, x, -, -, begun, alone⟩ :=
    take_above_ok lawful tables tables₀ shape takes
  obtain ⟨none_, servers, _, _, row, -, until_⟩ := begun
  -- The lookup, and its two servers.
  have set₀ : r₀.settings = r.settings := keeps.settings
  have one : Alone r₀ t₀ slot x := by
    refine ⟨set₀ ▸ alone.1, by rw [row], by rw [row]; rfl, fun other y apart at_ => ?_⟩
    exact empty other y ((alone.2 other apart).symm.trans (set₀ ▸ at_))
  obtain ⟨work, next, first⟩ : x.row.remaining.val = 3 ∧ x.row.next.val = 0 ∧
      x.row.preferred = none := by
    rw [row, settings, now]; exact ⟨rfl, rfl, rfl⟩
  have late : x.row.deadline.val = 10000 := by
    rw [until_, opened, now, settings]; 
    simp [Witness.askedBoth, Witness.asked, Witness.builder, Nat.ceilDiv_eq_add_pred_div]
  have servers : ∃ s₁ s₂, x.servers = [s₁, s₂] ∧ ∀ s ∈ x.servers,
      s.removed = false ∧ s.tried = false ∧ s.tcp_sends.val = 0 := by
    obtain ⟨own, reach⟩ := Witness.reaches 53#u8
    obtain ⟨own', reach'⟩ := Witness.reaches 54#u8
    rw [addresses] at servers
    obtain ⟨_, _, ⟨_, call, rfl⟩, rest, is_⟩ := List.forall₂_cons_left_iff.1 servers
    obtain ⟨_, _, ⟨_, call', rfl⟩, last, rfl⟩ := List.forall₂_cons_left_iff.1 rest
    cases List.forall₂_nil_left_iff.1 last
    cases ok_inj (reach.symm.trans call)
    cases ok_inj (reach'.symm.trans call')
    exact ⟨_, _, is_, by simp [is_, startOf, lookup.ServerRow.EMPTY]⟩
  obtain ⟨s₁, s₂, servers, fresh⟩ := servers
  have apart := shape₀.apart one.at_
  have asks : ∃ k s, x.Asks r₀.settings k s := by
    obtain ⟨removed, untried, unsent⟩ := fresh s₁ (by simp [servers])
    refine ⟨0#usize, s₁, (next_iff apart).2 ⟨by simp [servers], ?_, ?_⟩⟩
    · simp [askable, removed, one.tcp, UScalar.lt_equiv, unsent, set₀, settings, Witness.builder]
    · rw [first]; simp [untried]
  obtain ⟨a, b, two⟩ := List.length_eq_two.1 (many _ rfl)
  rw [← conns] at two free
  -- It asks for a connection to one server, and the connection opens.
  obtain ⟨_, _, r₁, t₁, _, reached₁, gives₁, tables₁, shape₁, keeps₁, now₁, one₁, acted⟩ :=
    turns reached₀ tables₀ shape₀ one ((goes_iff one.live).2 (by simp [late, work, now₀, now]))
      (by simp [next]) asks
      (fun ⟨_, _, _, _, ⟨conn, mem, link, _⟩, _⟩ => by cases (free conn mem).symm.trans link)
      ⟨a, by simp [two], free a (by simp [two])⟩ fun conn mem => .inl (free conn mem)
  obtain ⟨_, host, _, rfl, -, ⟨k, s, chosen, rfl⟩, ⟨_, _, -, puts⟩, left, less, rfl⟩ |
    ⟨_, _, _, -, -, -, ⟨conn, mem, link, -⟩, -⟩ := acted
  swap
  · cases (free conn mem).symm.trans link
  obtain ⟨r₂, t₂, tables₂, shape₂, takes₂⟩ := connected lawful tables₁ shape₁ (key := 1#u64)
    ⟨_, puts.new_mem, ⟨_, rfl⟩, rfl, rfl⟩ fun conn mem => by
      rcases puts.or_old mem with rfl | old
      · simp [HasKey]
      · simp [HasKey, free conn old]
  obtain ⟨keeps₂, now₂, -, held₂, -, _, opening, puts'⟩ :=
    take_above_ok lawful tables₁ tables₂ shape₁ takes₂
  rw [two] at puts
  obtain ⟨opened_, other, link, remote, vacant, all⟩ :=
    opens ⟨free a (by simp [two]), free b (by simp [two])⟩ puts opening puts'
  have known : ∀ conn ∈ t₂.connections.val, ∀ key, conn.link = .Open key →
      conn = opened_ ∧ key = 1#u64 := fun conn mem key is_ => by
    rcases (all conn).1 mem with rfl | rfl
    · cases link.symm.trans is_; exact ⟨rfl, rfl⟩
    · cases vacant.symm.trans is_
  have one₂ : Alone r₂ t₂ slot _ :=
    ⟨by rw [keeps₂.settings, held₂]; exact one₁.at_, one₁.live, one₁.tcp, fun other y apart at_ =>
      one₁.others other y apart (by rw [keeps₂.settings, held₂] at at_; exact at_)⟩
  have set₂ : r₂.settings = r₀.settings := keeps₂.settings.trans keeps₁.settings
  have time₂ : r₂.now.val = 0 := by rw [now₂, now₁, now₀, now]; rfl
  have mem_ : opened_ ∈ t₂.connections.val := (all _).2 (.inl rfl)
  have place : ∃ conn ∈ t₂.connections.val, conn.link = .Free := ⟨other, (all _).2 (.inr rfl), vacant⟩
  -- It sends its query there.
  obtain ⟨_, _, r₃, t₃, x₃, reached₃, gives₃, tables₃, shape₃, keeps₃, now₃, one₃, acted⟩ :=
    turns (reached₁.call (.give _ gives₁) (by simp) |>.call (.above _ _ takes₂) (by simp)) tables₂
      shape₂ one₂ ((goes_iff one₂.live).2 (by simp [late, time₂, less, work]))
      (by simp [next, time₂]) ⟨k, s, set₂ ▸ chosen⟩
      (fun ⟨_, _, _, _, _, _, y, at_, live, a, flies, _⟩ => by
        obtain ⟨-, rfl⟩ := one₂.is at_ (by simp [live])
        simp [none_] at flies)
      place fun conn mem => ((all conn).1 mem).symm.imp (by rintro rfl; exact vacant) (by
        rintro rfl
        exact ⟨_, link, slot, _, one₂.at_, one₂.live, one₂.tcp, .inl ⟨s,
          List.mem_of_getElem? chosen.1, (fresh s (List.mem_of_getElem? chosen.1)).1,
          remote.symm⟩⟩)
  obtain ⟨_, _, _, rfl, unopened, -⟩ | ⟨s', q, key, sent, chosen', route, ⟨conn, mem, link', there⟩,
    did, conns₃⟩ := acted
  · exact absurd link ((unopened k s (set₂ ▸ chosen) _ mem_ remote).1 _)
  obtain ⟨same, rfl⟩ := known conn mem key link'
  rw [same] at there
  have set₃ : r₃.settings = r.settings := keeps₃.settings.trans (set₂.trans set₀)
  obtain ⟨elsewhere, asks₃⟩ := spent (set := r₃.settings) (by rw [set₃, settings]; rfl) one₂.tcp
    servers fresh apart (shape₃.apart one₃.at_) chosen'.1 (keeps₃.settings ▸ did)
  obtain ⟨flights, ⟨_, next₃, row₃⟩, left₃, -⟩ := did
  -- No reply comes in its wait.
  obtain ⟨taken, r₄, steps, t₄, tables₄, shape₄⟩ :=
    step_returns lawful ⟨t₃, tables₃, shape₃⟩ (Machines.moment 5000000#u64)
  have opened₃ : r₃.opened.val = 0 := by
    rw [keeps₃.opened, keeps₂.opened, keeps₁.opened, keeps.opened, opened]; rfl
  rcases step_ok lawful tables₃ tables₄ steps with
    ⟨-, -, refused⟩ | ⟨-, keeps₄, -, now₄, -, aged, timed⟩
  · simp [opened₃, now₃, time₂] at refused
  have time₄ : r₄.now.val = 5000 := by rw [keeps₄.opened, opened₃] at now₄; simpa using now₄
  have conns₄ : t₄.connections = t₂.connections := by
    refine (Slice.ext _ _ (timed_same timed fun conn mem deadline is_ => ?_)).trans conns₃
    rcases (all conn).1 (conns₃ ▸ mem) with rfl | rfl
    · cases link.symm.trans is_
    · cases vacant.symm.trans is_
  have set₄ : r₄.settings = r₃.settings := keeps₄.settings
  have goes₃ : x₃.Goes r₄.now := by
    have late : x₃.row.deadline.val = 10000 := by rw [row₃]; exact late
    have left₃ : left.val = x₃.row.remaining.val + 1 := left₃
    exact (goes_iff one₃.live).2 (by omega)
  have one₄ : Alone r₄ t₄ slot x₃ := by
    refine ⟨?_, one₃.live, one₃.tcp, fun other y apart at_ => ?_⟩
    · obtain ⟨_, at_, _, over, rfl⟩ := aged.at one₃.at_
      cases ok_inj (goes₃.symm.trans over)
      exact set₄ ▸ at_
    · obtain ⟨y', was, _, over, rfl⟩ := aged.back (set₄ ▸ at_)
      have vacant := one₃.others other y' apart was
      cases ok_inj ((show lookup.over y'.row r₄.now = ok none by simp [lookup.over, vacant]).symm.trans
        over)
      exact vacant
  -- It needs a connection to the other server.
  have unasked : ∀ k s', x₃.Asks r₄.settings k s' → ∀ conn ∈ t₂.connections.val, ∀ key,
      conn.link = .Open key → conn.remote ≠ s'.remote := fun k s' asks conn mem key is_ equal => by
    obtain ⟨rfl, -⟩ := known conn mem key is_
    exact elsewhere k s' (set₄ ▸ asks) (equal.symm.trans there)
  have flies : q ∈ x₃.attempts := by simp [flights]
  have serves : Serves r₄.settings t₄ 1#u64 opened_.remote :=
    ⟨slot, x₃, one₄.at_, one₄.live, one₄.tcp, .inr ⟨q, flies, route⟩⟩
  obtain ⟨held, _, r₅, t₅, x₅, reached₅, gives₅, -, -, -, -, -, acted⟩ :=
    turns (reached₃.call (.give _ gives₃) (by simp) |>.call (.step _ _ steps) (by simp)) tables₄
      shape₄ one₄ goes₃ (by
        rw [show x₃.row.next.val = _ from (congrArg (·.next.val) row₃).trans next₃, sent, time₂, time₄,
          set₂, set₀, settings]
        simp [Witness.builder])
      (set₄ ▸ asks₃)
      (fun ⟨k, s', key, asks, ⟨conn, mem, is_, same⟩, _⟩ =>
        unasked k s' asks conn (conns₄ ▸ mem) key is_ same)
      (conns₄ ▸ place) fun conn mem => ((all conn).1 (conns₄ ▸ mem)).symm.imp
        (by rintro rfl; exact vacant) (by rintro rfl; exact ⟨_, link, serves⟩)
  obtain ⟨_, _, _, rfl, -⟩ | ⟨s', _, key, -, asks, -, ⟨conn, mem, is_, same⟩, -⟩ := acted
  swap
  · exact unasked _ s' asks conn (conns₄ ▸ mem) key is_ same
  -- `hasty` closes the connection that it has.
  have tables₄ : TablesOf sliceMemory { r₄ with draw := some held } t₄ := { tables₄ with }
  have shape₄ : Shape (M := Unit) { r₄ with draw := some held } t₄ := { shape₄ with }
  obtain ⟨found, finds, -⟩ := ok_of_spec (out_of_use_returns tables₄ shape₄)
  have unused := out_of_use_ok tables₄ (fun slot row going =>
    (shape₄.rows slot row going.1).apart) finds
  cases found with
  | none =>
    obtain ⟨_, _, at_, live, -, ⟨k, s', asks, same⟩ | ⟨p, own, -, waits⟩⟩ :=
      unused opened_ (conns₄ ▸ mem_) 1#u64 link
    · obtain ⟨-, rfl⟩ := one₄.is at_ (by simp [live])
      exact unasked k s' asks opened_ mem_ _ link same.symm
    · obtain ⟨-, rfl⟩ := one₄.is at_ (by simp [live])
      obtain rfl : p = q := by simpa [flights, none_] using own
      rw [sent, time₂, time₄, set₄, set₃, settings] at waits
      simp [Witness.builder] at waits
  | some key =>
    obtain ⟨did, ran, names_⟩ := reached₅
    obtain ⟨_, tables', conn, mem, why⟩ := places did _ r₅ key ran names_
      (by simp only [hasty, gives₅, finds, bind_ok]; rfl)
    cases tables₄.unique tables'
    rcases why with closing | ⟨is_, -, unserved | ⟨full, -⟩⟩
    · rcases (all conn).1 (conns₄ ▸ mem) with rfl | rfl
      · cases link.symm.trans closing
      · cases vacant.symm.trans closing
    · obtain ⟨rfl, rfl⟩ := known conn (conns₄ ▸ mem) key is_
      exact unserved serves
    · exact full other (conns₄ ▸ (all _).2 (.inr rfl)) vacant

end DnsResolver.Wrong

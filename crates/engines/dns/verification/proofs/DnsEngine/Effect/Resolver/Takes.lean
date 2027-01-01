import DnsEngine.Effect.Resolver.Closed
import DnsEngine.Lemmas.Resolver.OnlyAt
import DnsEngine.Top.Resolver.Lookup

/-! # What the program's inputs do -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables}

/-- A lookup that is taken in, in the row at `slot`, which was free. -/
def Begun (r : resolver.Resolver M L S T C R D P) (t : Tables) (asked : Lookup) (x : Held) :
    Prop :=
  x.attempts = [] ∧ List.Forall₂ (fun s row => ∃ own, resolver.local_for t.addresses s = ok own ∧
    row = startOf s own) asked.servers.val x.servers ∧
  ∃ (deadline : U64) (servers : Usize), x.row = {
    state := .Live, handle := asked.handle, question := asked.question, deadline
    mode := asked.edns, tcp_first := asked.tcp_first, servers, attempts := 0#usize
    next := r.now, remaining := r.settings.work, tcp := asked.tcp_first
    edns := x.row.edns, udp_bytes := r.settings.udp_reply_bytes, middle_size_tried := false
    preferred := none } ∧ (x.row.edns = true ↔ asked.edns ≠ .Off) ∧
  x.row.deadline.val = min (asked.deadline.micros.val ⌈/⌉ 1000 - r.opened.val)
    (r.now.val + r.settings.work.val * max 300000 r.settings.tcp_wait_ms.val)

/-- The first places of `there` have what `R` asks for each of `asked`. -/
private theorem places_all {α β : Type} {R : α → β → Prop} : ∀ {asked : List α} {there : List β},
    (∀ (k : Nat) x, asked[k]? = some x → ∃ y, there[k]? = some y ∧ R x y) →
      List.Forall₂ R asked (there.take asked.length)
  | [], _, _ => by simp
  | x :: rest, there, each => by
    obtain ⟨y, at_, fits⟩ := each 0 x rfl
    cases there with
    | nil => simp at at_
    | cons first more =>
      obtain rfl : first = y := by simpa using at_
      exact .cons fits (places_all fun k x at_ => each (k + 1) x at_)

/-- A new lookup is in a row that was free. -/
private theorem lookup_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (tables' : TablesOf mem r' t') (shape : Shape r t) {asked : Lookup}
    (askable : Askable r.settings asked)
    (run : resolver.Resolver.lookup mem r asked = ok (.Consumed, r')) :
    Keeps r r' t t' ∧ r'.now = r.now ∧ r'.draw = r.draw ∧ t'.connections = t.connections ∧
      ∃ slot was x, t.held r.settings slot = some was ∧ was.row.state = .Free ∧
        Begun r t asked x ∧ OnlyAt r.settings t t' slot x := by
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  split at run
  · cases ok_inj run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  dsimp only at run
  split at run
  · cases ok_inj run
  obtain ⟨place, free, run⟩ := bind_ok_inv run
  simp only [resolver.Resolver.free_row, tables.lookups, bind_ok] at free
  rcases free_row_ok free with ⟨slot, was, rfl, at_, state⟩ | ⟨rfl, -⟩
  swap
  · cases ok_inj run
  obtain ⟨_, begins, run⟩ := bind_ok_inv run
  cases ok_inj run
  obtain ⟨inside, t₁, row, tables₁, r_, t_, set, ⟨deadline, value, rfl⟩, same, news⟩ :=
    begin_ok lawful tables begins
  obtain rfl := tables₁.unique tables'
  have few := askable.2.2.2.1
  refine ⟨⟨by rw [r_], by rw [r_], by rw [t_], by rw [t_]⟩, by rw [r_], by rw [r_], by rw [t_],
    slot, _, _, by simp only [Tables.held, at_]; rfl, state,
    ⟨by simp [Tables.attemptsOf], ?_, deadline, _, rfl, ?_, value⟩,
    only_at shape.rows inside set (fun j out => same j (by omega)) fun j _ => by rw [t_]⟩
  · refine places_all fun k x at_ => ?_
    obtain ⟨own, finds, here⟩ := news k x at_
    exact ⟨_, List.getElem?_drop.trans here, own, finds, rfl⟩
  · cases asked.edns <;> simp

/-- A smaller size for the replies of a lookup that goes on costs it a unit of work. A
refusal writes the row back as it was. -/
private theorem reduce_udp_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (tables' : TablesOf mem r' t') (shape : Shape r t) {handle : U64} {bytes : U16}
    {answer : Answer}
    (run : resolver.Resolver.reduce_udp mem r handle bytes = ok (answer, r')) :
    answer ≠ .Consumed ∧ t' = t ∧ r' = { r with lookups := r'.lookups } ∨
    answer = .Consumed ∧ (Keeps r r' t t' ∧ r'.now = r.now ∧ r'.draw = r.draw ∧
      t'.connections = t.connections) ∧
      ∃ (slot : Usize) (x : Held) (left : Usize), t.held r.settings slot = some x ∧
        x.row.state = .Live ∧ x.row.handle = handle ∧ bytes.val ≤ x.row.udp_bytes.val ∧
        left.val = x.row.remaining.val - 1 ∧ OnlyAt r.settings t t' slot
          { x with row := { x.row with udp_bytes := bytes, remaining := left } } := by
  obtain ⟨found, finds, run⟩ := bind_ok_inv run
  simp only [resolver.Resolver.with_handle, tables.lookups, bind_ok] at finds
  rcases with_handle_ok finds with ⟨slot, row, rfl, at_, -, has⟩ | ⟨rfl, -⟩
  swap
  · cases ok_inj run
    exact .inl ⟨by simp, tables'.unique tables, rfl⟩
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
  obtain ⟨before, writes⟩ := row_put lawful.lookups tables.lookups takes place
  obtain rfl := Option.some.inj (at_.symm.trans before)
  obtain ⟨⟨state, live⟩, states, run⟩ := bind_ok_inv run
  obtain ⟨rfl, live_⟩ : state = row.state ∧ (live = true → row.state = .Live) := by
    cases is_ : row.state <;> rw [is_] at states <;> cases ok_inj states <;> simp
  obtain ⟨may, mays, run⟩ := bind_ok_inv run
  split at run <;> rename_i refused
  · cases ok_inj run
    refine .inl ⟨by simp, tables'.unique { tables with lookups := ?_ }, rfl⟩
    have : puts row = t.lookups := Slice.ext _ _ (by
      obtain ⟨_, is_⟩ := List.getElem?_eq_some_iff.1 at_
      rw [(writes row).2, ← is_, List.set_getElem_self])
    exact this ▸ (writes row).1
  · obtain ⟨_, spends, run⟩ := bind_ok_inv run
    cases ok_inj run
    obtain ⟨on, fits⟩ : live = true ∧ may = true := by simpa using refused
    have one := changes_row (after := { row with udp_bytes := bytes }) lawful tables takes place rfl
    obtain ⟨t₂, left, less, two, servers, attempts⟩ := spend_ok lawful one.tables one.at_ spends
    obtain rfl := two.tables.unique tables'
    have c := one.trans two
    refine .inr ⟨rfl, c.keeps, slot, _, left, by simp only [Tables.held, at_]; rfl,
      live_ on, has, ?_, less, c.onlyRow shape.rows servers attempts rfl⟩
    have smaller := (ok_inj mays).trans fits
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv] at smaller
    exact smaller.1.2.2.le

/-- `take_above`: what each input that is taken changes. One that is not changes nothing. -/
theorem take_above_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (tables' : TablesOf mem r' t') (shape : Shape r t) {input : Application} {answer : Answer}
    (run : resolver.Resolver.take_above mem r input = ok (answer, r')) :
    match answer with
    | .Consumed => Keeps r r' t t' ∧ r'.now = r.now ∧
      match input with
      | .Lookup asked => r'.draw = r.draw ∧ t'.connections = t.connections ∧
          Askable r.settings asked ∧
          (∀ slot x, t.held r.settings slot = some x → x.row.state ≠ .Free →
            x.row.handle ≠ asked.handle) ∧
          ∃ slot was x, t.held r.settings slot = some was ∧ was.row.state = .Free ∧
            Begun r t asked x ∧ OnlyAt r.settings t t' slot x
      | .Cancel handle => r'.draw = r.draw ∧ t'.connections = t.connections ∧
          ∃ slot x, t.held r.settings slot = some x ∧ x.row.state ≠ .Free ∧
            x.row.handle = handle ∧ OnlyAt r.settings t t' slot (x.become .Free)
      | .ReduceUdp handle bytes => r'.draw = r.draw ∧ t'.connections = t.connections ∧
          ∃ (slot : Usize) (x : Held) (left : Usize), t.held r.settings slot = some x ∧
            x.row.state = .Live ∧ x.row.handle = handle ∧ bytes.val ≤ x.row.udp_bytes.val ∧
            left.val = x.row.remaining.val - 1 ∧ OnlyAt r.settings t t' slot
              { x with row := { x.row with udp_bytes := bytes, remaining := left } }
      | .Entropy draw => r.draw = none ∧ r'.draw = some draw ∧
          t'.connections = t.connections ∧ t'.held r.settings = t.held r.settings
      | .Connected key host remote => r'.draw = r.draw ∧
          t'.held r.settings = t.held r.settings ∧
          (∀ conn ∈ t.connections.val, ¬ HasKey key conn) ∧ ∃ conn, BeingOpened host remote conn ∧
            Puts t.connections.val t'.connections.val conn { conn with link := .Open key }
      | .ConnectFailed host remote => r'.draw = r.draw ∧
          t'.held r.settings = t.held r.settings ∧ ∃ conn, BeingOpened host remote conn ∧
            Puts t.connections.val t'.connections.val conn { conn with link := .Free }
      | .Closed key => r'.draw = r.draw ∧ Each r.settings t t' (Held.Forgot r.now · · key) ∧
          ∃ conn, conn.link = .Open key ∧
            Puts t.connections.val t'.connections.val conn { conn with link := .Free }
      | .Abort key => r'.draw = r.draw ∧ Each r.settings t t' (Held.Forgot r.now · · key) ∧
          ∃ conn, conn.link = .Open key ∧
            Puts t.connections.val t'.connections.val conn { conn with link := .Closing key }
    | _ => match input with
      | .ReduceUdp _ _ => t' = t ∧ r' = { r with lookups := r'.lookups }
      | _ => r' = r := by
  cases input with
  | Lookup asked =>
    obtain ⟨refused, -, same, -⟩ :=
      lookup_rfc mem lawful r r' t t' tables tables' asked answer run
    cases answer with
    | Consumed =>
      obtain ⟨askable, unheld⟩ := not_or.1 (mt refused.2 (by simp))
      have askable := not_not.1 askable
      obtain ⟨keeps, now_, draw, conns, begun⟩ :=
        lookup_ok lawful tables tables' shape askable run
      refine ⟨keeps, now_, draw, conns, askable, fun slot x held busy same => ?_, begun⟩
      obtain ⟨row, at_, rfl⟩ := Option.map_eq_some_iff.1 held
      exact unheld ⟨row, List.mem_of_getElem? at_, busy, same⟩
    | _ => exact same (by simp)
  | Cancel handle =>
    obtain ⟨found, finds, run⟩ := bind_ok_inv run
    simp only [resolver.Resolver.with_handle, tables.lookups, bind_ok] at finds
    rcases with_handle_ok finds with ⟨slot, row, rfl, at_, busy, has⟩ | ⟨rfl, -⟩
    · obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
      obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
      obtain rfl := Option.some.inj
        (at_.symm.trans (row_put lawful.lookups tables.lookups takes place).1)
      cases ok_inj run
      have c := changes_row (after := { row with state := .Free }) lawful tables takes place rfl
      obtain rfl := c.tables.unique tables'
      obtain ⟨keeps, now_, draw, conns⟩ := c.keeps
      exact ⟨keeps, now_, draw, conns, slot, ⟨row, _, _⟩, by simp only [Tables.held, at_]; rfl,
        busy, has, c.onlyRow shape.rows rfl rfl rfl⟩
    · cases ok_inj run; rfl
  | ReduceUdp handle bytes =>
    rcases reduce_udp_ok lawful tables tables' shape run with
      ⟨refused, same⟩ | ⟨rfl, ⟨keeps, now_, draw, conns⟩, reduced⟩
    · cases answer <;> first | exact same | contradiction
    · exact ⟨keeps, now_, draw, conns, reduced⟩
  | Entropy draw =>
    simp only [resolver.Resolver.take_above] at run
    cases held : r.draw with
    | none =>
      rw [held] at run
      cases ok_inj run
      obtain rfl : t' = t := tables'.unique { tables with }
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    | some _ => rw [held] at run; cases ok_inj run; rfl
  | Connected key host remote =>
    simp only [resolver.Resolver.take_above, tables.connections, bind_ok] at run
    obtain ⟨found, finds, run⟩ := bind_ok_inv run
    rcases with_key_ok finds with ⟨_, _, rfl, -⟩ | ⟨rfl, new⟩
    · cases ok_inj run; rfl
    rcases opened_or_not_ok lawful tables run with
      ⟨rfl, rfl, -⟩ | ⟨rfl, _, _, conn, rfl, tables₁, opening, puts⟩
    · rfl
    obtain rfl := tables₁.unique tables'
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, new, conn, opening, puts⟩
  | ConnectFailed host remote =>
    rcases opened_or_not_ok lawful tables run with
      ⟨rfl, rfl, -⟩ | ⟨rfl, _, _, conn, rfl, tables₁, opening, puts⟩
    · rfl
    obtain rfl := tables₁.unique tables'
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, conn, opening, puts⟩
  | Closed key | Abort key =>
    rcases closed_ok lawful tables shape run with
      ⟨rfl, rfl, -⟩ | ⟨rfl, t₁, tables₁, keeps, now_, draw, forgot, puts⟩
    · rfl
    obtain rfl := tables₁.unique tables'
    exact ⟨keeps, now_, draw, forgot, puts⟩

end DnsResolver

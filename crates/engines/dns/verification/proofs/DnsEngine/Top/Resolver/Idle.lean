import DnsEngine.Effect.Resolver.Closes
import DnsEngine.Lemmas.Resolver.Connections

/-! # Which connections a resolver closes -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} (mem : resolver.Memory M L S T C R D P)

/-- The message `q` is the query `a` of the lookup `row`. -/
def QueryOf (row : lookup.LookupRow) (a : lookup.Attempt) (q : Dns.Message) : Prop :=
  ∃ s n, SentBy row.question a s ∧ s.qname = Dns.Name.flat n ∧
    q = DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload

/-- The lookup `row` asks over TCP, and `remote` is a server of it that did not fail. -/
def Wants (t : Tables) (set : resolver.Settings) (slot : Usize) (row : lookup.LookupRow)
    (remote : fictionet_core.addresses.Endpoint) : Prop :=
  t.Going slot row ∧ row.tcp = true ∧
    ∃ s ∈ t.serversOf set slot row, s.removed = false ∧ s.remote = remote

/-- RFC 7766 6.2.3: a resolver closes a connection that the program did not abort only
when the session on it is idle (`ClientSessionIdle`): no lookup over TCP has a query in
flight on it, or can still ask its server. It closes every idle one. -/
def ClosesIdle (mem : resolver.Memory M L S T C R D P)
    (close : resolver.Resolver M L S T C R D P →
      Result (Option Output × resolver.Resolver M L S T C R D P)) : Prop :=
  ∀ (r r' : resolver.Resolver M L S T C R D P) (t : Tables), TablesOf mem r t →
    ∀ out : Option Output, close r = ok (out, r') →
    let flies := fun key slot row a => t.Going slot row ∧ row.tcp = true ∧
      a ∈ t.attemptsOf r.settings slot row ∧ a.route = .Tcp key
    match out with
    | some (.Close key) => ∃ conn ∈ t.connections.val, conn.link = .Closing key ∨
        conn.link = .Open key ∧ ∀ queued outstanding : List Dns.Message,
          (∀ q ∈ queued, ∃ slot row a, Wants t r.settings slot row conn.remote ∧
            QueryOf row a q) →
          (∀ q ∈ outstanding, ∃ slot row a, flies key slot row a ∧ QueryOf row a q) →
          Dns.ClientSessionIdle queued outstanding
    | some _ => False
    | none => ∀ conn ∈ t.connections.val, (∀ key, conn.link ≠ .Closing key) ∧
        ∀ key, conn.link = .Open key → ∃ slot row, Wants t r.settings slot row conn.remote ∨
          ∃ a, flies key slot row a

theorem close_rfc : ClosesIdle mem (resolver.Resolver.next_close mem) := by
  intro r r' t tables out run flies
  -- A connection serves a lookup when one wants it or has a query on it.
  have serves : ∀ {key remote b}, resolver.Resolver.serves mem r key remote = ok b →
      (b = true ↔ ∃ slot row, Wants t r.settings slot row remote ∨ ∃ a, flies key slot row a) := by
    intro key remote b run
    rw [serves_ok tables run]
    refine exists₂_congr fun slot row => ⟨?_, ?_⟩
    · rintro ⟨going, tcp, s | ⟨a, own, on⟩⟩
      · exact .inl ⟨going, tcp, s⟩
      · exact .inr ⟨a, going, tcp, own, on⟩
    · rintro (⟨going, tcp, s⟩ | ⟨a, going, tcp, own, on⟩)
      · exact ⟨going, tcp, .inl s⟩
      · exact ⟨going, tcp, .inr ⟨a, own, on⟩⟩
  rcases next_close_ok tables run with
    ⟨key, conn, member, rfl, closing | ⟨link, idle⟩, -⟩ | ⟨rfl, -, all⟩
  · exact ⟨conn, member, .inl closing⟩
  · have none_ := mt (serves idle).2 Bool.false_ne_true
    refine ⟨conn, member, .inr ⟨link, fun queued outstanding waits asks => ⟨?_, ?_⟩⟩⟩ <;>
      refine List.eq_nil_iff_forall_not_mem.2 fun q held => none_ ?_
    · obtain ⟨slot, row, -, wants, -⟩ := waits q held
      exact ⟨slot, row, .inl wants⟩
    · obtain ⟨slot, row, a, on, -⟩ := asks q held
      exact ⟨slot, row, .inr ⟨a, on⟩⟩
  · intro conn member
    obtain ⟨open_, used⟩ := all conn member
    exact ⟨open_, fun key link => (serves (used key link)).1 rfl⟩

/-- The loop from place `i` on. -/
private theorem out_of_use_ok {r : resolver.Resolver M L S T C R D P} {t : Tables} {key : U64}
    (i : Usize) (run : resolver.Resolver.out_of_use_loop mem r.opened r.now r.draw r.oldest
      r.settings r.lookups r.servers r.attempts r.connections r.round_trips r.addresses r.ports
      t.connections i = ok (some key)) :
    ∃ conn ∈ t.connections.val, conn.link = .Open key ∧
      resolver.Resolver.in_use mem r key conn.remote = ok false := by
  rw [resolver.Resolver.out_of_use_loop.eq_def] at run
  by_cases below : i.val < t.connections.val.length
  · obtain ⟨next, step, after⟩ := Loop.loopIndex_next i (Slice.len t.connections)
      (by simpa using below)
    simp only [show i < Slice.len t.connections by simpa using below, ↓reduceIte, bind_ok,
      index_eq t.connections i below, step] at run
    obtain ⟨opened, is_, run⟩ := bind_ok_inv run
    cases opened with
    | none => exact out_of_use_ok next run
    | some own =>
      obtain ⟨used, uses, run⟩ := bind_ok_inv run
      cases used with
      | true => exact out_of_use_ok next run
      | false =>
        obtain rfl := Option.some.inj (ok_inj run)
        refine ⟨_, List.getElem_mem below, ?_, uses⟩
        unfold connections.ConnectionRow.open at is_
        cases link : (t.connections.val[i.val]).link <;> simp_all
  · simp [show ¬ i < Slice.len t.connections by simpa using below] at run
termination_by t.connections.val.length - i.val
decreasing_by all_goals omega

/-- RFC 7766 6.2.3 closes a connection once no query on it is outstanding. When every
place is taken, a resolver gives up one that lookups may still want later. Each query on
it had its whole wait: the resolver counts it as failed, so none is outstanding. And no
lookup can ask its server next. A connection with one query still inside its wait stays
open. -/
theorem out_of_use_rfc (r : resolver.Resolver M L S T C R D P) (t : Tables)
    (tables : TablesOf mem r t) (key : U64)
    (apart : ∀ slot row, t.Going slot row → (endpoints (t.serversOf r.settings slot row)).Nodup)
    (run : resolver.Resolver.out_of_use mem r = ok (some key)) :
    ∃ conn ∈ t.connections.val, conn.link = .Open key ∧
      ∀ slot row, t.Going slot row → row.tcp = true →
        (∀ a ∈ t.attemptsOf r.settings slot row, a.route = .Tcp key →
          a.sent.val + r.settings.tcp_wait_ms.val ≤ r.now.val) ∧
        ∀ k s, Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s →
          s.remote ≠ conn.remote := by
  simp only [resolver.Resolver.out_of_use, tables.connections, bind_ok] at run
  obtain ⟨conn, member, link, free⟩ := out_of_use_ok mem _ run
  have none_ := mt (in_use_ok tables apart free).2 Bool.false_ne_true
  refine ⟨conn, member, link, fun slot row going tcp =>
    ⟨fun a flies on => ?_, fun k s next same => ?_⟩⟩
  · by_contra early
    exact none_ ⟨slot, row, going, tcp, .inr ⟨a, flies, on, by omega⟩⟩
  · exact none_ ⟨slot, row, going, tcp, .inl ⟨k, s, next, same⟩⟩

end DnsResolver

import DnsEngine.Effect.Resolver.Changes
import DnsEngine.Effect.Resolver.Record
import DnsEngine.Effect.Resolver.Slots

/-! # How a lookup ends or asks again -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' r'' : resolver.Resolver M L S T C R D P} {t t' t'' : Tables} {slot : Usize}
  {row after last : lookup.LookupRow}

/-- `spend`: one unit of work less, if any is left. -/
theorem spend_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (before : t.lookups.val[slot.val]? = some row)
    (run : resolver.Resolver.spend mem r slot = ok r') :
    ∃ t' left, left.val = row.remaining.val - 1 ∧
      Changes mem r r' t t' slot row { row with remaining := left } ∧ t'.servers = t.servers ∧
      t'.attempts = t.attempts := by
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
  obtain rfl := Option.some.inj
    (before.symm.trans (row_put lawful.lookups tables.lookups takes place).1)
  change (if row.remaining > 0#usize then _ else _) = _ at run
  split at run <;> rename_i some_
  · obtain ⟨left, minus, run⟩ := bind_ok_inv run
    cases ok_inj run
    have := sub_val minus
    exact ⟨_, left, by simp at this; omega, changes_row lawful tables takes place rfl, rfl, rfl⟩
  · cases ok_inj run
    exact ⟨_, row.remaining, by simp at some_; omega, changes_row lawful tables takes place rfl,
      rfl, rfl⟩

/-- `end`: the lookup has ended with `why`. -/
theorem end_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (before : t.lookups.val[slot.val]? = some row) {why : Failure} {taken : Taken}
    (run : resolver.Resolver.end mem r slot why = ok (taken, r')) :
    taken = .Ended ∧ ∃ t', Changes mem r r' t t' slot row { row with state := .Ended why } ∧
      t'.servers = t.servers ∧ t'.attempts = t.attempts := by
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
  obtain rfl := Option.some.inj
    (before.symm.trans (row_put lawful.lookups tables.lookups takes place).1)
  cases ok_inj run
  exact ⟨rfl, _, changes_row lawful tables takes place rfl, rfl, rfl⟩

/-- `again_over_tcp`: the lookup asks again over TCP, the server that cut its reply short
first if it may still be asked. -/
theorem again_over_tcp_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (before : t.lookups.val[slot.val]? = some row) {server : Usize} {taken : Taken}
    (run : resolver.Resolver.again_over_tcp mem r slot server = ok (taken, r')) :
    taken = .Again ∧ ∃ t' left s keep, left.val = row.remaining.val - 1 ∧
      (t.serversOf r.settings slot row)[server.val]? = some s ∧
      lookup.eligible s true r.settings.sends_per_server = ok keep ∧
      Changes mem r r' t t' slot row { row with
        attempts := 0#usize, next := r.now, tcp := true, remaining := left
        preferred := if keep then some server else none } ∧
      t'.servers = t.servers ∧ t'.attempts = t.attempts := by
  obtain ⟨servers, gives, run⟩ := bind_ok_inv run
  obtain ⟨s, reads, run⟩ := bind_ok_inv run
  obtain ⟨keep, may, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
  obtain ⟨preferred, prefers, run⟩ := bind_ok_inv run
  obtain ⟨_, spends, run⟩ := bind_ok_inv run
  cases ok_inj run
  obtain rfl := Option.some.inj
    (before.symm.trans (row_put lawful.lookups tables.lookups takes place).1)
  have preferred_ : preferred = if keep then some server else none := by
    cases keep <;> exact (ok_inj prefers).symm
  subst preferred_
  have one := changes_row (after := { row with
    attempts := 0#usize, next := r.now, tcp := true
    preferred := if keep then some server else none }) lawful tables takes place rfl
  obtain ⟨t', left, less, two, servers_, attempts_⟩ := spend_ok lawful one.tables one.at_ spends
  exact ⟨rfl, t', left, s, keep, less,
    servers_of_val tables before gives ▸ (slice_index_iff _ _ _).1 reads, may, one.trans two,
    servers_, attempts_⟩

/-- `again_without_edns`: the lookup asks again with no OPT record, in a new round and at once,
also the server `server`. -/
theorem again_without_edns_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (before : t.lookups.val[slot.val]? = some row) {server : Usize} {taken : Taken}
    (run : resolver.Resolver.again_without_edns mem r slot server = ok (taken, r')) :
    taken = .Again ∧ ∃ t' left s, left.val = row.remaining.val - 1 ∧
      (t.serversOf r.settings slot row)[server.val]? = some s ∧
      Changes mem r r' t t' slot row { row with
        attempts := 0#usize, next := r.now, edns := false, remaining := left
        preferred := none } ∧
      t'.serversOf r.settings slot row =
        ((t.serversOf r.settings slot row).map fresh).set server.val
          { fresh s with next := r.now } ∧
      t'.attempts = t.attempts := by
  obtain ⟨first, product, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, back'⟩, takes', run⟩ := bind_ok_inv run
  obtain ⟨last, sum, run⟩ := bind_ok_inv run
  obtain ⟨⟨own, puts'⟩, part, run⟩ := bind_ok_inv run
  obtain ⟨rounded, round, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, puts₁⟩, place', run⟩ := bind_ok_inv run
  obtain ⟨_, spends, run⟩ := bind_ok_inv run
  cases ok_inj run
  obtain ⟨rfl, own_, writes⟩ :=
    changes_servers lawful tables before takes place takes' product sum part
  obtain ⟨here, puts₁_⟩ := slice_index_mut_ok place'
  rw [new_round_ok round, own_] at here puts₁_
  obtain ⟨s, at_, rfl⟩ := List.getElem?_map .. ▸ here |> Option.map_eq_some_iff.1
  obtain ⟨_, one, servers_, attempts_⟩ := writes
    { row with attempts := 0#usize, next := r.now, edns := false, preferred := none }
    (puts₁ { fresh s with next := r.now }) rfl (by simp [puts₁_, own_])
  obtain ⟨t', left, less, two, same, same'⟩ := spend_ok lawful one.tables one.at_ spends
  refine ⟨rfl, t', left, s, less, at_, one.trans two, ?_, same'.trans attempts_⟩
  rw [← puts₁_, ← servers_]
  simp [Tables.serversOf, same]

/-- A server at a new name: it was not asked for that name. -/
def renewed (now : U64) (s : lookup.ServerRow) : lookup.ServerRow :=
  { s with tried := false, udp_sends := 0#u32, tcp_sends := 0#u32, next := now }

theorem follow_loop_ok {servers after : Slice lookup.ServerRow} {now : U64}
    (run : lookup.follow_loop servers now 0#usize = ok after) :
    after.val = servers.val.map (renewed now) :=
  each_row (loop := fun s i => lookup.follow_loop s now i)
    (fun s i below => by
      rw [lookup.follow_loop.eq_def]; simp [show i < Slice.len s by simpa using below, renewed])
    (fun s i past => by
      rw [lookup.follow_loop.eq_def]; simp [show ¬ i < Slice.len s by simpa using past]) run

/-- `follow`: the lookup goes on for the name that its own is an alias of. -/
theorem follow_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (before : t.lookups.val[slot.val]? = some row) {new : names.Name} {taken : Taken}
    (run : resolver.Resolver.follow mem r slot new = ok (taken, r')) :
    taken = .Again ∧ ∃ t',
      Changes mem r r' t t' slot row { row with
        question := { row.question with «name» := new }, attempts := 0#usize, next := r.now
        tcp := row.tcp_first, preferred := none } ∧
      t'.serversOf r.settings slot row = (t.serversOf r.settings slot row).map (renewed r.now) ∧
      t'.attempts = t.attempts := by
  obtain ⟨first, product, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, back'⟩, takes', run⟩ := bind_ok_inv run
  obtain ⟨last, sum, run⟩ := bind_ok_inv run
  obtain ⟨⟨own, puts'⟩, part, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, renews⟩, follows, run⟩ := bind_ok_inv run
  obtain ⟨_, loops, follows⟩ := bind_ok_inv follows
  cases ok_inj follows
  cases ok_inj run
  obtain ⟨rfl, own_, writes⟩ :=
    changes_servers lawful tables before takes place takes' product sum part
  have renews_ := follow_loop_ok loops
  obtain ⟨t', changes, servers_, attempts_⟩ := writes { row with
    question := { row.question with «name» := new }, attempts := 0#usize, next := r.now
    tcp := row.tcp_first, preferred := none } renews rfl (by simp [renews_])
  exact ⟨rfl, t', changes, by rw [servers_, renews_, own_], attempts_⟩


end DnsResolver

import DnsEngine.Effect.Resolver.Record
import DnsEngine.Record.Resolver.Memory

/-! # What `send` gives and writes -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables}

/-- `send`: the query it gives, and what it writes: the row of the lookup, those of its
servers, and the query among those in flight. -/
theorem send_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t) {slot server : Usize}
    {row : lookup.LookupRow} (at_ : t.lookups.val[slot.val]? = some row)
    {route : fictionet_engine_dns.Route} {draw : Draw} {wait : U64} {out : Output}
    (run : resolver.Resolver.send mem r slot server route draw wait = ok (out, r')) :
    ∃ (t' : Tables) (row' : lookup.LookupRow) (servers servers' : Slice lookup.ServerRow)
        (own own' : Slice lookup.Attempt) («name» : names.Name),
      let a : lookup.Attempt :=
        { route, draw, opt := if row.edns then some row.udp_bytes else none, sent := r.now, server }
      TablesOf mem r' t' ∧
      r' = { r with
        draw := none, lookups := r'.lookups, servers := r'.servers, attempts := r'.attempts } ∧
      t' = { t with lookups := t'.lookups, servers := t'.servers, attempts := t'.attempts } ∧
      out = .Query row'.handle route draw.id { row'.question with «name» } a.opt ∧
      names.Name.with_case row'.question.name draw.case = ok «name» ∧
      servers.val = t.serversOf r.settings slot row ∧
      lookup.record row servers own a wait r.settings.sends_per_server =
        ok (row', servers', own') ∧
      t'.lookups.val = t.lookups.val.set slot.val row' ∧
      t'.serversOf r.settings slot row = servers'.val ∧
      (∀ j, j < slot.val * r.settings.servers.val ∨
          slot.val * r.settings.servers.val + row.servers.val ≤ j →
        t'.servers.val[j]? = t.servers.val[j]?) ∧
      own.val = (t.attempts.val.drop (slot.val * r.settings.work.val)).take r.settings.work.val ∧
      (t'.attempts.val.drop (slot.val * r.settings.work.val)).take r.settings.work.val = own'.val ∧
      ∀ j, j < slot.val * r.settings.work.val ∨
          slot.val * r.settings.work.val + r.settings.work.val ≤ j →
        t'.attempts.val[j]? = t.attempts.val[j]? := by
  simp only [resolver.Resolver.send] at run
  obtain ⟨⟨rows, put⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
  obtain ⟨opt, offers, run⟩ := bind_ok_inv run
  obtain ⟨first, product, run⟩ := bind_ok_inv run
  obtain ⟨begins, product', run⟩ := bind_ok_inv run
  obtain ⟨⟨all, put₁⟩, takes₁, run⟩ := bind_ok_inv run
  obtain ⟨last, sum, run⟩ := bind_ok_inv run
  obtain ⟨⟨servers, puts₁⟩, part, run⟩ := bind_ok_inv run
  obtain ⟨⟨every, put₂⟩, takes₂, run⟩ := bind_ok_inv run
  obtain ⟨ends, sum', run⟩ := bind_ok_inv run
  obtain ⟨⟨own, puts₂⟩, part', run⟩ := bind_ok_inv run
  obtain ⟨⟨row', servers', own'⟩, records, run⟩ := bind_ok_inv run
  obtain ⟨cased, cases_, run⟩ := bind_ok_inv run
  cases ok_inj run
  obtain ⟨here, writes⟩ := row_put lawful.lookups tables.lookups takes place
  obtain rfl := Option.some.inj (at_.symm.trans here)
  obtain ⟨is_, writes₁⟩ := range_put lawful.servers tables.servers takes₁ sum part
  obtain ⟨is_', writes₂⟩ := range_put lawful.attempts tables.attempts takes₂ sum' part'
  rw [mul_val product] at is_ writes₁
  rw [mul_val product'] at is_' writes₂
  obtain ⟨⟨_, -, -, -, -, _, _, _, _, -, -, after, -, -⟩, -, after'⟩ := record_ok records
  obtain ⟨stored, inside, outside⟩ := writes₁ servers' (by
    rw [after, List.length_set]; split <;> simp)
  obtain ⟨stored', inside', outside'⟩ := writes₂ own' (by rw [after', List.length_set])
  have opt_ : opt = if row.edns then some row.udp_bytes else none := by
    split at offers <;> cases ok_inj offers <;> simp_all
  subst opt_
  exact ⟨⟨_, _, _, t.connections, t.roundTrips, t.addresses, t.ports⟩, row', servers, servers',
    own, own', cased,
    { lookups := (writes _).1
      servers := stored
      attempts := stored'
      connections := tables.connections
      roundTrips := tables.roundTrips
      addresses := tables.addresses
      ports := tables.ports },
    rfl, rfl, rfl, cases_, is_, records, (writes _).2, inside, outside, is_', inside', outside'⟩
end DnsResolver

import DnsEngine.Effect.Resolver.Begin
import DnsEngine.Effect.Resolver.Rows
import DnsEngine.Top.Resolver.Servers

/-! # What a resolver takes in -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} (mem : resolver.Memory M L S T C R D P)

/-- A lookup can be asked: it is no zone transfer, which this resolver sends on no way
(`AxfrQueryTransportOk`, RFC 1035 4.2.1), nor an incremental one, and it names servers a
query can go to: some, no more than there is room for, each an `Endpoint.Valid`, and none
twice. -/
def Askable (set : resolver.Settings) (asked : fictionet_engine_dns.Lookup) : Prop :=
  (∀ id n opt on, Dns.AxfrQueryTransportOk
    (DnsQueryWire.queryMessage id n asked.question.qtype asked.question.qclass opt) on) ∧
  asked.question.qtype.val ≠ 251 ∧ asked.servers.val ≠ [] ∧
  asked.servers.val.length ≤ set.servers.val ∧
  (∀ s ∈ asked.servers.val, Dns.Endpoint.Valid epOf(s.remote)) ∧
  (asked.servers.val.map fun s => epOf(s.remote)).Nodup

/-- A lookup is taken in exactly when it is `Askable`, its handle is free and a place is.
Then it has the work and the size of a reply that the resolver was built with, and the
time the program gave it, or that of its work with the longest wait each when that is
shorter. One not taken in changes nothing, and only a missing place makes the resolver
busy. -/
def TakesIn (mem : resolver.Memory M L S T C R D P)
    (take : resolver.Resolver M L S T C R D P → Application →
      Result (Answer × resolver.Resolver M L S T C R D P)) : Prop :=
  ∀ (r r' : resolver.Resolver M L S T C R D P) (t t' : Tables), TablesOf mem r t →
    TablesOf mem r' t' → ∀ (asked : fictionet_engine_dns.Lookup) (answer : Answer),
    take r (.Lookup asked) = ok (answer, r') →
    let held := ∃ row ∈ t.lookups.val, row.state ≠ .Free ∧ row.handle = asked.handle
    let full := ∀ row ∈ t.lookups.val, row.state ≠ .Free
    (answer = .Refused ↔ ¬ Askable r.settings asked ∨ held) ∧
    (answer = .Busy ↔ Askable r.settings asked ∧ ¬ held ∧ full) ∧
    (answer ≠ .Consumed → r' = r) ∧
    (answer = .Consumed → ∃ (slot : Usize) (was row : lookup.LookupRow),
      t.lookups.val[slot.val]? = some was ∧ was.state = .Free ∧ t'.Going slot row ∧
      row.handle = asked.handle ∧ row.question = asked.question ∧
      row.deadline.val = min (asked.deadline.micros.val ⌈/⌉ 1000 - r.opened.val)
        (r.now.val + r.settings.work.val * max 300000 r.settings.tcp_wait_ms.val) ∧
      row.remaining = r.settings.work ∧ row.udp_bytes = r.settings.udp_reply_bytes ∧
      row.attempts.val = 0 ∧ row.next = r.now ∧
      (t'.serversOf r.settings slot row).map (·.remote) = asked.servers.val.map (·.remote))

theorem lookup_rfc (lawful : MemoryLawful mem) : TakesIn mem (resolver.Resolver.take_above mem) := by
  intro r r' t t' tables tables' asked answer run held full
  obtain ⟨sound, answers, iff⟩ := servers_rfc asked.servers r.settings.servers
  have askable : Askable r.settings asked ↔
      asked.question.qtype ≠ 252#u16 ∧ asked.question.qtype ≠ 251#u16 ∧ sound = true := by
    have kind : ∀ n : U16, (asked.question.qtype ≠ n ↔ asked.question.qtype.val ≠ n.val) := fun n =>
      not_congr ⟨congrArg _, UScalar.eq_of_val_eq⟩
    rw [iff, kind, kind]
    refine and_congr_left' ⟨fun h is_ => ?_, fun h id n opt on asks => ?_⟩
    · exact h 0#u16 [] none .udp ⟨_, List.mem_singleton.2 rfl, is_⟩ rfl
    · obtain ⟨_, member, is_⟩ := asks
      cases List.mem_singleton.1 member
      exact absurd is_ h
  simp only [resolver.Resolver.take_above, resolver.Resolver.lookup, answers, bind_ok] at run
  split at run
  · rename_i refused
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    have : ¬ Askable r.settings asked := by
      rw [askable]; rintro ⟨axfr, ixfr, rfl⟩; simp [axfr, ixfr] at refused
    simp [this]
  rename_i sound_
  have asks : Askable r.settings asked := by
    rw [askable]; simpa [and_assoc, and_left_comm] using sound_
  obtain ⟨found, finds, run⟩ := bind_ok_inv run
  simp only [resolver.Resolver.with_handle, tables.lookups, bind_ok] at finds
  rcases with_handle_ok finds with ⟨slot, row, rfl, at_, has⟩ | ⟨rfl, none_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (by simpa using run))
    have : held := ⟨row, List.mem_of_getElem? at_, has⟩
    simp [this]
  have unheld : ¬ held := fun ⟨row, member, has⟩ => none_ row member has
  simp only [Option.isSome_none, core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨place, free, run⟩ := bind_ok_inv run
  simp only [resolver.Resolver.free_row, tables.lookups, bind_ok] at free
  rcases free_row_ok free with ⟨slot, was, rfl, at_, state⟩ | ⟨rfl, taken⟩
  · obtain ⟨_, begins, run⟩ := bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    have : ¬ full := fun all => all was (List.mem_of_getElem? at_) state
    refine ⟨by simp [asks, unheld], by simp [this], by simp, fun _ => ?_⟩
    obtain ⟨inside, t₁, row, tables₁, -, -, set, ⟨deadline, value, rfl⟩, -, news⟩ :=
      begin_ok lawful tables begins
    obtain rfl : t₁ = t' := tables₁.unique tables'
    refine ⟨slot, was, _, at_, state, ⟨by rw [set, List.getElem?_set_self inside], rfl⟩, rfl, rfl,
      value, rfl, rfl, rfl, rfl, begin_remotes rfl news⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    have : full := taken
    simp [asks, unheld, this]

end DnsResolver

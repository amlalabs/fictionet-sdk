import DnsEngine.Effect.Resolver.Send
import DnsEngine.Effect.Resolver.UdpWays

/-! # A query over UDP -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} (mem : resolver.Memory M L S T C R D P)

/-- A lookup over UDP, when it acts, sends one query, and only when it can:
* RFC 1035 7.2: to a server that `Next` allows and whose own wait is over;
* RFC 5452 9.2: with the ID and the port of the draw the resolver holds. The port is in
  `QueryPortRange`, none of those the program excluded, and of no other query in flight.
  A draw with another port is dropped;
* RFC 1035 7.2 and RFC 1123 6.1.3.3: with a wait for its reply 50 to 100% above the mean
  of the round trips between the two addresses, or above the first guess when there is
  none (`TimeoutOk`). RFC 1123 6.1.3.3 asks for an upper bound: five minutes, which is
  below that wait when the mean is above 200 seconds. -/
def SendsOnlyWhatItMay (mem : resolver.Memory M L S T C R D P)
    (act : resolver.Resolver M L S T C R D P → Usize →
      Result (Option Output × resolver.Resolver M L S T C R D P)) : Prop :=
  ∀ (r r' : resolver.Resolver M L S T C R D P) (t t' : Tables), TablesOf mem r t →
    TablesOf mem r' t' → ∀ (slot : Usize) (row : lookup.LookupRow), t.Going slot row →
    row.tcp = false → (endpoints (t.serversOf r.settings slot row)).Nodup →
    ∀ out : Option Output, act r slot = ok (out, r') →
    let next := Next row (t.serversOf r.settings slot row) r.settings.sends_per_server
    let fits := fun port : U16 => Dns.QueryPortRange (DnsQueryWire.u16Fin port) ∧
      Dns.PortExclusionsUnavailable (t.ports.val.map DnsQueryWire.u16Fin)
        (· ≠ DnsQueryWire.u16Fin port) ∧ ¬ PortTaken t r.settings port
    match out with
    | some (.Query handle route id question opt) => ∃ draw k server after predicted wait,
        r.draw = some draw ∧ r'.draw = none ∧ fits draw.port ∧
        next k server ∧ server.next.val ≤ r.now.val ∧
        handle = row.handle ∧ id = draw.id ∧
        route = .Udp ⟨server.local, draw.port⟩ server.remote ∧
        names.Name.with_case row.question.name draw.case = ok question.name ∧
        question.qtype = row.question.qtype ∧ question.qclass = row.question.qclass ∧
        opt = (if row.edns then some row.udp_bytes else none) ∧
        round_trips.mean t.roundTrips server.local server.remote = ok predicted ∧
        t'.lookups.val[slot.val]? = some after ∧ after.next.val = r.now.val + wait ∧
        let expected := (predicted.getD r.settings.first_round_trip_ms).val
        (wait = 300000 ∧ 300000 < (3 * expected + 1) / 2 ∨
          Dns.Resolver.TimeoutOk r.settings.retry_least_ms.val expected wait)
    | some (.Failed handle why) => handle = row.handle ∧ why = .NoServers ∧ ∀ k s, ¬ next k s
    | some _ => False
    | none => (∀ k s, next k s → r.now.val < s.next.val) ∨
        (∃ k s, next k s ∧ s.next.val ≤ r.now.val) ∧
          (r.draw = none ∨ ∃ draw, r.draw = some draw ∧ ¬ fits draw.port ∧ r'.draw = none)

theorem udp_rfc (lawful : MemoryLawful mem) :
    SendsOnlyWhatItMay mem (resolver.Resolver.act mem) := by
  intro r r' t t' tables tables' slot row going udp apart out run next fits
  have fits_ : ∀ {port}, fits port ↔ PortFits t r.settings port := by
    intro port
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    simp only [Dns.PortExclusionsUnavailable, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact ⟨fun h held => h _ held rfl, fun h own held same =>
      h (UScalar.eq_of_val_eq (by simpa [DnsQueryWire.u16Fin] using same) ▸ held)⟩
  obtain ⟨none_, rfl, -⟩ | ⟨some_, servers, over, gives, round, run⟩ :=
    act_ways lawful tables going.1 apart run
  · exact ⟨rfl, rfl, none_⟩
  simp only [udp, Bool.false_eq_true, ↓reduceIte] at run
  cases udp_ways lawful tables going.1 apart gives round some_ run with
  | waits _ _ none_ => exact .inl none_
  | noDraw k s chosen due none_ => exact .inr ⟨⟨k, s, chosen, due⟩, .inl none_⟩
  | drops k s draw chosen due holds unfit =>
    exact .inr ⟨⟨k, s, chosen, due⟩, .inr ⟨draw, holds, mt fits_.1 unfit, rfl⟩⟩
  | sends k s draw mean wait chosen due holds fit means waits sent =>
    obtain ⟨t₁, after, _, _, _, _, cased, tables₁, r_, -, rfl, name_, -, records, rows, -⟩ :=
      send_ok lawful tables going.1 sent
    obtain rfl := tables₁.unique tables'
    obtain ⟨⟨until_, until_value, after_, -⟩, -⟩ := record_ok records
    have same : after.handle = row.handle ∧ after.question = row.question :=
      ⟨congrArg (·.handle) after_, congrArg (·.question) after_⟩
    refine ⟨draw, k, s, after, mean, wait.val, holds, by rw [r_], fits_.2 fit, chosen, due, same.1,
      rfl, rfl, same.2 ▸ name_, same.2 ▸ rfl, same.2 ▸ rfl, rfl, means, ?_,
      by rw [after_]; exact until_value, waits⟩
    rw [rows, List.getElem?_set_self (List.getElem?_eq_some_iff.mp going.1).1]

end DnsResolver

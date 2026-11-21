import IpHostRules

/-!
# Never stuck, and Identification that never repeats

* `ipsecReceive_total` (never stuck): for every SA database and every protected
  datagram, `IpsecReceive` has an outcome. It is either accepted under the
  selected SA or discarded, as RFC 4301 5.2 and RFC 4302 3.4 / RFC 4303 3.4
  process every inbound protected packet; the receive rules never leave a
  packet without one.
* `counter_identification_unique` (satisfiable): a sender that originates one
  non-atomic datagram per tick, the `n`-th with Identification `n mod 2^16`,
  meets `Ipv4IdentificationUnique` (RFC 791 3.2, RFC 6864 4.2, 4.3) whenever
  the maximum datagram lifetime is at most 2^16 ticks, however long it keeps
  sending, every datagram with the same source, destination and protocol.
  `counter_sends` shows it sends.
-/

namespace FictionetSpec.Ip.Host
namespace Witness

open Classical in
/-- Every inbound protected datagram has an outcome under every SA database
(RFC 4302 3.4, RFC 4303 3.4): the receive rules are never stuck. -/
theorem ipsecReceive_total (crypto : IpsecTransforms) (sas : List IpsecSa) (d : Delivery) :
    ∃ after result, IpsecReceive crypto sas d after result := by
  by_cases h : ∃ a sequence nh payload, IpsecUnfragmented d ∧ IpsecSelect sas d a ∧
      a.Valid ∧ IpsecStructure d ∧
      IpsecSequenceFits a d sequence ∧ crypto.openPacket a sequence d = some (nh, payload) ∧
      (d.protocol = 51 → nh = byteAt d.payload 0 ∧
        payload = d.payload.drop ((byteAt d.payload 1 + 2) * 4))
  · obtain ⟨a, sequence, nh, payload, whole, selected, valid, structureOk, sequenceOk, verified,
      ah⟩ := h
    exact ⟨_, _, .accept a sequence nh payload whole selected valid structureOk sequenceOk
      verified ah⟩
  · exact ⟨_, _, .discard h⟩

end Witness
end FictionetSpec.Ip.Host

namespace FictionetSpec.Ip
namespace Witness

/-- The `n`-th datagram the counter sender originates: `base` with
Identification `n mod 2^16`, More Fragments set or Don't Fragment clear as
`base` has it. -/
def counterDatagram (base : Ipv4Datagram) (n : Nat) : Ipv4Datagram :=
  { base with header := { base.header with identification := BitVec.ofNat 16 n } }

/-- One datagram per tick, from tick 0 on. -/
def counterTrace (base : Ipv4Datagram) (count : Nat) : List (Nat × Ipv4Datagram) :=
  (List.range count).map (fun n => (n, counterDatagram base n))

theorem counter_sends (base : Ipv4Datagram) (count : Nat) :
    (counterTrace base count).length = count := by
  simp [counterTrace]

theorem counter_identification_unique (base : Ipv4Datagram) (lifetime count : Nat)
    (positive : 0 < lifetime) (bounded : lifetime ≤ 2 ^ 16) :
    Ipv4IdentificationUnique lifetime (counterTrace base count) := by
  refine ⟨positive, ?_⟩
  intro i j t1 t2 d1 d2 ne hi hj _ _ before within same
  simp only [counterTrace, List.getElem?_map, Option.map_eq_some_iff] at hi hj
  obtain ⟨n1, hn1, e1⟩ := hi
  obtain ⟨n2, hn2, e2⟩ := hj
  obtain ⟨_, hn1'⟩ := List.getElem?_eq_some_iff.mp hn1
  obtain ⟨_, hn2'⟩ := List.getElem?_eq_some_iff.mp hn2
  simp only [List.getElem_range] at hn1' hn2'
  subst hn1' hn2'
  simp only [Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨rfl, rfl⟩ := e2
  have := same.2.2.2
  simp only [counterDatagram] at this
  have eq := congrArg BitVec.toNat this
  simp only [BitVec.toNat_ofNat] at eq
  omega

end Witness
end FictionetSpec.Ip

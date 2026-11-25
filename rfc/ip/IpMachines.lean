import IpHostRules

/-!
# Identification that never repeats

* `counter_identification_unique` (satisfiable): a sender that originates one
  non-atomic datagram per tick, the `n`-th with Identification `n mod 2^16`,
  meets `Ipv4IdentificationUnique` (RFC 791 3.2, RFC 6864 4.2, 4.3) whenever
  the maximum datagram lifetime is at most 2^16 ticks, however long it keeps
  sending, every datagram with the same source, destination and protocol.
  `counter_sends` shows it sends.
* Octet reads over `natBytes` (`be32_at`, `natBytes_length`).
-/

namespace FictionetSpec.Ip.Host
namespace Witness

/-! ## Octets

Big-endian reads over octets written by `natBytes`, used by the encoders'
proofs (`protocols/ip`). -/

theorem beNat_append_left (p r : List UInt8) (n : Nat) :
    beNat (p ++ r) p.length n = beNat r 0 n := by
  unfold beNat
  congr 1
  funext acc k
  simp [byteAt, List.getElem?_append_right]

theorem be32_natBytes (x : Nat) (r : List UInt8) : be32 (natBytes 4 x ++ r) 0 = x % 2 ^ 32 := by
  simp only [be32, beNat, natBytes, byteAt, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some,
    UInt8.toNat_ofNat', Nat.zero_add]
  omega

theorem be32_at (p : List UInt8) (x : Nat) (r : List UInt8) :
    be32 (p ++ natBytes 4 x ++ r) p.length = x % 2 ^ 32 := by
  rw [List.append_assoc]
  unfold be32
  rw [beNat_append_left]
  exact be32_natBytes x r

theorem natBytes_length (n x : Nat) : (natBytes n x).length = n := by
  simp [natBytes]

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

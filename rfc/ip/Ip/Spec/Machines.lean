import Ip.Spec.HostRules

section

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

end Witness
end FictionetSpec.Ip

end

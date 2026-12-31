import RfcFormUdp

/-! # Sockets of one size

When every socket has queues of `octets` octets and none is refitted, the sizes of the sockets say what one size for
the whole host says: a datagram is lost and a send is refused by `octets`, and a BIND finds no place when as many
ports are bound as there are sockets. This holds along the events of `RunStep`. The two calls that change the sockets,
`grow` and `refit`, are new with sockets of their own sizes: with one size for the host no such call was read. -/

set_option autoImplicit false

namespace Udp.Host

/-- `count` sockets, each of `octets` octets, one of them for every receive port. -/
structure OneSize (octets count : Nat) (q : Run) : Prop where
  size : q.sockets.OfSize octets
  count : q.sockets.length = count
  ports : q.host.ports.Nodup
  bound : ∀ p ∈ q.host.ports, ∃ s ∈ q.sockets, s.port = some p
  boots : ∀ p ∈ q.host.bootstrap, p ∈ q.host.ports

variable {Message : Type} {octets count : Nat} {q q' : Run}

end Udp.Host

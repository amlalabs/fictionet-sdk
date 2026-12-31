import RfcFormIpHost

/-!
# Witnesses: a packet that the link cannot take is not offered to it

RFC 791 3.2: "The maximum sized datagram that can be transmitted through the next network is called the maximum
transmission unit (MTU)." A host that offers the link a longer packet, and tells the transport that the network failed when
the link refuses it, is refused.
-/

namespace FictionetSpec.Ip.Host.Whole.TooLongWitnesses

open FictionetSpec.Ip.Host

variable {cfg : HostConfig} {ch : Choices} {q q' : State} {now clockMs bytes tos : Nat} {req : SendRequest}
  {why : StackBoundary.SendRefusal} {nextHop : List UInt8}

theorem too_long_offered4_refuted (long : cfg.mtu4 < bytes) :
    ¬ Step cfg ch q (.send4Unsent now clockMs req why nextHop bytes tos) q' :=
  fun step => absurd step.2.1 (Nat.not_le.mpr long)

theorem too_long_offered6_refuted (long : (q.cfg6 cfg).mtu6 < bytes) :
    ¬ Step cfg ch q (.send6Unsent now req why nextHop bytes tos) q' :=
  fun step => absurd step.2.1 (Nat.not_le.mpr long)

end FictionetSpec.Ip.Host.Whole.TooLongWitnesses

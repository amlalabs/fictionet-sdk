import StackProofs.Acceptance.Refused

/-! # A send refused too early

A stack that answers "invalid state" to a send, on a connection that takes data and has positions left, has no reason that
`SendRefused` allows. Nor has one that answers "too large" to an IPv4 datagram the interface takes whole, when IP has heard
nothing of any path, or to one that stays inside the host and that it receives: in both cases the socket's queue is as long as the
datagram, and how much waits in it is left open, so a queue that is only full is no reason. All are said of the call alone: no theorem carries
them to a whole run of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

theorem early_refusal_refuted (o : Offsets) (s : Settings) (r : Records) (g : Program) (h : sockets.TcpHandle)
    (count : Option Usize) (takes : ¬ TakesNoData o s r g h) (left : ¬ PositionsUsed o s r g h) :
    ¬ SendRefused o s r g h count .InvalidState := by
  rintro (_ | no | no)
  · exact takes no
  · exact left no

theorem large_refusal_refuted (s : Settings) (r : Records) (g : Program) (addressing : iface.Addressing) (h : sockets.UdpHandle)
    (len : Nat) (to_ : sockets.udp.UdpTo) (v4 : isV6 to_.remote.address = false) (nothing : r.ipLog = [])
    (now : Nat) (takes : 28 + len ≤ min s.mtu.val s.ip.mtu.val) (size : 28 + len ≤ 65535)
    (queue : len ≤ (g.udpQueues h).payload_bytes.val) :
    ¬ DatagramRefused s r g addressing now h len to_ .TooLarge := by
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | ⟨-, more⟩ | ⟨-, more⟩ | ⟨-, -, _, st, run, less⟩ | longer)
  · simp [v4, headers] at more
    omega
  · obtain ⟨_, -, less⟩ | more := more
    · simp only [MoreThanReceived, hostTakes, v4, Bool.false_eq_true, ite_false, headers, receives4,
        FictionetSpec.Ip.Host.Whole.emtu4Of] at less
      have mtu (st : IpEvolvedState) : (st.hostConfig s.ip).mtu4 = s.ip.mtu.val := rfl
      have least (st : IpEvolvedState) : (st.hostConfig s.ip).emtu4 = max 576 s.ip.mtu.val := rfl
      split at less <;> simp only [mtu, least] at less <;> omega
    · simp [v4, headers] at more
      omega
  · rw [nothing] at run
    obtain ⟨-, -, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, empty, -⟩, -⟩ := runs_nil_eq run
    rw [pathTakes, empty] at less
    simp [v4, headers, HostPaths.sendLimit, discovers, Whole.Pmtu4Cache.limit, Whole.Pmtu4Cache.empty, Whole.State.cfg6,
      HostConfig.withLinkMtu6, IpEvolvedState.hostConfig, IpEvolvedState.hosts, hostsOfConfig, Whole.Hosts.now,
      RfcFormIpReading.ipHostAt] at less
    omega
  · omega

/-- A datagram that stays inside the host is not too large for the link, nor for a path, when the host receives one of its
length. -/
theorem inside_refusal_refuted (s : Settings) (r : Records) (g : Program) (addressing : iface.Addressing) (h : sockets.UdpHandle)
    (len now : Nat) (to_ : sockets.udp.UdpTo) (stays : StaysHere s r now (RfcFormIpReading.ipAddrOf to_.remote.address))
    (received : ¬ IpNow s r (MoreThanReceived s (isV6 to_.remote.address) len))
    (size : headers (isV6 to_.remote.address) + len ≤ 65535) (queue : len ≤ (g.udpQueues h).payload_bytes.val) :
    ¬ DatagramRefused s r g addressing now h len to_ .TooLarge := by
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | ⟨leaves, -⟩ | ⟨-, more⟩ | ⟨-, leaves, -⟩ | longer)
  · exact leaves stays
  · exact more.elim received (by omega)
  · exact leaves stays
  · omega

end StackAccept

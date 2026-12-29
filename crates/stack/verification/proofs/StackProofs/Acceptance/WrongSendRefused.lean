import StackProofs.Acceptance.Refused

/-! # A send refused too early

A stack that answers "invalid state" to a send, on a connection that takes data and has positions left, has no reason that
`SendRefused` allows. Nor has one that answers "too large" to an IPv4 datagram the interface takes whole, when IP has heard
nothing of any path. Both are said of the call alone: no theorem carries them to a whole run of the stack. -/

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
    (now : Nat) (takes : 28 + len ≤ min s.mtu.val s.ip.mtu.val) (size : 28 + len ≤ 65535) :
    ¬ DatagramRefused s r g addressing now h len to_ .TooLarge := by
  rintro (_ | _ | _ | _ | _ | _ | _ | more | ⟨-, _, st, run, less⟩)
  · simp [v4, headers] at more
    omega
  · rw [nothing] at run
    obtain ⟨-, -, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, empty, -⟩, -⟩ := runs_nil_eq run
    rw [empty] at less
    simp [v4, headers, HostPaths.sendLimit, discovers, Whole.Pmtu4Cache.limit, Whole.Pmtu4Cache.empty, Whole.State.cfg6,
      HostConfig.withLinkMtu6, IpEvolvedState.hostConfig, IpEvolvedState.hosts, hostsOfConfig, Whole.Hosts.now,
      RfcFormIpReading.ipHostAt] at less
    omega

end StackAccept

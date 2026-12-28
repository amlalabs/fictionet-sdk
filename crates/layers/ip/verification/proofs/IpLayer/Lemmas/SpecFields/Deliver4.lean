import RfcFormIpHost

/-! # Named views of an IPv4 ICMP arrival

Views of `RecvIcmp4` refusing to hand an error up and of the answer `Answer4`
gives to an accepted ICMPv4 message without errors (the condition under which
`Pmtu4Cache.observeIcmp` learns is `Pmtu4Learns`, in `Pmtu4`). Each
view is a structure with one named field per conjunct of the spec's text, in
the spec's order and with the spec's text, and the theorems between them;
proofs read and build the facts by name. -/

set_option autoImplicit false

open Machines

namespace FictionetSpec.Ip.Host

/-- The facts whose absence `RecvIcmp4 … .none` states (RFC 1122 3.2.2,
4.1.3.3, 4.2.3.9): an accepted ICMP error quoting a datagram of a supported
transport, with its witnesses, by name. -/
structure RecvIcmp4QuotedFields (cfg : HostConfig) (p : List UInt8) (link : LinkCast)
    (timestamps : Bool) : Type where
  accepted : IcmpAccepted4 cfg p link timestamps
  quote : List UInt8
  protocol : Nat
  error_quote : errorQuote4 (icmp4Message (payload4 p)) = some quote
  quoted_protocol : FictionetSpec.Ip.deliveredQuotedProtocol4 quote = some protocol
  upper : cfg.upper4 protocol = true

/-- `RecvIcmp4 … .none`, from a refutation of its named facts. -/
theorem RecvIcmp4QuotedFields.none_of {cfg : HostConfig} {p : List UInt8} {link : LinkCast}
    {timestamps : Bool}
    (hview : RecvIcmp4QuotedFields cfg p link timestamps → False) :
    RecvIcmp4 cfg p link .none timestamps := by
  rintro ⟨x_accepted, x_quote, x_protocol, x_error_quote, x_quoted_protocol, x_upper⟩
  exact hview ⟨x_accepted, x_quote, x_protocol, x_error_quote, x_quoted_protocol, x_upper⟩

end FictionetSpec.Ip.Host

namespace FictionetSpec.Ip.Host.Whole

open FictionetSpec.Ip (Ipv4Datagram Icmp4Action Icmp6Action Icmp4ErrorContext Ipv4Arrival
  Ipv6Arrival Icmp4ErrorResponse Icmp6ReportFor Icmp6RejectionReport Icmp4AllowedAction
  Icmp6AllowedAction Icmp4Cause Icmp6Cause Ipv4Encodes Ipv6Encodes Ipv6Error ipv4Meaning
  icmp4Meaning Ipv4IdentificationUnique Ipv6IdentificationUnique Ipv6Split
  Ipv6Fragmentation Ipv6Parts natBytes)

/-- A Redirect that is not acceptable changes nothing. -/
theorem redirect_let_go {cfg : HostConfig} {ch : Choices} {st : HostPaths} {sender : List UInt8} {k : PathKey}
    {g : List UInt8} (no : ¬ RedirectAcceptable4 cfg st sender k g) : RedirectKept4 cfg ch st sender k g st :=
  ⟨⟨fun yes => (no yes).elim, fun _ => rfl⟩, fun _ yes => (no yes).elim⟩

/-- An acceptable one is followed, and its entry is the one IPv4 entry left. -/
theorem redirect_followed {cfg : HostConfig} {ch : Choices} {st st' : HostPaths} {sender : List UInt8} {k : PathKey}
    {g : List UInt8} (good : RedirectAcceptable4 cfg st sender k g) (took : Redirected cfg st sender k g st')
    (alone : ∀ e ∈ st'.routes, e.key.ipv6 = false → st'.route k = some e) : RedirectKept4 cfg ch st sender k g st' :=
  ⟨⟨fun _ => took, fun no => (no good).elim⟩, fun _ _ => alone⟩

/-- How `Answer4` answers an accepted ICMPv4 message `d` without errors (RFC 792,
RFC 1122 3.2.2), with its witnesses, by name. -/
structure Answer4ResponseFields (cfg : HostConfig) (ch : Choices) (now : Nat) (st : HostPaths)
    (p : List UInt8) (act : Icmp4Action)
    (owe : List StackBoundary.Frame) (st' : HostPaths) (d : Ipv4Datagram) : Type where
  x : FictionetSpec.Ip.Icmp4Message
  dest_spec : Option (List UInt8)
  meaning : icmp4Meaning d.payload = some x
  spec_dest : SpecDest cfg false (destination4 p) dest_spec
  frag_reply : Bool
  received_at : Option Nat
  transmitted_at : Option Nat
  received_clock : Nat
  transmitted_clock : Nat
  allowed :
    let qSrc := match (generalizing := false) x with
      | .redirect _ _ q => source4 q
      | _ => dest_spec.getD []
    let qTos := match (generalizing := false) x with
      | .redirect _ _ q => FictionetSpec.Ip.v4Tos q
      | _ => 0
    let replyKey : PathKey := match (generalizing := false) act with
      | .reply out => key4Datagram out
      | _ => ⟨false, dest_spec.getD [], source4 p, FictionetSpec.Ip.v4Tos p⟩
    let replyLimit := min cfg.mtu4 (st.sendLimit cfg replyKey)
    let emtuS := if frag_reply then none else some replyLimit
    Icmp4AllowedAction (hostAddresses cfg)
      (fun g => cfg.onNet4 (natBytes 4 g.toNat) = true)
      (fun dst gw => FirstHop cfg st ⟨false, qSrc, natBytes 4 dst.toNat, qTos⟩ (natBytes 4 gw.toNat))
      (addr4 (dest_spec.getD [])) emtuS received_at transmitted_at received_clock
      transmitted_clock ch.timestamps [] d x act
  outcome :
    let qSrc := match (generalizing := false) x with
      | .redirect _ _ q => source4 q
      | _ => dest_spec.getD []
    let qTos := match (generalizing := false) x with
      | .redirect _ _ q => FictionetSpec.Ip.v4Tos q
      | _ => 0
    let replyKey : PathKey := match (generalizing := false) act with
      | .reply out => key4Datagram out
      | _ => ⟨false, dest_spec.getD [], source4 p, FictionetSpec.Ip.v4Tos p⟩
    let replyLimit := min cfg.mtu4 (st.sendLimit cfg replyKey)
    match (generalizing := false) act with
    | .reply out =>
        ((Carries4Reply replyLimit out owe ∧
          (frag_reply = true → replyLimit < out.header.totalLength.toNat)) ∨
         (owe = [] ∧ ¬ ∃ hop, FirstHop cfg st (key4Datagram out) hop)) ∧
        st' = st
    | .updateRoute dst g _ => owe = [] ∧
        let k : PathKey := ⟨false, qSrc, natBytes 4 dst.toNat, qTos⟩
        RedirectKept4 cfg ch st (source4 p) k (natBytes 4 g.toNat) st'
    | .toTransport _ (.destinationUnreachable c nextMtu q) =>
        owe = [] ∧
        if c.toNat = 4 ∧ !ch.transportValidatedPmtu then
          TooBigReceived4 cfg st now (key4 q) ((nextMtu.map BitVec.toNat).getD 0)
            (FictionetSpec.Ip.v4TotalLength q) (FictionetSpec.Ip.v4HeaderLen q) st'
        else st' = st
    | _ => owe = [] ∧ st' = st

/-- The answer `Answer4` asks of an accepted ICMPv4 message `d` without errors, from its
named facts. -/
theorem Answer4ResponseFields.spec {cfg : HostConfig} {ch : Choices} {now : Nat}
    {st : HostPaths} {p : List UInt8} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} {st' : HostPaths} {d : Ipv4Datagram}
    (hview : Answer4ResponseFields cfg ch now st p act owe st' d) :
        ∃ x spec, icmp4Meaning d.payload = some x ∧
          SpecDest cfg false (destination4 p) spec ∧
          let qSrc := match x with
            | .redirect _ _ q => source4 q
            | _ => spec.getD []
          let qTos := match x with
            | .redirect _ _ q => FictionetSpec.Ip.v4Tos q
            | _ => 0
          let replyKey : PathKey := match (generalizing := false) act with
            | .reply out => key4Datagram out
            | _ => ⟨false, spec.getD [], source4 p, FictionetSpec.Ip.v4Tos p⟩
          let replyLimit := min cfg.mtu4 (st.sendLimit cfg replyKey)
          ∃ (fragReply : Bool), ∃ rAt tAt rc tc,
            let emtuS := if fragReply then none else some replyLimit
            Icmp4AllowedAction (hostAddresses cfg)
              (fun g => cfg.onNet4 (natBytes 4 g.toNat) = true)
              (fun dst gw => FirstHop cfg st ⟨false, qSrc, natBytes 4 dst.toNat, qTos⟩ (natBytes 4 gw.toNat))
              (addr4 (spec.getD [])) emtuS rAt tAt rc tc ch.timestamps []
              d x act ∧
            match (generalizing := false) act with
            | .reply out =>
                ((Carries4Reply replyLimit out owe ∧
                  (fragReply = true → replyLimit < out.header.totalLength.toNat)) ∨
                 (owe = [] ∧ ¬ ∃ hop, FirstHop cfg st (key4Datagram out) hop)) ∧
                st' = st
            | .updateRoute dst g _ => owe = [] ∧
                let k : PathKey := ⟨false, qSrc, natBytes 4 dst.toNat, qTos⟩
                RedirectKept4 cfg ch st (source4 p) k (natBytes 4 g.toNat) st'
            | .toTransport _ (.destinationUnreachable c nextMtu q) =>
                owe = [] ∧
                if c.toNat = 4 ∧ !ch.transportValidatedPmtu then
                  TooBigReceived4 cfg st now (key4 q) ((nextMtu.map BitVec.toNat).getD 0)
                    (FictionetSpec.Ip.v4TotalLength q) (FictionetSpec.Ip.v4HeaderLen q) st'
                else st' = st
            | _ => owe = [] ∧ st' = st := by
  obtain ⟨x_x, x_dest_spec, x_meaning, x_spec_dest, x_frag_reply, x_received_at, x_transmitted_at,
      x_received_clock, x_transmitted_clock, x_allowed, x_outcome⟩ := hview
  exact ⟨x_x, x_dest_spec, x_meaning, x_spec_dest, x_frag_reply, x_received_at, x_transmitted_at,
      x_received_clock, x_transmitted_clock, x_allowed, x_outcome⟩

end FictionetSpec.Ip.Host.Whole

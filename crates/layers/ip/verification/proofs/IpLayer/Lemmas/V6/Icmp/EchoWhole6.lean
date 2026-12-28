import IpLayer.Lemmas.V6.Icmp.V6Told

/-! # An ICMPv6 message in a packet put together from fragments (`v6.echo_whole`)

The host answers an Echo Request (`v6_echo_whole_reads`). Any other message that IP did not hold for a transport leaves
nothing (`unanswered6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `v6.echo_whole` with its message read. -/
theorem v6_echo_whole_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {read : Option fictionet_proto_ip.icmp.Message} (reads : v6.message_of header at_ p = ok read) :
    v6.echo_whole mem host now header at_ p =
      match read with
      | some (.V6EchoRequest _ request) => do
        let host1 ← if host.icmp.len >= host.icmp.count then Host.settle_owed mem host now else ok host
        v6.echo mem host1 header at_ request p
      | _ => ok host := by
  conv_lhs => unfold v6.echo_whole; rw [reads, bind_ok]
  cases read with
  | none => rfl
  | some message => cases message <;> rfl

/-- **The rules ask for no answer to a message `x` that is no Echo Request.** `quiet`: nothing in it is for a
transport, or it is a Packet Too Big below 1280 octets (RFC 8201 4). -/
theorem unanswered6 {cfg : HostConfig} (q : Whole.State) (now : Nat) {p : List UInt8} {at_ : Nat} {x : Icmp6Message}
    (clean : ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p at_ (limit6 p - at_)) e)
    (means : icmp6Meaning (slice p at_ (limit6 p - at_)) = some x)
    (other : ∀ code ident sequence data, x ≠ .echoRequest code ident sequence data)
    (quiet : RecvIcmp6 cfg p .none true ∨ ∃ mtu quote,
      icmp6Meaning (slice p at_ (limit6 p - at_)) = some (.packetTooBig mtu quote) ∧ mtu.toNat < ipv6MinMtu) :
    ∃ act, Answer6 (q.cfg6 cfg) ipChoices now q.paths q.sent6 q.sent6Frag (room6 cfg q) p at_ act [] q.sent6Frag q.paths true
        q.pmtu6Slots ∧
      ∀ protocol y, act = .toUpperLayer protocol y → RecvIcmp6 cfg p .none true := by
  have goes : ∀ {act} (refused : Bool), (refused = true → ∃ mtu quote, x = .packetTooBig mtu quote ∧
        (mtu.toNat < ipv6MinMtu ∨ (source6 quote, destination6 quote) ∉ q.sent6)) →
      Icmp6AllowedAction (protocolConfig6 cfg) ipChoices.recognizes6 refused (nodeAddresses cfg)
        (addr6 (source6 p)) (addr6 (destination6 p)) (slice p at_ (limit6 p - at_)) x act false true →
      (match act with
        | .reply _ => False
        | .toUpperLayer _ _ => RecvIcmp6 cfg p .none true
        | _ => True) →
      ∃ act, Answer6 (q.cfg6 cfg) ipChoices now q.paths q.sent6 q.sent6Frag (room6 cfg q) p at_ act [] q.sent6Frag q.paths true
          q.pmtu6Slots ∧
        ∀ protocol y, act = .toUpperLayer protocol y → RecvIcmp6 cfg p .none true := by
    intro act refused small allowed up
    refine ⟨act, ⟨fun _ => ⟨x, refused, means, small, allowed, ?_⟩, fun ⟨e, has⟩ => absurd has (clean e)⟩, ?_⟩
    · cases act with
      | reply => exact up.elim
      | toUpperLayer _ y => cases y <;> exact ⟨rfl, rfl, by simp [ipChoices, RfcFormIpReading.ipHostChoices]⟩
      | _ => exact ⟨rfl, rfl, rfl⟩
    · rintro _ _ rfl
      exact up
  cases about : errorQuote6 x with
  | some quote =>
    by_cases small : ∃ mtu quote, x = .packetTooBig mtu quote ∧ mtu.toNat < ipv6MinMtu
    · obtain ⟨mtu, quote, rfl, small⟩ := small
      exact goes (act := .discard) true (fun _ => ⟨_, _, rfl, .inl small⟩) (by simp [Icmp6AllowedAction, means]) trivial
    · have up := quiet.resolve_right fun ⟨mtu, quote, again, less⟩ =>
        small ⟨mtu, quote, Option.some.inj (means.symm.trans again), less⟩
      have allowed := error_allowed (cfg := protocolConfig6 cfg) (n := nodeAddresses cfg)
        (source := addr6 (source6 p)) (destination := addr6 (destination6 p)) (fragments := true) means about
        fun mtu quote same => by by_contra less; exact small ⟨mtu, quote, same, by omega⟩
      refine goes false nofun allowed ?_
      cases deliveredQuotedProtocol6 quote with
      | none => trivial
      | some => exact up
  | none =>
    cases x with
    | echoRequest => exact absurd rfl (other _ _ _ _)
    | echoReply code ident sequence data =>
      refine goes (act := .toIcmpUser (.echoReply code ident sequence data)) false nofun ?_ trivial
      have fragment : icmp6NdNoFragmentType (icmpType (slice p at_ (limit6 p - at_))) = false := by
        rw [type_of_meaning means]; decide
      simp [Icmp6AllowedAction, Icmp6MessageAction, means, fragment]
    | otherInformational =>
      exact goes (act := .discard) false nofun
        (by simp [Icmp6AllowedAction, Icmp6MessageAction, means, ipChoices, RfcFormIpReading.ipHostChoices]) trivial
    | _ => cases about

end IpLayerV6

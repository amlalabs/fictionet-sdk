import IpLayer.Lemmas.V6.Icmp.EchoPathRead

/-! # Two cases for a Packet Too Big handled at IP -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Only Packet Too Big quoting ICMPv6 can write the cache. The continuation
`post` describes how the caller relates the new host and the new estimates. -/
def Reports (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig) (q : Whole.State) (now : U64)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (p : Slice U8)
    (post : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → HostPaths → Prop) : Prop :=
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  ∀ mtu : U32, 1280 ≤ mtu.val →
    icmp6Meaning m = some (.packetTooBig (BitVec.ofNat 32 mtu.val) (m.drop 8)) →
    if deliveredQuotedProtocol6 (m.drop 8) = some 58 then
      ∃ out paths, v6.echo_path mem host now h at_ p mtu = ok out ∧ post out paths ∧
        echoReplyTooBigPaths6 (q.cfg6 cfg) q.paths now.val (held6 q)
          (.packetTooBig (BitVec.ofNat 32 mtu.val) (m.drop 8)) paths q.pmtu6Slots
    else v6.echo_path mem host now h at_ p mtu = ok host

variable {cfg : HostConfig} {q : Whole.State} {now : Nat} {p : Bytes} {at_ : Nat} {frag : Bool}
  {x : Icmp6Message} {refused : Bool} {act : Icmp6Action}

theorem answer_report {mtu : BitVec 32} {quote : Bytes} {paths : HostPaths}
    (clean : ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p at_ (limit6 p - at_)) e)
    (means : icmp6Meaning (slice p at_ (limit6 p - at_)) = some (.packetTooBig mtu quote))
    (icmp : deliveredQuotedProtocol6 quote = some 58)
    (effect : echoReplyTooBigPaths6 (q.cfg6 cfg) q.paths now (held6 q) (.packetTooBig mtu quote) paths q.pmtu6Slots) :
    Answer6 (q.cfg6 cfg) ipChoices now q.paths q.sent6 q.sent6Frag (room6 cfg q) p at_ .discard [] q.sent6Frag
      paths frag q.pmtu6Slots (held6 q) := by
  refine ⟨fun _ => ⟨_, false, means, nofun, ?_, rfl, rfl, effect⟩, fun ⟨e, bad⟩ => absurd bad (clean e)⟩
  simp [ipChoices, RfcFormIpReading.ipHostChoices, icmp]

/-- The other silent answers either have no such quote, or report less than the minimum. -/
theorem answer_unchanged
    (clean : ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p at_ (limit6 p - at_)) e)
    (means : icmp6Meaning (slice p at_ (limit6 p - at_)) = some x)
    (small : refused = true → ∃ mtu quote, x = .packetTooBig mtu quote ∧
        (mtu.toNat < ipv6MinMtu ∨ (source6 quote, destination6 quote) ∉ q.sent6))
    (allowed : Icmp6AllowedAction (protocolConfig6 cfg) ipChoices.recognizes6 refused (nodeAddresses cfg)
        (addr6 (source6 p)) (addr6 (destination6 p)) (slice p at_ (limit6 p - at_)) x act false frag)
    (silent : ∀ out, act ≠ .reply out)
    (other : ∀ mtu quote, x = .packetTooBig mtu quote → deliveredQuotedProtocol6 quote = some 58 →
      act = .discard ∧ mtu.toNat < ipv6MinMtu) :
    Answer6 (q.cfg6 cfg) ipChoices now q.paths q.sent6 q.sent6Frag (room6 cfg q) p at_ act [] q.sent6Frag
      q.paths frag q.pmtu6Slots (held6 q) := by
  refine ⟨fun _ => ⟨x, refused, means, small, ?_, ?_⟩, fun ⟨e, bad⟩ => absurd bad (clean e)⟩
  · cases x with
    | packetTooBig mtu quote =>
      by_cases icmp : deliveredQuotedProtocol6 quote = some 58
      · simpa [ipChoices, RfcFormIpReading.ipHostChoices, icmp] using (other _ _ rfl icmp).1
      · simp [icmp]; exact allowed
    | _ => exact allowed
  · cases act with
    | reply => exact absurd rfl (silent _)
    | toUpperLayer _ y => cases y <;> exact ⟨rfl, rfl, rfl⟩
    | discard =>
      refine ⟨rfl, rfl, ?_⟩
      change echoReplyTooBigPaths6 _ _ _ _ x _ _
      cases x with
      | packetTooBig mtu quote =>
        simp only [echoReplyTooBigPaths6]
        rw [ite_eq_right (fun h => Nat.not_le.mpr (other _ _ rfl (reply_protocol h.1)).2 h.2.1)]
        trivial
      | _ => rfl
    | _ => exact ⟨rfl, rfl, rfl⟩

end IpLayerV6

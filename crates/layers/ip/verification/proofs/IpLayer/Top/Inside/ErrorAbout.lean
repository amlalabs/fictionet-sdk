import IpLayer.Lemmas.FrontFittingLoop
import IpLayer.Lemmas.V4.Base.Icmp4Meaning
import IpLayer.Top.Error4.Refused
import IpLayer.Top.Form.Taken
import IpLayer.Top.Inside.Written4
import IpLayer.Top.Inside.Written6
import IpLayer.Top.Runs.Answers4

/-! # The ICMP error about a datagram of the host itself names its protocol

`ErrorAbout`: the host that takes such an error in can tell from the quote which transport it is for. The errors that IP makes
when a transport hands a datagram back are of this kind. -/

open Aeneas.Std
open IpLayerWire IpLayerHost IpLayerV4 IpLayerV6 IpLayerOwedSource
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The octets are a whole and valid ICMP error whose quote names the protocol `n`, as the rules read it. -/
inductive ErrorAbout (n : Nat) (b : List UInt8) : Prop
  | four {quote : List UInt8} (plain : Simple4 b) (icmp : v4Protocol b = 1) (valid : ∀ spec, ValidIcmp (control4 b spec))
      (error : errorQuote4 (icmp4Message (payload4 b)) = some quote) (names : deliveredQuotedProtocol4 quote = some n)
  | six {quote : List UInt8} {upper : Nat} {x : Icmp6Message} {code : BitVec 8} {pointer : BitVec 32} (plain : Simple6 b 58)
      (valid : ∀ e, ¬ Icmp6HasError (addr6 (source6 b)) (addr6 (destination6 b)) (slice b 40 (limit6 b - 40)) e)
      (means : icmp6Meaning (slice b 40 (limit6 b - 40)) = some x)
      (error : x = .destinationUnreachable code quote ∨ x = .parameterProblem code pointer quote) (long : 40 ≤ quote.length)
      (version : v6Version quote = 6) (names : chainUpperAt (v6NextHeader quote) 0 (quote.drop 40) = some (n, upper))
      (eligible : quotedTransportEligible quote n (40 + upper) = true)

/-- An error that quotes the datagram `p`. -/
theorem CarriesUnreachable.about {p quote : List UInt8} {f : StackBoundary.Frame} {out : Ipv4Datagram}
    (carries : CarriesUnreachable quote f out) (quoted : Icmp4Quote p quote) (formed : WellFormed4 p) (other : v4Protocol p ≠ 6) :
    ErrorAbout (v4Protocol p) f.bytes := by
  obtain ⟨code, valid, means, -⟩ := carries.message
  obtain ⟨-, long, kind, -, rest⟩ := icmp4Meaning_cases _ _ means
  have size := congrArg List.length rest
  rw [List.length_drop] at size
  obtain ⟨plain, protocol, -, -⟩ := simple4_of_encodes carries.encodes (by rw [carries.size, size]; omega) carries.whole.2
    carries.whole.1
  obtain ⟨-, -, -, -, -, payload⟩ := meaning4_reads carries.encodes.2.2.2.2
  obtain ⟨some_, version, ihl, header⟩ := quote_header quoted formed.trusted
  obtain ⟨⟨after, whole⟩, -⟩ := quoted
  have named : v4Protocol p = v4Protocol quote := by
    rw [← whole]; unfold v4Protocol byteAt; rw [List.getElem?_append_left (by omega)]
  have names : deliveredQuotedProtocol4 quote = some (v4Protocol p) := by
    simp [deliveredQuotedProtocol4, quotedProtocol, some_, version, ihl, ← named, quotedTransportEligible, other]
  refine .four plain (protocol.trans carries.icmp) (fun spec => ⟨?_, ?_, ?_⟩) ?_ names
  · by_contra wrong
    exact valid .badChecksum ⟨by omega, by rw [payload]; exact wrong⟩
  · exact le_of_le_of_eq long (congrArg List.length payload)
  · exact .inl ⟨by simp [control4, ← payload, kind, icmpError4], by simp [control4, ← payload, kind]⟩
  · rw [← payload, rest]
    simp [icmp4Message, kind, errorQuote4]

/-- The error of an ICMPv6 host, right after the header, about a packet `p` that has no extension header. -/
theorem HandBack6From.about {wide cfg : HostConfig} {ch : Whole.Choices} {now : Nat} {past : List Nat} {p : List UInt8}
    {group : Bool} {why : HandBack} {f : StackBoundary.Frame} (back : HandBack6From wide cfg ch now past p group why (some f))
    {n : Nat} (plain : Simple6 p n) (other : n ≠ 6) (next : v6NextHeader f.bytes = nhIcmpv6) : ErrorAbout n f.bytes := by
  obtain ⟨_, _, -, cause, report, port, transport, ⟨-, -, -, -, answer⟩, same⟩ := back
  obtain _ | ⟨out, x⟩ := report
  · exact same.elim
  obtain ⟨rfl, -⟩ := same
  obtain ⟨-, -, -, -, for_, ⟨packet, off, encodes, -, tail, ⟨valid, means, -⟩, quoted⟩, -, -⟩ := answer.2
  obtain ⟨formed, -, body⟩ := encodes6_icmp encodes next
  obtain rfl : off = 40 := by
    have meaning := encodes.2.2.1
    unfold ipv6Meaning at meaning
    split at meaning
    · rw [walk6_upper (by rw [next]; decide) (.inl next)] at meaning
      cases meaning
      injection tail with _ is
      exact is.symm
    · cases meaning
  replace body : packet.body = slice f.bytes 40 (limit6 f.bytes - 40) := body.trans (by simp [limit6, payloadLength6])
  have source : BitVec.ofNat 128 (v6Src f.bytes) = addr6 (source6 f.bytes) := by
    rw [source6_eq _ formed.1, addr6, beNat_natBytes, Nat.mod_eq_of_lt (show v6Src f.bytes < 256 ^ 16 from beNat_lt _ 8 16)]
  have destination : BitVec.ofNat 128 (v6Dst f.bytes) = addr6 (destination6 f.bytes) := by
    rw [destination6_eq _ formed.1, addr6, beNat_natBytes, Nat.mod_eq_of_lt (show v6Dst f.bytes < 256 ^ 16 from beNat_lt _ 24 16)]
  rw [body, source, destination] at valid
  rw [body] at means
  have upper := plain.upper
  simp only [UpperHeader, List.mem_cons, List.not_mem_nil, or_false, not_or] at upper
  obtain ⟨code, pointer, quote, error⟩ : ∃ code pointer quote,
      x = .destinationUnreachable code quote ∨ x = .parameterProblem code pointer quote := by
    cases why
    · obtain ⟨_, rfl⟩ := transport rfl
      obtain ⟨-, quote, is⟩ := for_
      exact ⟨_, _, quote, .inr is⟩
    · cases port rfl
      obtain ⟨quote, is⟩ := for_
      exact ⟨_, 0, quote, .inl is⟩
  have is : quote = p.take 1232 := by
    have whole : p.take (v6ErrorInspectLength p) = p := by
      apply List.take_of_length_le
      have size : 40 + v6PacketPayloadLength p = p.length := plain.size
      simp [v6ErrorInspectLength, plain.next, upper, nhHopByHop, size]
    rcases error with rfl | rfl <;> exact quoted.2.trans (by rw [whole]; rfl)
  have long := plain.formed.1
  have octet {i : Nat} (first : i < 40) : byteAt quote i = byteAt p i := by
    unfold byteAt; rw [is, List.getElem?_take_of_lt (by omega)]
  refine .six (upper := 0) (by have := simple6_of_encodes encodes (by rw [next]; decide); rwa [next] at this) valid means error ?_
      ?_ ?_
    (by simp [quotedTransportEligible, other])
  · rw [is, List.length_take]; omega
  · unfold v6Version; rw [octet (by omega)]; exact plain.formed.2.1
  · rw [show v6NextHeader quote = n from (octet (by omega)).trans plain.next, chainUpperAt_step]
    simp [upper, nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth]

/-- It goes from the address that the packet went to, or from another of the node. -/
theorem HandBack6From.source {wide cfg : HostConfig} {ch : Whole.Choices} {now : Nat} {past : List Nat} {p : List UInt8}
    {group : Bool} {why : HandBack} {f : StackBoundary.Frame} (back : HandBack6From wide cfg ch now past p group why (some f)) :
    source6 f.bytes = destination6 p ∨ wide.own6 (source6 f.bytes) = true := by
  obtain ⟨_, _, -, _, report, -, -, ⟨-, -, -, -, answer⟩, same⟩ := back
  obtain _ | ⟨out, x⟩ := report
  · exact same.elim
  obtain ⟨rfl, -⟩ := same
  obtain ⟨long, -, -, -, -, ⟨_, _, encodes, -⟩, -, -, -, unicast, other⟩ := answer.2
  have value (b : List UInt8) (at_ : Nat) : (BitVec.ofNat 128 (beNat b at_ 16)).toNat = beNat b at_ 16 :=
    Nat.mod_eq_of_lt (beNat_lt b at_ 16)
  rw [source6_eq _ (Witness.encodes6_len encodes), destination6_eq p long]
  by_cases single : (errorAddresses6 wide cfg).unicastDst (BitVec.ofNat 128 (v6Dst p))
  · have same := congrArg BitVec.toNat (unicast single)
    exact .inl (congrArg (natBytes 16) ((value _ 8).symm.trans (same.trans (value p 24))))
  · have own : wide.own6 (natBytes 16 (BitVec.ofNat 128 (v6Src f.bytes)).toNat) = true := (other single).1
    exact .inr (by rwa [show (BitVec.ofNat 128 (v6Src f.bytes)).toNat = v6Src f.bytes from value _ 8] at own)

end IpLayerTop

import Ip.Facts.EncodeUnique
import RfcFormIpHost.State
import StackProofs.Top.Accept.MessagesWire

/-! # What IP's rules say of a plain Echo Request

A `PlainEcho` is accepted by IP's rules, and `Answer4` leaves exactly one owed frame for it, its reply
(`AnswersEcho`), or none when the reply has no first hop. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open RfcFormIpReading (ipWire)

set_option autoImplicit false

namespace StackAccept

variable {held : List (Nat × Nat)} {most : Nat} {p : List U8} {cfg : HostConfig} {link : StackBoundary.LinkCast}

theorem headerLen_plain (first : octet p 0 = 0x45) : v4HeaderLen (ipWire p) = 20 := by
  simp [v4HeaderLen, v4Ihl, byteAt_ipWire, first]

/-- The datagram that a plain packet carries. -/
theorem plain_meaning (plain : PlainPacket held most p) (ts : Bool) :
    ∃ d, ipv4Meaning (ipWire p) false ts = some d ∧ d.payload = ipWire (p.drop 20) ∧ d.header.options = [] ∧
      d.header.src = BitVec.ofNat 32 (long p 12) ∧ d.header.dst = BitVec.ofNat 32 (long p 16) := by
  obtain ⟨first, -, total, least, -⟩ := plain
  have header := headerLen_plain first
  have ihl : v4Ihl (ipWire p) = 5 := by simp [v4Ihl, byteAt_ipWire, first]
  have length : v4TotalLength (ipWire p) = p.length := by rw [v4TotalLength, be16_ipWire, total]
  have none_ : slice (ipWire p) 20 (v4HeaderLen (ipWire p) - 20) = [] := by simp [slice, header]
  have framed : (frameIpv4Options 20 []).error = none ∧ (frameIpv4Options 20 []).items = [] := by
    simp [frameIpv4Options]
  refine ⟨_, by unfold ipv4Meaning; dsimp only; rw [none_, ite_eq_left ⟨by simpa using least, by omega, by omega,
    by simp [length], framed.1⟩, framed.2]; rfl, ?_, rfl, by simp [v4Src, be32_ipWire], by simp [v4Dst, be32_ipWire]⟩
  simp [slice, header, length]

theorem header_plain (first : octet p 0 = 0x45) : (header4 (ipWire p)) = ipWire (p.take 20) := by
  rw [header4, show v4Ihl (ipWire p) * 4 = 20 from headerLen_plain first, ipWire_take]

/-- IP's rules accept a plain packet that is addressed to the host. -/
theorem plain_accepted (plain : PlainPacket held most p) (addressed : Addressed4 cfg (ipWire p) link) (ts : Bool) :
    Accepted4 cfg (ipWire p) link ts := by
  obtain ⟨first, -, total, least, -, whole, -, sum, -⟩ := plain
  have header := headerLen_plain first
  have none_ : (header4 (ipWire p)).drop 20 = [] := by rw [header_plain first]; simp
  have length : v4TotalLength (ipWire p) = p.length := by rw [v4TotalLength, be16_ipWire, total]
  have checksum : ChecksumVerifies (header4 (ipWire p)) := by
    rw [header_plain first]
    exact checksumVerifies_of_sum16_mod sum (sum16_ne_zero_of_head_ne_zero (by
      simp only [octet, List.getElem?_take] at first ⊢; simp [first]))
  refine ⟨⟨by simpa using least, by simp [byteAt_ipWire, first], by simp [v4Ihl, byteAt_ipWire, first],
    by unfold v4HeaderLen at header; omega, by simp [length], checksum⟩, ⟨?_, ?_⟩, addressed, ?_, ?_⟩
  · have high : octet p 6 = 0 ∨ octet p 6 = 0x40 := by
      have := octet_lt p (6 + 1)
      unfold word at whole; omega
    unfold v4MF; rw [byteAt_ipWire]; rcases high with is | is <;> rw [is] <;> rfl
  · unfold v4FragmentOffset; rw [be16_ipWire]; rcases whole with is | is <;> rw [is]
  · unfold optionsFault4; rw [none_]; simp [optionFault, frameIpv4Options, interpretAll]
  · unfold routeOpen4; rw [none_]; simp [frameIpv4Options, interpretAll]

theorem payload_plain (plain : PlainPacket held most p) : payload4 (ipWire p) = ipWire (p.drop 20) := by
  obtain ⟨first, -, total, -⟩ := plain
  have header : v4Ihl (ipWire p) * 4 = 20 := headerLen_plain first
  rw [payload4, header, v4TotalLength, be16_ipWire, total]
  simp [slice]

/-- The message of a plain Echo Request. -/
theorem echo_meaning (echo : PlainEcho held most p) :
    (∀ e, ¬ Icmp4HasError (ipWire (p.drop 20)) e) ∧
      icmp4Meaning (ipWire (p.drop 20)) =
        some (.echo 0 (BitVec.ofNat 16 (word p 24)) (BitVec.ofNat 16 (word p 26)) (ipWire (p.drop 28))) := by
  obtain ⟨-, -, least, kind, code, sum⟩ := echo
  have type : icmpType (ipWire (p.drop 20)) = 8 := by rw [icmpType, byteAt_ipWire, octet_drop]; exact kind
  have zero : icmpCode (ipWire (p.drop 20)) = 0 := by rw [icmpCode, byteAt_ipWire, octet_drop]; exact code
  have long8 : 8 ≤ (ipWire (p.drop 20)).length := by simp; omega
  have checksum : ChecksumVerifies (ipWire (p.drop 20)) :=
    checksumVerifies_of_sum16_mod sum (sum16_ne_zero_of_head_ne_zero (by rw [octet_drop]; simp [kind]))
  constructor
  · intro e
    cases e <;> simp only [Icmp4HasError, type, zero, icmp4MinLength, icmp4FixedLength, not_and]
    all_goals first
      | exact fun _ => not_not_intro checksum
      | grind
  · unfold icmp4Meaning
    dsimp only
    rw [type, zero, ite_eq_right (show ¬ _ < icmp4MinLength 8 from Nat.not_lt.mpr long8), ite_eq_right (by decide), ite_eq_left rfl]
    rw [be16_ipWire, be16_ipWire, word_drop, word_drop, ← ipWire_drop, List.drop_drop]; rfl

theorem echo_accepted (echo : PlainEcho held most p) (addressed : Addressed4 cfg (ipWire p) link) (ts : Bool) :
    IcmpAccepted4 cfg (ipWire p) link ts := by
  obtain ⟨plain, protocol, least, kind, -, sum⟩ := echo
  refine ⟨plain_accepted (by exact ⟨plain.1, plain.2.1, plain.2.2.1, plain.2.2.2.1, plain.2.2.2.2.1, plain.2.2.2.2.2⟩)
    addressed ts, by rw [v4Protocol, byteAt_ipWire, protocol], fun spec => ?_⟩
  have bytes : (control4 (ipWire p) spec).bytes = ipWire (p.drop 20) := payload_plain plain
  have type : byteAt (ipWire (p.drop 20)) 0 = 8 := by rw [byteAt_ipWire, octet_drop]; exact kind
  refine ⟨?_, by rw [bytes]; simp; omega, ?_⟩
  · show ChecksumVerifies (control4 (ipWire p) spec).checksumBytes
    rw [show (control4 (ipWire p) spec).checksumBytes = (control4 (ipWire p) spec).bytes from rfl, bytes]
    exact checksumVerifies_of_sum16_mod sum (sum16_ne_zero_of_head_ne_zero (by rw [octet_drop]; simp [kind]))
  · rw [bytes, type]
    exact .inr (.inr (.inl rfl))

/-- Header facts that a datagram's octets show. -/
theorem meaning_header {b : List UInt8} {sending ts : Bool} {d : Ipv4Datagram}
    (meaning : ipv4Meaning b sending ts = some d) :
    d.header.ihl = BitVec.ofNat 4 (v4Ihl b) ∧ d.header.df = v4DF b ∧ d.header.src = BitVec.ofNat 32 (v4Src b) ∧
      d.header.protocol.toNat = v4Protocol b := by
  unfold ipv4Meaning at meaning; dsimp only at meaning
  split at meaning
  · split at meaning
    · cases meaning; exact ⟨rfl, rfl, rfl, Nat.mod_eq_of_lt (Witness.byteAt_lt b 9)⟩
    · cases meaning
  · cases meaning

/-- What the host keeps of every ICMPv4 message it owes: TOS 0, a header without options, and Don't Fragment. -/
def OwedHead (f : StackBoundary.Frame) : Prop := f.tos = 0 ∧ IpLayerSend.OwedHeader4 f.bytes

/-- With Don't Fragment, a reply is owed as one frame. -/
theorem one_frame {limit : Nat} {out : Ipv4Datagram} {owe : List StackBoundary.Frame}
    (carried : Carries4Reply limit out owe) (icmp : out.header.protocol.toNat = 1) (heads : ∀ f ∈ owe, OwedHead f) :
    ∃ f, owe = [f] ∧ Ipv4Encodes out f.bytes ∧ out.header.ihl.toNat = 5 ∧ out.header.tos.toNat = 0 := by
  rcases carried with ⟨f, rfl, carries, -⟩ | ⟨-, dgs, fragments, same, each⟩
  · obtain ⟨tos, head⟩ := heads f (List.mem_singleton_self f)
    have header := meaning_header carries.1.2.2.2.2
    refine ⟨f, rfl, carries.1, ?_, carries.2.symm.trans tos⟩
    rw [header.1, v4Ihl, (head (header.2.2.2 ▸ icmp)).1]; rfl
  · exfalso
    obtain ⟨whole, some_, -, -, -, pieces⟩ := fragments
    obtain ⟨g, rest, rfl⟩ := List.exists_cons_of_ne_nil some_
    obtain ⟨f, frames, rfl⟩ := List.exists_cons_of_ne_nil (l := owe) (by rintro rfl; simp at same)
    have carries := (each (g, f) (by simp)).1
    have header := meaning_header carries.1.2.2.2.2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, kept, -, -, protocol, -⟩ := pieces 0 g rfl
    have set := ((heads f List.mem_cons_self).2 (header.2.2.2 ▸ protocol ▸ icmp)).2
    rw [← header.2.1, kept, whole] at set
    cases set

/-- IP's rules leave one frame owed for a plain Echo Request, its reply, or none when the reply has no first hop. -/
theorem echo_owed {ch : Choices} {now : Nat} {st st' : HostPaths} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} (echo : PlainEcho held most p) (addressed : Addressed4 cfg (ipWire p) link)
    (answer : Answer4 cfg ch now st (ipWire p) link act owe st')
    (own : 0 < long p 16 / 2 ^ 24 ∧ long p 16 / 2 ^ 24 < 224)
    (hosts : ∀ a ∈ [long p 16, long p 12], cfg.broadcast4 (natBytes 4 a) = false)
    (room : ∀ key, key.ipv6 = false → p.length ≤ min cfg.mtu4 (st.sendLimit cfg key))
    (heads : ∀ f ∈ owe, OwedHead f) :
    (∃ f, owe = [f] ∧ ∀ b, f.bytes = ipWire b → AnswersEcho p b) ∨
      (owe = [] ∧ ∃ tos : U8, ¬ ∃ hop,
        FirstHop cfg st ⟨false, natBytes 4 (long p 16), natBytes 4 (long p 12), tos.val⟩ hop) := by
  obtain ⟨plain, -, least, -⟩ := id echo
  have other := plain.2.2.2.2.2.2.2.2.2
  have dstWord : (BitVec.ofNat 32 (long p 16)).toNat = long p 16 := Nat.mod_eq_of_lt (long_lt p 16)
  have srcWord : (BitVec.ofNat 32 (long p 12)).toNat = long p 12 := Nat.mod_eq_of_lt (long_lt p 12)
  obtain ⟨d, meaning, sound, -⟩ := answer.1 (echo_accepted echo addressed _)
  obtain ⟨d', meaning', payload, options, src, dst⟩ := plain_meaning plain ch.timestampOption
  obtain rfl : d = d' := Option.some.inj (meaning.symm.trans meaning')
  rw [payload] at sound
  obtain ⟨x, spec, reads, -, frag, received, sent, receivedClock, sentClock, allowed, outcome⟩ :=
    sound (echo_meaning echo).1
  obtain rfl := Option.some.inj ((echo_meaning echo).2.symm.trans reads)
  have unicast : ¬ (v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
      (hostAddresses cfg).directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst) := by
    have := hosts (long p 16) (by simp)
    simp only [v4IsLimitedBroadcast, v4IsZeroBroadcast, v4IsMulticast, hostAddresses, dst, dstWord, this]
    simp only [Bool.false_eq_true, false_or, not_or]
    omega
  have given : ¬ v4IsThisNetwork d.header.src := by
    simp only [v4IsThisNetwork, src, srcWord]; exact other.1
  have target : v4ReplyTarget d = d.header.src := by simp [v4ReplyTarget, options]
  rcases allowed.2.2.2 with ⟨out, rfl, -, -, reply⟩ | ⟨rfl, dropped⟩
  · obtain ⟨-, whole, ttl, -, -, -, -, -, c, id, sq, data, data', reads', from_, protocol, message, size, back⟩ := reply
    rw [payload, (echo_meaning echo).2] at reads'
    cases reads'
    have dstIs : out.header.src = BitVec.ofNat 32 (long p 16) := by
      rw [from_, allowed.2.1 ⟨unicast, by simp only [v4IsThisNetwork, dst, dstWord]; omega⟩, dst]
    have srcIs : out.header.dst = BitVec.ofNat 32 (long p 12) := by
      rw [← src]; simpa [ReturnRouteRule, options] using back
    rcases outcome.1 with ⟨carried, -⟩ | ⟨rfl, away⟩
    · left
      obtain ⟨f, rfl, encodes, ihl, tos⟩ := one_frame carried protocol heads
      refine ⟨f, rfl, fun b bytes => ?_⟩
      have whole_ : data' = ipWire (p.drop 28) := by
        cases frag with
        | true => exact size
        | false =>
          have fits : out.header.ihl.toNat * 4 + 8 + (ipWire (p.drop 28)).length ≤
              min cfg.mtu4 (st.sendLimit cfg (key4Datagram out)) := by
            have := room (key4Datagram out) rfl
            rw [ihl, ipWire_length, List.length_drop]; omega
          simpa only [Bool.false_eq_true, ↓reduceIte, fits] using size
      rw [whole_] at message
      exact answersEcho_of_encodes (bytes ▸ encodes) whole ihl tos (by omega) protocol
        (by rw [dstIs, dstWord]) (by rw [srcIs, srcWord]) message
        (Nat.mod_eq_of_lt (word_lt p 24)) (Nat.mod_eq_of_lt (word_lt p 26)) least
    · refine .inr ⟨rfl, ⟨out.header.tos⟩, ?_⟩
      simpa [key4Datagram, dstIs, srcIs, dstWord, srcWord] using away
  · exfalso
    have := hosts (long p 12) (by simp)
    rcases dropped with cast | here | forbidden
    · exact unicast cast
    · exact given here
    · rw [target] at forbidden
      simp only [v4ReplyTargetForbidden, v4IsThisNetwork, v4IsLoopback, v4IsLimitedBroadcast, v4IsMulticast,
        hostAddresses, src, srcWord, this] at forbidden
      obtain ⟨zero, loop, high, -⟩ := other
      simp only [Bool.false_eq_true, false_or] at forbidden
      omega

end StackAccept

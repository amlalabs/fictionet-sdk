import Ip.Facts.EncodeUnique
import RfcFormIpHost.State
import StackProofs.Top.Accept.MessagesWire
import StackProofs.Top.Accept.TakenPacket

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

/-- IP's rules accept a packet that is addressed to the host. -/
theorem plain_accepted (plain : TakenPacket held p) (addressed : Addressed4 cfg (ipWire p) link) (ts : Bool) :
    Accepted4 cfg (ipWire p) link ts := by
  have least := plain.long
  obtain ⟨first, total, some_, whole, sum, -⟩ := plain
  have header := headerLen_plain first
  have none_ : (header4 (ipWire p)).drop 20 = [] := by rw [header_plain first]; simp
  have length : v4TotalLength (ipWire p) = word p 2 := by rw [v4TotalLength, be16_ipWire]
  have checksum : ChecksumVerifies (header4 (ipWire p)) := by
    rw [header_plain first]
    exact checksumVerifies_of_sum16_mod sum (sum16_ne_zero_of_head_ne_zero (by
      simp only [octet, List.getElem?_take] at first ⊢; simp [first]))
  refine ⟨⟨by simpa using least, by simp [byteAt_ipWire, first], by simp [v4Ihl, byteAt_ipWire, first],
    by unfold v4HeaderLen at header; omega, by simpa [length] using total, checksum⟩, whole_ipWire whole, addressed, ?_, ?_⟩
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
  refine ⟨plain_accepted plain.taken addressed ts, by rw [v4Protocol, byteAt_ipWire, protocol], fun spec => ?_⟩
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
    d.header.ihl = BitVec.ofNat 4 (v4Ihl b) ∧ d.header.src = BitVec.ofNat 32 (v4Src b) ∧
      d.header.protocol.toNat = v4Protocol b := by
  unfold ipv4Meaning at meaning; dsimp only at meaning
  split at meaning
  · split at meaning
    · cases meaning; exact ⟨rfl, rfl, Nat.mod_eq_of_lt (Witness.byteAt_lt b 9)⟩
    · cases meaning
  · cases meaning

private theorem echoReply_length {c : BitVec 8} {id sq : BitVec 16} {data m : List UInt8}
    (encodes : Icmp4Encodes (.echoReply c id sq data) m) : m.length = 8 + data.length := by
  obtain ⟨long, type, -⟩ := (IpLayerV4.icmp4Meaning_cases _ _ encodes.2.1).2
  have read := encodes.2.1
  simp only [icmp4Meaning, show icmpType m = 0 from type] at read
  simp at read
  obtain ⟨-, -, -, -, rfl⟩ := read
  rw [List.length_drop]
  omega

/-- What the host keeps of every ICMPv4 message it owes: TOS 0, a header without options, and no small fragment but the
last. -/
def OwedHead (f : StackBoundary.Frame) : Prop := f.tos = 0 ∧ IpLayerSend.OwedHeader4 f.bytes

/-- A reply with no more data than a fragment holds is owed as one frame at most. -/
theorem short_one {limit : Nat} {out : Ipv4Datagram} {owe : List StackBoundary.Frame}
    (carried : Carries4Reply limit out owe) (icmp : out.header.protocol.toNat = 1) (heads : ∀ f ∈ owe, OwedHead f)
    (short : out.payload.length ≤ 48) : owe.length ≤ 1 := by
  rcases carried with ⟨f, rfl, -⟩ | ⟨-, dgs, ⟨-, -, -, -, joined, pieces⟩, same, each⟩
  · simp
  by_contra more
  obtain ⟨f, g, frames, rfl⟩ : ∃ f g frames, owe = f :: g :: frames := by
    match owe, more with
    | f :: g :: frames, _ => exact ⟨f, g, frames, rfl⟩
    | [_], more | [], more => simp at more
  obtain ⟨d, e, rest, rfl⟩ : ∃ d e rest, dgs = d :: e :: rest := by
    match dgs, same with
    | d :: e :: rest, _ => exact ⟨d, e, rest, rfl⟩
    | [_], same | [], same => simp at same
  obtain ⟨-, -, -, -, follows, -, -, -, -, -, -, -, -, protocol, -⟩ := pieces 0 d rfl
  obtain ⟨-, some_, -⟩ := pieces 1 e rfl
  have encodes := (each (d, f) (by simp)).1.1.2.2.2.2
  obtain ⟨-, -, -, mf, -, data⟩ := IpLayerTop.meaning4_reads encodes
  have full : 48 ≤ d.payload.length := data ▸ ((heads f List.mem_cons_self).2 (by
    rw [← (meaning_header encodes).2.2, protocol, icmp])).2 (mf.symm.trans (follows (by simp)).1)
  have some_ := List.length_pos_iff.mpr (some_ (by simp))
  rw [← joined] at short
  simp only [List.map_cons, List.foldr_cons, List.length_append] at short
  omega

/-- A reply owed as at most one frame. The frame carries the reply `out`, or a datagram with the data and the addresses of
`out` when `out` is longer than the frame may be. -/
theorem one_frame {limit : Nat} {out : Ipv4Datagram} {owe : List StackBoundary.Frame}
    (carried : Carries4Reply limit out owe) (one : owe.length ≤ 1) (whole : Ipv4Whole out)
    (icmp : out.header.protocol.toNat = 1) (heads : ∀ f ∈ owe, OwedHead f) :
    ∃ f d, owe = [f] ∧ Ipv4Encodes d f.bytes ∧ Ipv4Whole d ∧ d.header.ihl.toNat = 5 ∧ d.header.tos.toNat = 0 ∧
      d.payload = out.payload ∧ d.header.ttl = out.header.ttl ∧ d.header.protocol = out.header.protocol ∧
      d.header.src = out.header.src ∧ d.header.dst = out.header.dst ∧ (d = out ∨ limit < out.header.totalLength.toNat) := by
  have read {f : StackBoundary.Frame} {d : Ipv4Datagram} (member : f ∈ owe) (carries : Carries4 d f)
      (protocol : d.header.protocol = out.header.protocol) : d.header.ihl.toNat = 5 ∧ d.header.tos.toNat = 0 := by
    obtain ⟨tos, head⟩ := heads f member
    obtain ⟨ihl, -, kind⟩ := meaning_header carries.1.2.2.2.2
    exact ⟨by rw [ihl, v4Ihl, (head (by rw [← kind, protocol, icmp])).1]; rfl, carries.2.symm.trans tos⟩
  rcases carried with ⟨f, rfl, carries, -⟩ | ⟨long, dgs, ⟨-, some_, -, -, joined, pieces⟩, same, each⟩
  · obtain ⟨ihl, tos⟩ := read List.mem_cons_self carries rfl
    exact ⟨f, out, rfl, carries.1, whole, ihl, tos, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  · have several := List.length_pos_iff.mpr some_
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (show dgs.length = 1 by omega)
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp (show owe.length = 1 by omega)
    obtain ⟨-, -, -, offset, -, last, -, -, -, -, -, -, ttl, protocol, src, dst, -⟩ := pieces 0 d rfl
    have carries := (each (d, f) (by simp)).1
    obtain ⟨ihl, tos⟩ := read List.mem_cons_self carries protocol
    have first := whole.1
    simp only [List.take_zero, List.map_nil, List.foldl_nil] at offset
    exact ⟨f, d, rfl, carries.1,
        ⟨by omega, (last rfl).trans whole.2⟩, ihl, tos, by simpa using joined, ttl, protocol, src,
      dst, .inr long⟩

/-- IP's rules leave one frame owed for a plain Echo Request, its reply, or none when the reply has no first hop. -/
theorem echo_owed {ch : Choices} {now : Nat} {st st' : HostPaths} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} (echo : PlainEcho held most p) (addressed : Addressed4 cfg (ipWire p) link)
    {cache : Pmtu4Cache} {longest : Nat} (answer : Answer4 cfg ch now st cache longest (ipWire p) link act owe st')
    (own : 0 < long p 16 / 2 ^ 24 ∧ long p 16 / 2 ^ 24 < 224)
    (hosts : ∀ a ∈ [long p 16, long p 12], cfg.broadcast4 (natBytes 4 a) = false)
    (room : ∀ key, key.ipv6 = false → p.length ≤
      min cfg.mtu4 (if cfg.discover4 then st.sendLimit cfg key else cache.limit (st.sendLimit cfg key) (addr4 key.destination)))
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
  obtain ⟨x, spec, reads, -, received, sent, receivedClock, sentClock, allowed, outcome⟩ :=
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
  · obtain ⟨-, uncut, ttl, -, -, -, -, -, c, id, sq, data, data', reads', from_, protocol, message, size, back⟩ := reply
    rw [payload, (echo_meaning echo).2] at reads'
    cases reads'
    dsimp only at size outcome
    have dstIs : out.header.src = BitVec.ofNat 32 (long p 16) := by
      rw [from_, allowed.2.1 ⟨unicast, by simp only [v4IsThisNetwork, dst, dstWord]; omega⟩, dst]
    have srcIs : out.header.dst = BitVec.ofNat 32 (long p 12) := by
      rw [← src]; simpa [ReturnRouteRule, options] using back
    have fits := room (key4Datagram out) rfl
    generalize min cfg.mtu4 (if cfg.discover4 then _ else _) = limit at size outcome fits
    rcases outcome.1 with carried | ⟨rfl, away | long⟩
    · left
      have asked : (ipWire (p.drop 28)).length = p.length - 28 := by simp
      have part : data' <+: ipWire (p.drop 28) := by
        split at size
        · exact size ▸ List.prefix_rfl
        · split at size
          · exact size ▸ List.prefix_rfl
          · exact size.1
      have short : out.payload.length ≤ 48 := by
        have := part.length_le
        have := plain.2.2.2.2.1
        have := echoReply_length message
        omega
      obtain ⟨f, d, rfl, encodes, whole, ihl, tos, same, ttl', protocol', src', dst', fitted⟩ :=
        one_frame carried (short_one carried protocol heads short) uncut protocol heads
      refine ⟨f, rfl, fun b bytes => ?_⟩
      have whole_ : data' = ipWire (p.drop 28) := by
        cases whole : ch.fragments4 with
        | true => simpa only [whole, ↓reduceIte] using size
        | false =>
          simp only [whole, Bool.false_eq_true, ↓reduceIte] at size
          split at size
          · exact size
          · rename_i long
            rcases fitted with rfl | cut
            · rw [ihl, asked] at long
              exact absurd (show 5 * 4 + 8 + (p.length - 28) ≤ _ by omega) long
            · exact absurd size.2 cut.ne'
      rw [whole_, ← same] at message
      exact answersEcho_of_encodes (bytes ▸ encodes) whole ihl tos (by rw [ttl']; omega) (by rw [protocol', protocol])
        (by rw [src', dstIs, dstWord]) (by rw [dst', srcIs, srcWord]) message
        (Nat.mod_eq_of_lt (word_lt p 24)) (Nat.mod_eq_of_lt (word_lt p 26)) least
    · refine .inr ⟨rfl, ⟨out.header.tos⟩, ?_⟩
      simpa [key4Datagram, dstIs, srcIs, dstWord, srcWord] using away
    · have total : v4TotalLength (ipWire p) = p.length := by rw [v4TotalLength, be16_ipWire, plain.2.2.1]
      have := (room (key4Datagram out) rfl).trans (Nat.min_le_left ..)
      exact absurd long.1 (by omega)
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

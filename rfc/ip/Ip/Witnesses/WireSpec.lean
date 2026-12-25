import Ip.Witnesses.Fixtures
import StackBoundary
import WirePrelude

section

namespace FictionetSpec.Ip
/-- Figure 4 of RFC 6040, cell by cell: rows are the inner field, columns the
outer field, in the figure's order Not-ECT, ECT(0), ECT(1), CE. -/
example :
    [0, 2, 1, 3].map (fun inner => [0, 2, 1, 3].map (tunnelEgressEcn inner)) =
      [[some 0, some 0, some 0, none],
       [some 2, some 2, some 1, some 3],
       [some 1, some 1, some 1, some 3],
       [some 3, some 3, some 3, some 3]] := by decide

/- The following boundary facts exercise the RFC obligations independently of
any codec implementation. -/

/-- RFC 2113 section 2.1: Router Alert carries a network-order value and is
copied into fragments. Reserved values retain their meaning as unknown values. -/
example : decodeIpv4Option (.tlv 148 4 [255, 255]) = .routerAlert (BitVec.ofNat 16 65535) ∧
    ipv4OptionCopied 148 = true := by decide

/-- RFC 2675 section 3: recognition cannot admit Jumbo with nonzero base length. -/
example (cfg : Ipv6Config) :
    (walkOptions cfg true 40 8 42 [194, 4, 0, 1, 0, 0]).stop = some (.jumboMalformed 42) := by
  rw [walkOptions]
  rfl

/-- RFC 2675 section 3: a Jumbo length of 65535 points at the length field. -/
example (cfg : Ipv6Config) :
    (walkOptions cfg true 40 0 42 [194, 4, 0, 0, 255, 255]).stop = some (.jumboMalformed 44) := by
  rw [walkOptions]
  rfl

/-- RFC 2675 section 3: even an atomic Fragment header is forbidden in Jumbo. -/
example (cfg : Ipv6Config) :
    (walkChain cfg 65536 44 6 true 40 [59, 0, 0, 0, 0, 0, 0, 1]).result =
      .error [.jumboMalformed 40] := by
  rw [walkChain]
  rfl

/-- RFC 4302 section 2.2: an eight-octet AH omits mandatory fixed fields. -/
example : ahMeaning true [59, 0, 0, 0, 0, 0, 1, 0] = none := by rfl

/-- RFC 4302 section 2.3: nonzero reserved bits remain receivable and are
preserved for integrity verification rather than silently zeroed. -/
example : ((ahMeaning true [59, 2, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]).map
    (fun p => p.reserved.toNat)) = some 258 := by rfl

/-- RFC 8200 section 4 and RFC 4303 section 2: configuration cannot bypass
the security boundary by declaring ESP to be an ordinary upper protocol. -/
example (cfg : Ipv6Config) (ipsec : cfg.recognizesUpper 50 = true) :
    (walkChain cfg 8 50 6 true 40 [0, 0, 1, 0, 0, 0, 0, 1]).result =
      .ok (.ipsec 50 40) := by
  have present : (espMeaning [0, 0, 1, 0, 0, 0, 0, 1]).isSome = true := by decide
  rw [walkChain]
  simp [nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth, present, ipsec]

/-- RFC 8200 section 4: at a node without IPsec, ESP and AH are Next Header
values it does not recognize, whatever follows. The pointer is the Next Header
field that named the header. -/
example (cfg : Ipv6Config) (nh pl nhPos pos : Nat) (first : Bool) (l : Bytes)
    (ipsec : nh = 50 ∨ nh = 51) (none : cfg.recognizesUpper nh = false) :
    (walkChain cfg pl nh nhPos first pos l).result = .error [.nextHeaderUnrecognized nhPos] := by
  rw [walkChain]
  rcases ipsec with rfl | rfl <;>
    simp [nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth, none]

/-- RFC 8200 4.5 and RFC 9293 3.1: configuration cannot make an empty TCP
header into a complete first-fragment header. -/
example (cfg : Ipv6Config) : chainComplete cfg 6 [] = false := by
  simp [chainComplete, chainHeaderSize, upperHeaderSize, nhNoNext, nhHopByHop, nhRouting,
    nhDestination, nhFragment, nhAuth, byteAt]

/-- RFC 9293 3.1: TCP options count toward the whole header. -/
example (cfg : Ipv6Config) :
    upperHeaderSize cfg 6 (List.replicate 12 0 ++ [0x60]) = 24 := by rfl

/-- RFC 4443 section 2: base ICMPv6 demultiplexing cannot be disabled by the
upper-protocol recognition callback. -/
example (cfg : Ipv6Config) :
    (walkChain cfg 0 nhIcmpv6 6 true 40 []).result = .ok (.upper nhIcmpv6 40) := by
  simp [walkChain, nhIcmpv6, nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth]

/-- RFC 6633 section 3: no octets encode an originated Source Quench. -/
example (c : BitVec 8) (q m : Bytes) : ¬ Icmp4Encodes (.sourceQuench c q) m := by
  simp [Icmp4Encodes]

/-- A 28-octet quote (a 20-octet header and 8 data octets) is padded to 128
octets, 32 words of 32 bits or 16 of 64; a 131-octet one to 132 for ICMPv4 and
136 for ICMPv6. -/
example :
    (icmpPaddedOriginal false (List.replicate 28 7)).length = 128 ∧
    (icmpPaddedOriginal true (List.replicate 28 7)).length = 128 ∧
    (icmpPaddedOriginal false (List.replicate 131 7)).length = 132 ∧
    (icmpPaddedOriginal true (List.replicate 131 7)).length = 136 := by decide +kernel

/-- A Time Exceeded with a zero length attribute has no extensions, whatever
its length (RFC 4884 5.4). With the attribute 32 and one four-octet object
after 128 octets of original datagram, a receiver finds that object. -/
example :
    icmpMultipart false ([11, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 200 9) =
      some ⟨List.replicate 200 9, none⟩ ∧
    (icmpMultipart false ([11, 0, 0, 0, 0, 32, 0, 0] ++ List.replicate 128 9 ++
        [32, 0, 0, 0, 0, 4, 1, 1])).bind (fun parts => parts.extension.bind icmpExtensionMeaning) =
      some ⟨[⟨1, 1, []⟩]⟩ ∧
    icmpMultipart false ([11, 0, 0, 0, 0, 33, 0, 0] ++ List.replicate 128 9) = none ∧
    icmpMultipart true ([2, 0, 0, 0, 16, 0, 0, 0] ++ List.replicate 200 9) =
      some ⟨List.replicate 200 9, none⟩ := by decide +kernel

namespace RfcExamples
example : ChecksumVerifies (minimal.take 20) ∧
    v4Ihl minimal = 5 ∧ v4TotalLength minimal = 21 ∧
    v4Identification minimal = 111 ∧ v4Ttl minimal = 123 ∧
    v4Protocol minimal = 1 ∧ v4MF minimal = false ∧ v4FragmentOffset minimal = 0 := by
  unfold ChecksumVerifies
  decide +kernel

example : ipv4Meaning minimal = some
    ⟨⟨5, 0, 21, 111, false, false, false, 0, 123, 1, 0x5342,
      0xc0000201, 0xc6336402, []⟩, [42]⟩ := by decide +kernel

example : Ipv4Valid minimal := by
  have empty (e : Ipv4Error) : ¬ Ipv4OptionsError [] e := by
    simp [Ipv4OptionsError, frameIpv4Options]
  have area : slice minimal 20 (v4HeaderLen minimal - 20) = [] := by decide +kernel
  intro e
  cases e <;>
    simp only [Ipv4HasError, area, empty, and_false, not_false_eq_true,
      V4HeaderTrusted, ChecksumVerifies] <;>
    decide +kernel

example : (ipv4Meaning original).map (fun d => (d.header.totalLength.toNat,
    d.payload.length, d.header.ttl.toNat)) = some (472, 452, 123) := by decide +kernel

example : (ipv4Meaning first).map (fun d => (d.header.totalLength.toNat,
    d.payload.length, d.header.mf, fragStart d, d.header.ttl.toNat)) =
      some (276, 256, true, 0, 119) := by decide +kernel

example : (ipv4Meaning last).map (fun d => (d.header.totalLength.toNat,
    d.payload.length, d.header.mf, fragStart d, d.header.ttl.toNat)) =
      some (216, 196, false, 256, 119) := by decide +kernel

example : ChecksumVerifies (original.take 20) ∧ ChecksumVerifies (first.take 20) ∧
    ChecksumVerifies (last.take 20) ∧
    slice first 20 256 ++ slice last 20 196 = slice original 20 452 ∧
    first.length ≤ 280 ∧ last.length ≤ 280 := by
  unfold ChecksumVerifies
  decide +kernel

example : (walkChain config6 20 6 6 true 40 tcp).result = .ok (.upper 6 40) := by
  rw [walkChain]
  rfl

example : (walkChain config6 28 43 6 true 40 ([6, 0, 0, 0, 0, 0, 0, 0] ++ tcp)).result =
    .ok (.upper 6 48) := by
  rw [walkChain]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, byteAt, slice, tcp]
  rw [walkChain]
  rfl

example : (walkChain config6 40 43 6 true 40
    ([44, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 1, 0, 0, 0, 111] ++
      tcp ++ [1, 2, 3, 4])).result = .ok (.fragmentData 56) := by
  rw [walkChain]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, byteAt, slice, tcp]
  rw [walkChain]
  rfl

example : (walkOptions config6 true 40 16 42 optionsX).options =
    [.other 30 (List.replicate 12 0)] ∧
    (walkOptions config6 true 40 16 42 optionsX).stop = none := by decide +kernel

example : (walkOptions config6 true 40 16 42 optionsY).options =
    [.pad1, .other 31 (List.replicate 7 0), .padN [0, 0]] ∧
    (walkOptions config6 true 40 16 42 optionsY).stop = none := by decide +kernel

example : (walkOptions config6 true 40 32 42 optionsXY).options =
    [.other 30 (List.replicate 12 0), .padN [0],
      .other 31 (List.replicate 7 0), .padN [0, 0]] ∧
    (walkOptions config6 true 40 32 42 optionsXY).stop = none := by decide +kernel

example : (walkOptions config6 true 40 32 42 optionsYX).options =
    [.pad1, .other 31 (List.replicate 7 0), .padN [0, 0, 0, 0],
      .other 30 (List.replicate 12 0)] ∧
    (walkOptions config6 true 40 32 42 optionsYX).stop = none := by decide +kernel

example : extSize 0 1 = 16 ∧ extSize 60 3 = 32 ∧
    optionsX.length + 2 = 16 ∧ optionsY.length + 2 = 16 ∧
    optionsXY.length + 2 = 32 ∧ optionsYX.length + 2 = 32 ∧
    (2 + 2 + 4) % 8 = 0 ∧ (3 + 2 + 1) % 2 = 0 ∧ (3 + 2 + 1 + 2) % 4 = 0 ∧
    (19 + 2 + 1 + 2) % 4 = 0 ∧ (18 + 2 + 4) % 8 = 0 := by decide +kernel

/-- A dummy still needs Pad Length and Next Header. -/
example : espPlaintextMeaning [] = none ∧ espPlaintextMeaning [59] = none := by
  decide +kernel

/-- Rejection list: short headers, wrong version, checksum corruption,
IHL below five, and an option overrun (RFC 791 and RFC 1122). -/
example : Ipv4HasError [] .truncated ∧
    Ipv4HasError (overwrite minimal 0 [0x65]) .badVersion ∧
    Ipv4HasError (overwrite minimal 10 [0, 0]) .badChecksum ∧
    Ipv4HasError (overwrite minimal 0 [0x44]) .badIhl := by
  unfold Ipv4HasError ChecksumVerifies
  decide +kernel

example : (frameIpv4Options 20 [30, 4, 42]).error = some (.optionBadLength 21) := by
  decide +kernel

example : Ipv4MustReject [] ∧
    Ipv4MustReject (overwrite minimal 0 [0x65]) ∧
    Ipv4MustReject (overwrite minimal 10 [0, 0]) := by
  refine ⟨⟨.truncated, ?_, rfl⟩, ⟨.badVersion, ?_, rfl⟩, ⟨.badChecksum, ?_, rfl⟩⟩
  all_goals
    unfold Ipv4HasError ChecksumVerifies
    decide +kernel

/-- Rejection list: misplaced Hop-by-Hop, unknown Routing Type with
Segments Left, unknown-option discard and first-error ordering (RFC 8200). -/
example : (walkChain config6 8 0 40 false 48 [6, 0, 0, 0, 0, 0, 0, 0]).result =
    .error [.hopByHopMisplaced 40] ∧
    (walkChain config6 8 43 6 true 40 [6, 0, 0, 1, 0, 0, 0, 0]).result =
      .error [.routingUnrecognized 42] := by
  constructor
  · rw [walkChain]; rfl
  · rw [walkChain]; rfl

example : (walkOptions config6 true 40 8 42 [64, 0, 128, 0]).stop =
    some (.optionUnrecognized 42 1) ∧
    (walkOptions config6 true 40 8 42 [128, 0]).stop =
      some (.optionUnrecognized 42 2) ∧
    (walkOptions config6 true 40 8 42 [192, 0]).stop =
      some (.optionUnrecognized 42 3) := by decide +kernel

example : ahZeroMutable true (ahBase [0x6B, 0x81] [0x23, 0x45] 64 ++
      ahHopByHop [1, 2, 3, 4, 5, 6] ++ ahStart) =
    ahBase [0x60, 0] [0, 0] 0 ++ ahHopByHop [0, 0, 0, 0, 0, 0] ++ ahStart := by
  decide +kernel

example : ahZeroMutable false
      (ah4Header [0xB9] [0x40, 0] [64] [0xAB, 0xCD] [7, 7, 8, 10, 0, 0, 1] ++ ah4Start) =
    ah4Header [0] [0, 0] [0] [0, 0] [0, 0, 0, 0, 0, 0, 0] ++ ah4Start := by
  decide +kernel

/-- RFC 4302 3.3.3.1: "If the IPsec implementation encounters an IPv4 option
that it does not recognize, it should zero the whole option, using the second
byte of the option as the length." Type 30 is not in Appendix A1; its four
octets become zeros and the No Operation after it is kept. -/
example : zeroMutableIpv4Options [30, 4, 9, 9, 1, 148, 4, 0, 0] =
    [0, 0, 0, 0, 1, 148, 4, 0, 0] := by
  decide +kernel

example : ahSendForm false
      (ahLsrr4 [0xB8] [64] [0xAB, 0xCD] [10, 0, 0, 1] [131, 11, 4, 10, 0, 0, 2, 10, 0, 0, 3]) =
    ahLsrr4 [0] [0] [0, 0] [10, 0, 0, 3] (List.replicate 11 0) := by
  decide +kernel

example : skipAtomicFragment6 (ahFrag6 32 ++ [44, 0, 1, 4, 0, 0, 0, 0] ++
      [51, 0, 0, 0, 0, 0, 0, 7]) =
    ahFrag6 24 ++ [51, 0, 1, 4, 0, 0, 0, 0] ∧
    skipAtomicFragment6 (ahFrag6 32 ++ [44, 0, 1, 4, 0, 0, 0, 0] ++
      [51, 0, 0, 1, 0, 0, 0, 7]) =
    ahFrag6 32 ++ [44, 0, 1, 4, 0, 0, 0, 0] ++ [51, 0, 0, 1, 0, 0, 0, 7] := by
  decide +kernel

example : ahPredict6 (ahRouting6 (List.replicate 16 2) ++
      [51, 2, 0, 1, 0, 0, 0, 0] ++ List.replicate 16 3) =
    ahRouting6 (List.replicate 16 3) ++ [51, 2, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 2 := by
  decide +kernel


end RfcExamples
end FictionetSpec.Ip

end

section

namespace FictionetSpec.Ip
/-- RFC 4443 2.4(c): extension headers cannot consume more than the entire
error packet's MTU budget while satisfying the quotation obligation. -/
example (q inv : Bytes) : ¬ Icmp6Quote 1233 inv q := by
  simp [Icmp6Quote, ipv6MinMtu]

namespace RfcExamples
example : match ipv4Meaning original, ipv4Meaning forwarded with
    | some a, some b => Ipv4TtlForward (some 4) a b
    | _, _ => False := by
  -- Name the two readings first, so no step evaluates them inside the match.
  generalize ha : ipv4Meaning original = o
  generalize hb : ipv4Meaning forwarded = f
  have a : o.map (fun d => d.header.ttl.toNat) = some 123 := by
    subst ha; decide +kernel
  have b : f.map (fun d => d.header.ttl.toNat) = some 119 := by
    subst hb; decide +kernel
  cases o with
  | none => simp at a
  | some x =>
    cases f with
    | none => simp at b
    | some y =>
      simp only [Option.map_some, Option.some.injEq] at a b
      simp only [Ipv4TtlForward, a, b]
      decide

end RfcExamples
end FictionetSpec.Ip

end

section

set_option autoImplicit false
namespace FictionetSpec.Ip.AuditClaudeWitnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.AuditR3Witnesses
open FictionetSpec.Ip.Witness
/-- Negative witness 1 (refuting `tsFlag2_mustReject_unimplemented`):
when `timestampImplemented = false`, `tsFlag2Wire` is NOT `Ipv4MustReject`. -/
theorem m_ip_1_neg_tsFlag2_not_mustReject_unimplemented :
    ¬ Ipv4MustReject tsFlag2Wire false := by
  rintro ⟨e, he, hmand⟩
  have hferr : (frameIpv4Options 20 (slice tsFlag2Wire 20 (v4HeaderLen tsFlag2Wire - 20))).error = none := by
    decide +kernel
  have hfitems : (frameIpv4Options 20 (slice tsFlag2Wire 20 (v4HeaderLen tsFlag2Wire - 20))).items =
      [(20, .tlv 68 4 [5, 2])] := by decide +kernel
  cases e with
  | truncated => revert he; unfold Ipv4HasError; decide +kernel
  | badVersion => revert he; unfold Ipv4HasError; decide +kernel
  | badIhl => revert he; unfold Ipv4HasError; decide +kernel
  | badChecksum => revert he; unfold Ipv4HasError ChecksumVerifies; decide +kernel
  | badTotalLength => revert he; unfold Ipv4HasError V4HeaderTrusted ChecksumVerifies; decide +kernel
  | reservedFlag | fragmentMisaligned | optionDuplicate | twoSourceRoutes | nonzeroPadding =>
    cases hmand
  | optionNoLength _ | optionBadLength _ | optionBadPointer _ | optionBadFlag _ | optionNoRoom _ =>
    obtain ⟨-, hopts⟩ := he
    unfold Ipv4OptionsError at hopts
    rcases hopts with hf | ⟨p, r, hmem, herr⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq⟩ | ⟨_, _, _, eq⟩
    · rw [hferr] at hf; cases hf
    · rw [hfitems] at hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simp [ipv4OptionErrors] at herr
    all_goals cases eq

/-- Negative witness 2: when `timestampImplemented = true`, the same
flag=2 Timestamp option IS still mandatory-rejected. -/
theorem m_ip_1_neg_tsFlag2_mustReject_implemented :
    Ipv4MustReject tsFlag2Wire true := by
  refine ⟨.optionBadFlag 23, ⟨?_, Or.inr (Or.inl ⟨20, .tlv 68 4 [5, 2], ?_, ?_⟩)⟩, rfl⟩
  · unfold V4HeaderTrusted ChecksumVerifies; decide +kernel
  · decide +kernel
  · decide +kernel

/-- Positive witness 2 (refuting `contract_rejects_tsFull`): a receiver
meeting `Ipv4ReceiverContract dec false` (no Timestamp support) accepts
`tsFullWire` cleanly. -/
theorem m_ip_1_pos_receiver_contract_unimplemented_accepts_tsFull :
    Ipv4ReceiverContract decode4NoTs false ∧ ∃ d, decode4NoTs tsFullWire = .ok d := by
  refine ⟨decode4NoTs_contract, ?_⟩
  have h : (decode4NoTs tsFullWire).isOk = true := by
    unfold decode4NoTs tsFullWire; decide +kernel
  cases hd : decode4NoTs tsFullWire with
  | error _ => rw [hd] at h; cases h
  | ok d => exact ⟨d, rfl⟩

/-- Negative witness 3: a receiver meeting `Ipv4ReceiverContract dec true`
(Timestamp implemented) MUST still reject `tsFullWire` (overflow = 15). -/
theorem m_ip_1_neg_receiver_contract_implemented_rejects_tsFull
    (dec : Bytes → Except Ipv4Error Ipv4Datagram) (h : Ipv4ReceiverContract dec true) :
    ∃ e, dec tsFullWire = .error e :=
  h.rejects_when_required _ tsFull_mustReject_default.1

/-- Negative witness: with `dataLen = 59`, `(pos - 40) + 8 * 8184 + 59
= 8 + 65472 + 59 = 65539 > 65535`, so `walkChain` / `ipv6Walk` rejects the
non-first fragment with `.fragmentTooLong 50` (RFC 8200 4.5). -/
theorem m_ip_3_neg_nonfirst_frag_exceeds_65535_rejected :
    (ipv6Walk fragWalkCfg (nonFirstFrag6 59)).result = .error [.fragmentTooLong 50] ∧
    Ipv6HasError fragWalkCfg (nonFirstFrag6 59) (.fragmentTooLong 50) := by
  have hres : (ipv6Walk fragWalkCfg (nonFirstFrag6 59)).result = .error [.fragmentTooLong 50] := by
    unfold ipv6Walk nonFirstFrag6 fragWalkCfg; decide +kernel
  refine ⟨hres, ?_⟩
  refine ⟨by unfold nonFirstFrag6; decide +kernel, by unfold nonFirstFrag6; decide +kernel,
    Or.inr ⟨by unfold nonFirstFrag6; decide +kernel, Or.inr ⟨[.fragmentTooLong 50], hres, by simp⟩⟩⟩

/-- Positive witness: with `dataLen = 55`, `(pos - 40) + 8 * 8184 + 55
= 8 + 65472 + 55 = 65535 ≤ 65535`, so `ipv6Walk` accepts the non-first fragment
at data offset 56. -/
theorem m_ip_3_pos_nonfirst_frag_exact_65535_accepted :
    (ipv6Walk fragWalkCfg (nonFirstFrag6 55)).result = .ok (.fragmentData 56) := by
  unfold ipv6Walk nonFirstFrag6 fragWalkCfg; decide +kernel

end FictionetSpec.Ip.AuditClaudeWitnesses

end

section

namespace FictionetSpec.Ip
namespace IcmpExtRecv
/-- RFC 792, RFC 1122 3.2.2 and RFC 4884 5: the ICMPv4 Time Exceeded with an
extension structure breaks no receive rule. -/
theorem timeExceeded4_accepted : ∀ e, ¬ Icmp4HasError timeExceeded4 e := by
  intro e
  cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel

/-- RFC 1122 3.2.2: the protocol taken from the quoted header is UDP. -/
theorem timeExceeded4_protocol : quotedProtocol (timeExceeded4.drop 8) = some 17 := by
  decide +kernel

/-- RFC 4884 5.4, 7, 9: the length attribute delimits exactly the 128-octet
original datagram field, and the rest is an extension structure that parses,
its checksum verifying. -/
theorem timeExceeded4_multipart :
    icmpMultipart false timeExceeded4 =
      some ⟨original4 ++ List.replicate 100 0, some extensionStructure⟩ ∧
    icmpExtensionMeaning extensionStructure = some extension := by
  decide +kernel

/-- RFC 4884 9, negative: with length attribute 38 (152 octets, more than the
140 after the header) the length is improperly specified and the message
has no reading as original datagram plus extension. -/
theorem timeExceeded4_length_past_end :
    icmpMultipart false ([11, 0, 225, 48, 0, 38, 0, 0] ++ original4 ++ List.replicate 100 0 ++
      extensionStructure) = none := by
  decide +kernel

/-- RFC 792 negative: the checksum covers the extension
structure too, so changing one of its octets makes the message one a
receiver must reject. -/
theorem timeExceeded4_extension_corrupt :
    Icmp4HasError ([11, 0, 225, 48, 0, 32, 0, 0] ++ original4 ++ List.replicate 100 0 ++
      [32, 0, 65, 89, 0, 8, 1, 1, 222, 173, 190, 238]) .badChecksum := by
  simp only [Icmp4HasError, ChecksumVerifies]
  decide +kernel

/-- RFC 4443 2.3, 2.4 and RFC 4884 5: the ICMPv6 Time Exceeded with an
extension structure breaks no receive rule. -/
theorem timeExceeded6_accepted : ∀ e, ¬ Icmp6HasError router6 host6 timeExceeded6 e := by
  intro e
  cases e <;> simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies] <;> decide +kernel

/-- RFC 4443 2.3 negative: a changed extension octet breaks the checksum over
the pseudo-header and the whole message. -/
theorem timeExceeded6_extension_corrupt :
    Icmp6HasError router6 host6 ([3, 0, 30, 207, 16, 0, 0, 0] ++ original6 ++
      List.replicate 80 0 ++ [32, 0, 65, 89, 0, 8, 1, 1, 222, 173, 190, 238]) .badChecksum := by
  simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies]
  decide +kernel

end IcmpExtRecv
end FictionetSpec.Ip

end

section

set_option autoImplicit false
namespace FictionetSpec.Ip.TxFragWitnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Witness
/-- Negative witness 1 (RFC 791 §3.2): `DF = true` forbids fragmentation for
any fragment list. -/
theorem tx_frag_neg_df_forbids_fragmentation (frags : List Ipv4Datagram) :
    ¬ Ipv4Fragmentation 68 orig60Df frags := by
  intro h
  have h1 : orig60Df.header.df = false := h.1
  have hdf : orig60Df.header.df = true := by unfold orig60Df; decide +kernel
  rw [hdf] at h1
  cases h1

end FictionetSpec.Ip.TxFragWitnesses

end

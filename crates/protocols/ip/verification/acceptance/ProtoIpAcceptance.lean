import ProtoIpAcceptanceCore

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace IpAcceptance

/-! ## The forms of an address

Each mutant answers "no" for every address; it is refuted on an address of
the form: 224.0.0.1, 255.255.255.255, 127.0.0.1, 240.0.0.0, 0.0.0.0 and
ff02::1. -/

#rfc_acceptance IpAddress.multicast4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_multicast4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 3758096385#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsMulticast; decide)) (by simp))
  (pin := 7641636757578312839)

#rfc_acceptance IpAddress.limited_broadcast4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_limited_broadcast4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 4294967295#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsLimitedBroadcast; decide)) (by simp))
  (pin := 6232625592551382325)

#rfc_acceptance IpAddress.loopback4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_loopback4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 2130706433#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsLoopback; decide)) (by simp))
  (pin := 7774295103187948789)

#rfc_acceptance IpAddress.class_e4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_class_e4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 4026531840#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsClassE v4IsLimitedBroadcast; decide)) (by simp))
  (pin := 15715177571009129600)

#rfc_acceptance IpAddress.this_network4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_this_network4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 0#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsThisNetwork; decide)) (by simp))
  (pin := 17198854675041941840)

#rfc_acceptance IpAddress.zero_broadcast4_rfc
  (witness := ⟨0#u32, trivial⟩)
  (mutant address.is_zero_broadcast4 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 0#u32
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v4IsZeroBroadcast; decide)) (by simp))
  (pin := 16858635506160418609)

#rfc_acceptance IpAddress.all_nodes6_rfc
  (witness := ⟨0#u128, trivial⟩)
  (mutant address.is_all_nodes6 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 338963523518870617245727861364146307073#u128
    rw [WP.spec_ok] at h
    exact absurd (h.mpr (by unfold v6IsAllNodes; decide)) (by simp))
  (pin := 1315728543239631635)

#rfc_acceptance Ipv6FragmentOf.ipv6_fragment_of
  (witness := ⟨plain, sl [], trivial⟩)
  (mutant ipv6.fragment_at := fun _ _ => ok none)
  (refutes := fun claim => by
    have h := claim Ipv6Walk.C IpAcceptanceFacts.frag6aS
    have hv : Ipv6Valid Ipv6Walk.C
        (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) IpAcceptanceFacts.frag6aS.val) := by
      rw [IpAcceptanceFacts.frag6aS_wire]; exact IpAcceptanceFacts.frag6a_valid_C
    obtain ⟨r, hr, hok⟩ := Ipv4Decode.ok_of_spec (Ipv6Valid.ipv6_datagram_decode IpAcceptanceFacts.frag6aS)
    have hlim : ipv6OptionLimitAt Ipv6Walk.C 8
        (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) IpAcceptanceFacts.frag6aS.val) = none := by
      rw [IpAcceptanceFacts.frag6aS_wire]; decide +kernel
    obtain ⟨k, rfl⟩ := hok.2 hv hlim
    obtain ⟨r', hr', hm⟩ := Ipv4Decode.ok_of_spec (Ipv6Walk.ipv6_packet_decode IpAcceptanceFacts.frag6aS)
    rw [hr] at hr'
    simp only [Result.ok.injEq] at hr'
    subst hr'
    obtain ⟨m, hmean, htail, -⟩ := hm
    obtain ⟨-, q, e, hq, -, -, hqt, -⟩ := IpAcceptanceFacts.fragA_of_C
    rw [hmean, Option.some.injEq] at hq
    subst hq
    rw [hqt] at htail
    have hkt : ∃ a, k.tail = .Fragment a := by
      cases hk : k.tail with
      | Fragment a => exact ⟨a, rfl⟩
      | Upper _ _ => rw [hk] at htail; cases htail
      | Ipsec _ _ => rw [hk] at htail; cases htail
      | NoNext _ => rw [hk] at htail; cases htail
    obtain ⟨a, ha⟩ := hkt
    rw [hr, WP.spec_ok] at h
    have h2 := h k a rfl ha
    rw [WP.spec_ok] at h2
    obtain ⟨fr, hfr, -⟩ := h2
    cases hfr)
  (pin := 4459010716597410215)

/-- An Authentication Header as a sender writes it (RFC 4302 2.2 to 2.4): Next
Header 17, Payload Len 4 (24 octets), reserved zero, SPI 256, sequence 1, and
twelve octets of ICV. -/
def ahHeader : Slice U8 := sl ([17#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] ++
  List.replicate 12 0#u8) (by simp)

#rfc_acceptance Ipv6EncodeChain.ah_valid_spec
  (witness := ⟨sl [], 0#usize, by simp, trivial⟩)
  (mutant ipv6.ah_valid := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim ahHeader 0#usize (by simp [ahHeader])
    rw [WP.spec_ok] at h
    have ha : ∃ a, AhEncodes true a
        ((List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) ahHeader.val).drop (0#usize : Usize).val) :=
      ⟨⟨BitVec.ofNat 8 17, 0, BitVec.ofNat 32 256, BitVec.ofNat 32 1, List.replicate 12 0, []⟩, by
        simp only [ahHeader, sl_val]
        unfold AhEncodes
        decide +kernel⟩
    exact absurd (h.mpr ha) (by simp))
  (pin := 8249696929715974652)

/-- The node the decoder reads for: no option beyond its own, every protocol. -/
def nodeC : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩

#rfc_acceptance Ipv6Encoder.ipv6_encoder_contract
  (witness := ⟨ipv6.Receiver, ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes, nodeC,
    fun _ => rfl, fun _ => rfl, fun _ => ⟨0#u64, rfl, by simp [nodeC]⟩, trivial⟩)
  (mutant ipv6.encode := fun {R} _ out _ _ _ _ => ok (none, out))
  (refutes := fun claim => by
    have h := claim ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes nodeC
      (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨0#u64, rfl, by simp [nodeC]⟩)
    obtain ⟨-, hC, -⟩ := h
    obtain ⟨p, hp⟩ := FictionetSpec.Ip.Witness.example6_encodes nodeC
    have hl : FictionetSpec.Ip.Witness.example6.length ≤ Usize.max := by
      have : FictionetSpec.Ip.Witness.example6.length = 50 := by decide +kernel
      rw [this]; scalar_tac
    obtain ⟨_, _, _, _, _, hw⟩ := hC p _ hp hl
    rw [WP.spec_ok] at hw
    obtain ⟨n, hn, -⟩ := hw
    cases hn)
  (pin := 14879823020608224513)

/-- An ESP packet: SPI 256 (the least a sender may use, RFC 4303 2.1), sequence
number 1, and two sealed octets. -/
def espHeader : Slice U8 := sl [0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 42#u8, 43#u8]

#rfc_acceptance Ipv6EncodeChain.esp_valid_spec
  (witness := ⟨sl [], 0#usize, by simp, trivial⟩)
  (mutant ipv6.esp_valid := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim espHeader 0#usize (by simp [espHeader])
    rw [WP.spec_ok] at h
    have he : ∃ s, EspEncodes s
        ((List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) espHeader.val).drop (0#usize : Usize).val) :=
      ⟨⟨BitVec.ofNat 32 256, BitVec.ofNat 32 1, [42, 43]⟩, by
        simp only [espHeader, sl_val]
        unfold EspEncodes
        decide +kernel⟩
    exact absurd (h.mpr he) (by simp))
  (pin := 12432305937644090718)

/-! ## Coverage

The codec is responsible for the rules of the wire spec, `IpWireSpec`: how
octets decode and encode, which octets a receiver must or may reject, the
fields that identify a fragment's datagram, and the address formats. Each is
listed below with the theorem that covers it.

Until 2026-11-24 this list ran over the whole IP spec (then one module,
`IpProtoSpec`) and showed 107 rules as not covered. 102 of them are host,
router and layer rules: they relate octets to a node's state (addresses it
owns, groups it joined, held fragments, a rate limiter), its configuration,
its clock or its choices (what to quote in an error it originates, which
padding or extension order to send, when to fragment), so no codec can decide
them. They now live in `IpProtoSpec` and are listed, each with its status,
with the IP layer's coverage (`crates/layers/ip/verification/acceptance/LayerIpAcceptance.lean`),
whose top theorem `IpLayerTop.ip_meets_rfc` concludes them. `EspEncodes`
stayed in the wire spec (the IPv6 encoder's chain check decides it) and is
now covered. The other four are the wire encodings of optional extensions
the stack does not implement yet, in `IpExtWireSpec`: listed below,
not covered. -/

#rfc_coverage (spec := Ip.Spec.WireSpec)
  -- Covered: each rule with the theorem that states it. The theorems also state the layout
  -- the rules are written in (`v4Version` to `v4Dst`, `frameIpv4Options`, `v6Version` to
  -- `v6Dst`, `icmpType`, `icmpCode`, `icmp4Meaning`, `icmp6Meaning`, ...): those return numbers,
  -- flags and messages, not propositions, so they are no rules and are not counted here.
  -- The decoder refuses exactly the octets that break a must-reject rule (`Ipv4MustReject`), naming the rule (`Ipv4HasError`: a cut datagram, the version, the IHL, the checksum, Total Length, and each option that does not frame or breaks a rule of its definition, through `Ipv4OptionsError`), and accepts every other with its meaning and a trusted header; the may-reject rules (the reserved flag, a misaligned fragment, a repeated option, two source routes, padding not zero) are its caller's.
  FictionetSpec.Ip.Ipv4HasError => Ipv4Decode.ipv4_header_decode
  FictionetSpec.Ip.Ipv4MustReject => Ipv4Decode.ipv4_header_decode
  FictionetSpec.Ip.ChecksumVerifies => Ipv4Decode.ipv4_header_decode
  FictionetSpec.Ip.V4HeaderTrusted => Ipv4Decode.ipv4_header_decode
  FictionetSpec.Ip.Ipv4OptionsError => Ipv4Decode.ipv4_header_decode
  -- The emitter sends only encodings: every header it builds, with data of the length it was given, meets `Ipv4Encodes`, the Security levels included.
  FictionetSpec.Ip.Ipv4Encodes => Ipv4Encode.ipv4_header_encode
  -- The slice writer leaves an encoding of the datagram it was asked for, over any data.
  FictionetSpec.Ip.Ipv4Encodes => Ipv4Write.ipv4_header_write
  FictionetSpec.Ip.Ipv4SecurityLevel => Ipv4Encode.ipv4_header_encode
  -- RFC 1812 5.2.2 (`V4BadIhlReportable`) is decided by `icmp::reportable_v4_bad_ihl`.
  FictionetSpec.Ip.V4BadIhlReportable => IcmpEncoder.icmp4_bad_ihl_reportable
  FictionetSpec.Ip.Ipv4Valid => Ipv4Decode.ipv4_datagram_decode
  -- The encoder that hands `PutIpv4::new` a datagram's fields and the octets of its options
  -- area sends an encoding of every datagram it answers and answers every datagram that has one.
  FictionetSpec.Ip.Ipv4EncoderContract => Ipv4EncodeComplete.ipv4_encoder_contract
  -- IPv6: the packet decoder refuses only a packet that breaks a rule, naming it (`Ipv6HasError`: a cut packet, the version, and each error the header walk `ipv6Walk` stops at or records), and accepts a packet only with its meaning (`ipv6Meaning`).
  FictionetSpec.Ip.Ipv6HasError => Ipv6Walk.ipv6_packet_decode
  -- `ipv6::decode` refuses every must-reject packet and accepts every valid one.
  FictionetSpec.Ip.Ipv6MustReject => Ipv6Valid.ipv6_datagram_decode
  FictionetSpec.Ip.Ipv6Valid => Ipv6Valid.ipv6_datagram_decode
  FictionetSpec.Ip.Ipv6Encodes => Ipv6Write.ipv6_header_write
  -- `ipv6::encode`, for every node (`Ipv6Config`, given to it as `ipv6::Recognizes`): every packet it writes is an encoding of the packet it was given, and every encoding that fits in memory is one it writes for some input; so the encoder answering with those writes meets the contract.
  FictionetSpec.Ip.Ipv6EncoderContract => Ipv6Encoder.ipv6_encoder_contract
  -- ICMP and ICMPv6: `read_v4` and `read_v6` cover whole-message decoding (`Icmp4HasError`, `Icmp6HasError`, `Icmp6ChecksumVerifies`); `write` + `put16` + quote checks + `Internet` / `pseudo6` cover `Icmp4Encodes`, `Icmp6Encodes`, `Icmp4EncoderContract` and `Icmp6EncoderContract`.
  FictionetSpec.Ip.Icmp4HasError => IcmpMessage.icmp4_message_decode
  FictionetSpec.Ip.Icmp4Encodes => IcmpWrite.icmp4_write_seal
  FictionetSpec.Ip.Icmp4EncoderContract => IcmpEncoder.icmp4_encoder_contract
  FictionetSpec.Ip.Icmp6ChecksumVerifies => IcmpMessage.icmp6_message_decode
  FictionetSpec.Ip.Icmp6HasError => IcmpMessage.icmp6_message_decode
  FictionetSpec.Ip.Icmp6Encodes => IcmpWrite.icmp6_write_seal
  FictionetSpec.Ip.Icmp6EncoderContract => IcmpEncoder.icmp6_encoder_contract
  -- AH: `ipv6::ah_valid`, the encoder's check of an Authentication Header it sends after the header chain, takes exactly the octets that are an AH encoding (`AhEncodes true`, IPv6 alignment). The emitter `ip::PutExtension` for AH is not proved.
  FictionetSpec.Ip.AhEncodes => Ipv6EncodeChain.ah_valid_spec
  -- ESP: `ipv6::esp_valid`, the encoder's check of an ESP header it sends after the header chain, takes exactly the octets that are an ESP encoding (`EspEncodes`: an SPI of at least 256, a sequence number, at least two sealed octets).
  FictionetSpec.Ip.EspEncodes => Ipv6EncodeChain.esp_valid_spec
  FictionetSpec.Ip.Ipv4Atomic => Ipv4Rows.ipv4_atomic
  FictionetSpec.Ip.Ipv4IncompleteSourceRoute => Ipv4Deliver.ipv4_deliver_decode
  FictionetSpec.Ip.Ipv4Whole => Ipv4Rows.ipv4_whole
  -- RFC 8200 4.5: a fragment's reassembly record is bound to its packet exactly when its fields are the ones `ipv6::decode` and `ipv6::fragment_at` read, for every node.
  FictionetSpec.Ip.Ipv6FragmentOf => Ipv6FragmentOf.ipv6_fragment_of
  -- RFC 2711 3: `ipv6::encode` writes RSVP (protocol 46) only with a Router Alert for RSVP in Hop-by-Hop Options, as `Ipv6Encodes` asks.
  FictionetSpec.Ip.Ipv6RouterAlertRequired => Ipv6Encoder.ipv6_encoder_contract
  FictionetSpec.Ip.SameIpv4Datagram => Ipv4Rows.same_ipv4_datagram
  FictionetSpec.Ip.SameIpv6Packet => Ipv6Fragment.same_ipv6_packet
  FictionetSpec.Ip.carriesIcmp6ErrorOrRedirect => Ipv6Carries.carries_icmp6_error_rfc
  FictionetSpec.Ip.v4IsClassE => IpAddress.class_e4_rfc
  FictionetSpec.Ip.v4IsLimitedBroadcast => IpAddress.limited_broadcast4_rfc
  FictionetSpec.Ip.v4IsLoopback => IpAddress.loopback4_rfc
  FictionetSpec.Ip.v4IsMulticast => IpAddress.multicast4_rfc
  FictionetSpec.Ip.v4IsThisNetwork => IpAddress.this_network4_rfc
  FictionetSpec.Ip.v4IsZeroBroadcast => IpAddress.zero_broadcast4_rfc
  FictionetSpec.Ip.v6IsAllNodes => IpAddress.all_nodes6_rfc

/-- An ESP dummy packet carrying `[42, 43]` with trailer `[0, 59]` (`EspPlaintextEncodes`). -/
def espDummy : Slice U8 :=
  sl [0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 42#u8, 43#u8, 0#u8, 59#u8]

#rfc_acceptance IpExtCodec.esp_plaintext_valid_spec
  (witness := ⟨espDummy, 0#usize, by simp [espDummy, Slice.length], false, true, 0, 4,
    ⟨[42, 43], [], 59⟩, [42, 43, 0, 59], [0, 0, 1, 0, 0, 0, 0, 1], [42, 43, 0, 59],
    by unfold EspPlaintextEncodes; decide +kernel, rfl, Nat.le_refl _,
    by decide +kernel, trivial⟩)
  (mutant ipv6.esp_valid := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim espDummy 0#usize (by simp [espDummy, Slice.length]) false true 0 4
      ⟨[42, 43], [], 59⟩ [42, 43, 0, 59] [0, 0, 1, 0, 0, 0, 0, 1] [42, 43, 0, 59]
      (by unfold EspPlaintextEncodes; decide +kernel) rfl (Nat.le_refl _) (by decide +kernel)
    rw [WP.spec_ok] at h
    exact Bool.false_ne_true (h.mpr (by decide +kernel)))
  (pin := 11562459652431692522)

/-- The unsealed body of `IcmpExtRecv.extension` (version 2, zero checksum field, one 8-octet object). -/
def extUnsealed : Slice U8 :=
  sl [32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 8#u8, 1#u8, 1#u8, 222#u8, 173#u8, 190#u8, 239#u8]

#rfc_acceptance IpExtCodec.icmp_extension_seal
  (witness := ⟨FictionetSpec.Ip.IcmpExtRecv.extension, extUnsealed, by decide,
    by simp [FictionetSpec.Ip.IcmpExtRecv.extension], by decide +kernel, trivial⟩)
  (mutant icmp.seal4 := fun m => ok (true, m))
  (refutes := fun claim => by
    have h := claim FictionetSpec.Ip.IcmpExtRecv.extension extUnsealed (by decide)
      (by simp [FictionetSpec.Ip.IcmpExtRecv.extension]) (by decide +kernel)
    rw [WP.spec_ok] at h
    have hv := h.2.2.2
    revert hv
    simp [extUnsealed, ChecksumVerifies, toWire]
    decide +kernel)
  (pin := 15628199384877917284)

/-- The multi-part ICMPv4 Time Exceeded witness of `IpIcmpExtRecvWitnesses` as a slice. -/
def extTimeExceeded4 : Slice U8 :=
  sl (FictionetSpec.Ip.IcmpExtRecv.timeExceeded4.map fun (b : UInt8) => (⟨b.toBitVec⟩ : U8))
    (by decide +kernel)

def extBase4 : Bytes :=
  withChecksum ([11, 0, 0, 0, 0, 0, 0, 0] ++ FictionetSpec.Ip.IcmpExtRecv.original4) 2

theorem extTimeExceeded4_encodes :
    Icmp4ExtendedEncodes (.timeExceeded 0 FictionetSpec.Ip.IcmpExtRecv.original4)
      FictionetSpec.Ip.IcmpExtRecv.extension
      (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) extTimeExceeded4.val) 20 := by
  have hwire : List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) extTimeExceeded4.val =
      FictionetSpec.Ip.IcmpExtRecv.timeExceeded4 := by decide +kernel
  rw [hwire]
  refine ⟨Nat.le_refl 20, extBase4, FictionetSpec.Ip.IcmpExtRecv.extensionStructure,
    ?_, by decide +kernel,
    ⟨by decide, by simp [FictionetSpec.Ip.IcmpExtRecv.extension], Or.inl (by decide +kernel)⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold Icmp4Encodes
  refine ⟨fun err => by
      cases err <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

#rfc_acceptance IpExtCodec.icmp4_extended_decode
  (witness := ⟨extTimeExceeded4, .timeExceeded 0 FictionetSpec.Ip.IcmpExtRecv.original4,
    FictionetSpec.Ip.IcmpExtRecv.extension, 20, extTimeExceeded4_encodes, trivial⟩)
  (mutant icmp.read_v4 := fun _ => ok (.Err .Checksum))
  (refutes := fun claim => by
    have h := claim extTimeExceeded4 (.timeExceeded 0 FictionetSpec.Ip.IcmpExtRecv.original4)
      FictionetSpec.Ip.IcmpExtRecv.extension 20 extTimeExceeded4_encodes
    rw [WP.spec_ok] at h
    obtain ⟨_, hh, -⟩ := h
    cases hh)
  (pin := 8627061244080933360)

def router6U128 : U128 := ⟨FictionetSpec.Ip.IcmpExtRecv.router6⟩
def host6U128 : U128 := ⟨FictionetSpec.Ip.IcmpExtRecv.host6⟩

/-- The multi-part ICMPv6 Time Exceeded witness of `IpIcmpExtRecvWitnesses` as a slice. -/
def extTimeExceeded6 : Slice U8 :=
  sl (FictionetSpec.Ip.IcmpExtRecv.timeExceeded6.map fun (b : UInt8) => (⟨b.toBitVec⟩ : U8))
    (by decide +kernel)

def extBase6 : Bytes :=
  (withChecksum (pseudoHeader6 FictionetSpec.Ip.IcmpExtRecv.router6
    FictionetSpec.Ip.IcmpExtRecv.host6 56 nhIcmpv6 ++
    ([3, 0, 0, 0, 0, 0, 0, 0] ++ FictionetSpec.Ip.IcmpExtRecv.original6)) 42).drop 40

theorem extTimeExceeded6_encodes :
    Icmp6ExtendedEncodes router6U128.bv host6U128.bv
      (.timeExceeded 0 FictionetSpec.Ip.IcmpExtRecv.original6)
      FictionetSpec.Ip.IcmpExtRecv.extension
      (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) extTimeExceeded6.val) 40 := by
  have hwire : List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) extTimeExceeded6.val =
      FictionetSpec.Ip.IcmpExtRecv.timeExceeded6 := by decide +kernel
  have hr6 : router6U128.bv = FictionetSpec.Ip.IcmpExtRecv.router6 := rfl
  have hh6 : host6U128.bv = FictionetSpec.Ip.IcmpExtRecv.host6 := rfl
  rw [hwire, hr6, hh6]
  refine ⟨Nat.le_refl 40, extBase6, FictionetSpec.Ip.IcmpExtRecv.extensionStructure,
    ?_, by decide +kernel,
    ⟨by decide, by simp [FictionetSpec.Ip.IcmpExtRecv.extension], Or.inl (by decide +kernel)⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold Icmp6Encodes
  refine ⟨fun err => by
      cases err <;> simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies] <;>
        decide +kernel,
    by decide +kernel, by decide +kernel,
    by intro _; decide +kernel,
    by intro h; revert h; decide +kernel,
    by intro h; revert h; decide +kernel,
    by intro _; decide +kernel,
    by intro h; revert h; decide +kernel⟩

#rfc_acceptance IpExtCodec.icmp6_extended_decode
  (witness := ⟨router6U128, host6U128, extTimeExceeded6,
    .timeExceeded 0 FictionetSpec.Ip.IcmpExtRecv.original6,
    FictionetSpec.Ip.IcmpExtRecv.extension, 40, extTimeExceeded6_encodes, trivial⟩)
  (mutant icmp.read_v6 := fun _ _ _ => ok (.Err .Checksum))
  (refutes := fun claim => by
    have h := claim router6U128 host6U128 extTimeExceeded6
      (.timeExceeded 0 FictionetSpec.Ip.IcmpExtRecv.original6)
      FictionetSpec.Ip.IcmpExtRecv.extension 40 extTimeExceeded6_encodes
    rw [WP.spec_ok] at h
    obtain ⟨_, hh, -⟩ := h
    cases hh)
  (pin := 2241771712012598173)

/-! The optional extensions (`IpExtWireSpec`), covered by `IpExtCodec`
(`ipv6::esp_valid` on ESP plaintexts, `icmp::seal4` on extension structures,
and `icmp::read_v4` / `icmp::read_v6` backwards-compatible reception of
multi-part ICMPv4 and ICMPv6 errors). -/
#rfc_coverage (spec := Ip.Spec.ExtWire)
  FictionetSpec.Ip.EspPlaintextEncodes => IpExtCodec.esp_plaintext_valid_spec
  FictionetSpec.Ip.IcmpExtensionEncodes => IpExtCodec.icmp_extension_seal
  FictionetSpec.Ip.Icmp4ExtendedEncodes => IpExtCodec.icmp4_extended_decode
  FictionetSpec.Ip.Icmp6ExtendedEncodes => IpExtCodec.icmp6_extended_decode

end IpAcceptance

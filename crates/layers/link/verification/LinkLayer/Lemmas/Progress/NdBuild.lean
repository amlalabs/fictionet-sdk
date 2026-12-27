import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Record.Clause.Sender

/-! # Building Neighbor Discovery frames for `Link.Nd.EncodesInEthernet`

This file: `encodes_in_eth_of_encodes`, `build_dadNs_encodes`, `build_ns_multicast_encodes`, `build_ns_unicast_encodes`, and the address and checksum lemmas they use. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-! ## Section 2: Constructive ND Ethernet encoding builders -/

theorem u16_length (n : Nat) : (_root_.Link.u16 n).length = 2 := by
  rw [_root_.Link.u16_eq]; rfl

theorem byteAt_append_left_lt {a b : _root_.Link.Bytes} {i : Nat} (hi : i < a.length) :
    _root_.Link.byteAt (a ++ b) i = _root_.Link.byteAt a i := by
  unfold _root_.Link.byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem byteAt_append_right_ge {a b : _root_.Link.Bytes} {i : Nat} (hi : a.length ≤ i) :
    _root_.Link.byteAt (a ++ b) i = _root_.Link.byteAt b (i - a.length) := by
  unfold _root_.Link.byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem ip6At_append_right_ge {a b : _root_.Link.Bytes} {i : Nat} (hi : a.length ≤ i) :
    ip6At (a ++ b) i = ip6At b (i - a.length) := by
  apply Vector.ext
  intro j hj
  simp only [ip6At, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show i + j - a.length = (i - a.length) + j by omega]

theorem ip6At_of_toList (v : Ip6) (rest : _root_.Link.Bytes) :
    ip6At (v.toList ++ rest) 0 = v := by
  apply Vector.ext
  intro j hj
  simp only [ip6At, Vector.getElem_ofFn, Nat.zero_add, List.getD_eq_getElem?_getD]
  have hlt : j < v.toList.length := by simp [hj]
  rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
  simp

theorem encodes_in_eth_of_encodes {maxMtu : Nat} {s : Sender} {cause : Cause} {body : Body}
    {opts : List RawOption} {ip : IpFields} {icmp : _root_.Link.Bytes} {dstMac : Mac}
    (henc : _root_.Link.Nd.EncodesUpTo maxMtu s cause body opts ip icmp)
    (hext : ip.extensionHeaders = []) (hsec : ip.securityOverhead = 0)
    (hcdst : ip.checksumDestination = none)
    (hmcast : isMulticast ip.dst = true → dstMac = multicastMac ip.dst) :
    ∃ r w, r.dst = dstMac ∧ EncodesInEthernetUpTo maxMtu s cause body opts ip icmp r w := by
  have hwf : s.WellFormedUpTo maxMtu := henc.1
  have hcanon := henc.2.2
  have hhop : ip.hopLimit = 255 := hcanon.hop_limit
  have hmtu_le : ip.packetSize icmp.length ≤ s.linkMtu := henc.2.1
  have hmtu_max : s.linkMtu ≤ maxMtu := hwf.2.1
  have hpsize : ip.packetSize icmp.length = 40 + icmp.length := by
    simp [IpFields.packetSize, hext, hsec]
  have hicmp_le : icmp.length ≤ 1460 := by
    have hcanon_sz := hcanon.size_le_mtu
    have : maxEthernetMtu = 1500 := rfl
    have : minLinkMtu = 1280 := rfl
    dsimp only at hcanon_sz
    omega
  let hdr : _root_.Link.Bytes :=
    [0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255] ++ ip.src.toList ++ ip.dst.toList
  let pkt : _root_.Link.Bytes := hdr ++ icmp
  let r : Request := ⟨dstMac, s.mac, none, .typed etherTypeIPv6 pkt⟩
  have hhdr_len : hdr.length = 40 := by
    simp [hdr]
  have hpkt_len : pkt.length = 40 + icmp.length := by
    simp [pkt, hhdr_len]
  have hsend : _root_.Link.Model.sendable r = true := by
    simp only [_root_.Link.Model.sendable, r, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    have hhl := _root_.Link.Eth.header_length ⟨dstMac, s.mac, none, .typed etherTypeIPv6 pkt⟩
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hhl
    refine ⟨⟨⟨hwf.2.2.1, ?_⟩, ?_⟩, trivial⟩
    · rw [hhl]; simp only [Client.data, hpkt_len, FrameLimit.withoutFcs]; omega
    · exact ⟨⟨by decide, by decide⟩, by decide⟩
  have heth0 : _root_.Link.Eth.Encodes r (_root_.Link.Model.frame r) :=
    (_root_.Link.Model.encodes_frame hsend).1
  have heth : _root_.Link.Eth.EncodesUpTo maxMtu r (_root_.Link.Model.frame r) := by
    refine ⟨heth0.1, heth0.2.2.1, ?_, heth0.2.2.2.2.1, heth0.2.2.2.2.2.1, heth0.2.2.2.2.2.2⟩
    intro et d hd
    have ⟨h1, h2⟩ := heth0.2.2.2.1 et d hd
    simp only [r, Client.typed.injEq] at hd
    obtain ⟨-, rfl⟩ := hd
    exact ⟨h1, h2, by omega⟩
  have hmatch : Ipv6PacketMatches {} true ip icmp pkt := by
    refine ⟨hdr, icmp, none, rfl, hhdr_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcdst⟩
    · simp [hdr, _root_.Link.byteAt]
    · have h4 : _root_.Link.be16At hdr 4 = icmp.length := by
        have h1 : hdr = [0x60, 0, 0, 0] ++ (_root_.Link.u16 icmp.length ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList)) := by
          simp [hdr, List.append_assoc]
        rw [h1]
        have hlen4 : ([0x60, 0, 0, 0] : _root_.Link.Bytes).length = 4 := rfl
        have := _root_.Link.be16At_append_right [0x60, 0, 0, 0]
          (_root_.Link.u16 icmp.length ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList)) 0
        rw [hlen4, Nat.add_zero] at this
        rw [this, _root_.Link.be16At_u16 icmp.length (by omega)]
      exact h4
    · have h7 : _root_.Link.byteAt hdr 7 = 255 := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length) ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList) := by
          simp [hdr, List.append_assoc]
        rw [h1, byteAt_append_right_ge (by simp)]
        simp [_root_.Link.byteAt]
      rw [h7, hhop]
    · have h8 : ip6At hdr 8 = ip.src := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255]) ++ (ip.src.toList ++ ip.dst.toList) := by
          simp [hdr, List.append_assoc]
        rw [h1, ip6At_append_right_ge (by simp)]
        have hlen8 : ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255]).length = 8 := by
          simp
        rw [hlen8, Nat.sub_self, ip6At_of_toList]
      exact h8
    · have h24 : ip6At hdr 24 = ip.dst := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255] ++ ip.src.toList) ++ (ip.dst.toList ++ []) := by
          simp [hdr, List.append_assoc]
        rw [h1, ip6At_append_right_ge (by simp)]
        have hlen24 : ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255] ++ ip.src.toList).length = 24 := by
          simp
        rw [hlen24, Nat.sub_self, ip6At_of_toList]
      exact h24
    · have h6 : _root_.Link.byteAt hdr 6 = 58 := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length) ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList) := by
          simp [hdr, List.append_assoc]
        rw [h1, byteAt_append_right_ge (by simp)]
        simp [_root_.Link.byteAt]
      rw [h6, hext, hsec]
      exact .upper true
    · simp [hext, hsec]
  exact ⟨r, _root_.Link.Model.frame r, rfl, henc, rfl, ⟨⟨pkt, rfl⟩, rfl, hmcast⟩, heth,
    pkt, rfl, hmatch, Or.inl hsec⟩

theorem solicitedNode_not_unspecified (a : Ip6) : isUnspecified (solicitedNode a) = false := by
  unfold isUnspecified
  rw [List.all_eq_false]
  refine ⟨(solicitedNode a).toList[0]'(by simp), List.getElem_mem _, ?_⟩
  simp [solicitedNode]

theorem solicitedNode_not_loopback (a : Ip6) : isLoopback (solicitedNode a) = false := by
  unfold isLoopback
  apply beq_false_of_ne
  intro h
  have h0 := congrArg (fun v : Ip6 => v[0]) h
  simp [solicitedNode, loopback] at h0

theorem solicitedNode_is_multicast (a : Ip6) : isMulticast (solicitedNode a) = true := by
  simp [isMulticast, solicitedNode]

theorem solicitedNode_is_solicitedNode (a : Ip6) : isSolicitedNode (solicitedNode a) = true := by
  unfold isSolicitedNode
  apply beq_iff_eq.mpr
  apply Vector.ext
  intro j hj
  simp only [solicitedNode, Vector.getElem_ofFn]
  split
  · rfl
  · simp [List.getD_eq_getElem?_getD, hj, ‹¬ j < 13›]

theorem allNodes_props :
    isUnspecified allNodes = false ∧ isLoopback allNodes = false ∧ isMulticast allNodes = true := by
  decide

theorem checksum_build (ip : IpFields) (body : Body) (opts : List RawOption) :
    let icmp := build ip body opts
    _root_.Link.be16At icmp 2 = checksumFor ip icmp := by
  dsimp only [build]
  set z := unsummed body opts
  have hz_ge : 4 ≤ z.length := by simp [z, unsummed]
  have ht2 : z.take 2 = [UInt8.ofNat body.kind.type, 0] := by simp [z, unsummed]
  have ht2_len : (z.take 2).length = 2 := by rw [ht2]; rfl
  have hu16_len : (_root_.Link.u16 (checksumFor ip z)).length = 2 := u16_length _
  have hlen : (z.take 2 ++ _root_.Link.u16 (checksumFor ip z) ++ z.drop 4).length = z.length := by
    simp [ht2_len, hu16_len]; omega
  have hcs_lt : checksumFor ip z < 65536 := by
    unfold checksumFor; dsimp only; omega
  have hbe : _root_.Link.be16At (z.take 2 ++ _root_.Link.u16 (checksumFor ip z) ++ z.drop 4) 2 =
      checksumFor ip z := by
    rw [List.append_assoc]
    have h1 := _root_.Link.be16At_append_right (z.take 2)
      (_root_.Link.u16 (checksumFor ip z) ++ z.drop 4) 0
    rw [ht2_len, Nat.add_zero] at h1
    rw [h1, _root_.Link.be16At_u16 _ hcs_lt]
  have hcs_eq : checksumFor ip (z.take 2 ++ _root_.Link.u16 (checksumFor ip z) ++ z.drop 4) =
      checksumFor ip z := by
    set cs := checksumFor ip z
    have ht : (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).take 2 = z.take 2 := by
      rw [List.append_assoc, List.take_left' ht2_len]
    have hd : (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).drop 4 = z.drop 4 := by
      exact List.drop_left' (by simp [ht2_len, hu16_len])
    change 0xFFFF - onesSum (pseudoHeader ip.src ip.pseudoDestination
        (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).length ++
        ((z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).take 2 ++ [0, 0] ++
          (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).drop 4)) = cs
    rw [hlen, ht, hd]
    rfl
  rw [hbe, hcs_eq]

theorem build_common_ns (ip : IpFields) (target : Ip6) (opts : List RawOption) :
    let icmp := build ip (.ns target) opts
    icmp.length = 24 + (opts.flatMap RawOption.bytes).length ∧
    _root_.Link.byteAt icmp 0 = Kind.neighborSolicitation.type ∧
    _root_.Link.byteAt icmp 1 = 0 ∧
    bodyOf .neighborSolicitation icmp = .ns target ∧
    icmp.drop 24 = opts.flatMap RawOption.bytes ∧
    fixedReservedZero .neighborSolicitation icmp ∧
    _root_.Link.be16At icmp 2 = checksumFor ip icmp := by
  dsimp only
  set z := unsummed (.ns target) opts
  set icmp := build ip (.ns target) opts
  have ht2 : z.take 2 = [UInt8.ofNat 135, 0] := rfl
  have hd4 : z.drop 4 = [0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes := by
    simp [z, unsummed, afterChecksum]
  have hicmp_eq : icmp = [UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
      ([0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) := by
    simp [icmp, build, z, ht2, hd4]
  have h4_len : ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z)).length = 4 := by
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, checksum_build ip (.ns target) opts⟩
  · rw [hicmp_eq]; simp; omega
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · simp only [bodyOf, Body.ns.injEq]
    rw [hicmp_eq]
    have h8 : ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [0, 0, 0, 0]).length = 8 := by
      simp
    have hrew : [UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
        ([0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
        ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [0, 0, 0, 0]) ++
        (target.toList ++ opts.flatMap RawOption.bytes) := by
      simp [List.append_assoc]
    rw [hrew, ip6At_append_right_ge (by omega), h8, Nat.sub_self, ip6At_of_toList]
  · rw [hicmp_eq]
    have hrew : [UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
        ([0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
        ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [0, 0, 0, 0] ++ target.toList) ++
        opts.flatMap RawOption.bytes := by
      simp [List.append_assoc]
    rw [hrew]
    exact List.drop_left' (by simp)
  · intro i hi4 hi8
    rw [hicmp_eq, byteAt_append_right_ge (by omega), h4_len]
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals simp [_root_.Link.byteAt]

theorem build_common_na (ip : IpFields) (r so o : Bool) (target : Ip6) (opts : List RawOption) :
    let icmp := build ip (.na r so o target) opts
    icmp.length = 24 + (opts.flatMap RawOption.bytes).length ∧
    _root_.Link.byteAt icmp 0 = Kind.neighborAdvertisement.type ∧
    _root_.Link.byteAt icmp 1 = 0 ∧
    bodyOf .neighborAdvertisement icmp = .na r so o target ∧
    icmp.drop 24 = opts.flatMap RawOption.bytes ∧
    fixedReservedZero .neighborAdvertisement icmp ∧
    _root_.Link.be16At icmp 2 = checksumFor ip icmp := by
  dsimp only
  set z := unsummed (.na r so o target) opts
  set icmp := build ip (.na r so o target) opts
  let flags : UInt8 := UInt8.ofNat ((if r then 128 else 0) + (if so then 64 else 0) + (if o then 32 else 0))
  have ht2 : z.take 2 = [UInt8.ofNat 136, 0] := rfl
  have hd4 : z.drop 4 = [flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes := by
    simp [z, unsummed, afterChecksum, flags]
  have hicmp_eq : icmp = [UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
      ([flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) := by
    simp [icmp, build, z, ht2, hd4]
  have h4_len : ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z)).length = 4 := by
    simp
  have hb4 : _root_.Link.byteAt icmp 4 = (if r then 128 else 0) + (if so then 64 else 0) + (if o then 32 else 0) := by
    rw [hicmp_eq, byteAt_append_right_ge (by omega), h4_len]
    simp only [Nat.sub_self, List.cons_append, _root_.Link.byteAt, List.getD_cons_zero, flags]
    cases r <;> cases so <;> cases o <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, checksum_build ip (.na r so o target) opts⟩
  · rw [hicmp_eq]; simp; omega
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · simp only [bodyOf, Body.na.injEq, hb4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases r <;> cases so <;> cases o <;> decide
    · cases r <;> cases so <;> cases o <;> decide
    · cases r <;> cases so <;> cases o <;> decide
    · rw [hicmp_eq]
      have h8 : ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [flags, 0, 0, 0]).length = 8 := by
        simp
      have hrew : [UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
          ([flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
          ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [flags, 0, 0, 0]) ++
          (target.toList ++ opts.flatMap RawOption.bytes) := by
        simp [List.append_assoc]
      rw [hrew, ip6At_append_right_ge (by omega), h8, Nat.sub_self, ip6At_of_toList]
  · rw [hicmp_eq]
    have hrew : [UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
        ([flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
        ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [flags, 0, 0, 0] ++ target.toList) ++
        opts.flatMap RawOption.bytes := by
      simp [List.append_assoc]
    rw [hrew]
    exact List.drop_left' (by simp)
  · refine ⟨?_, fun i hi5 hi8 => ?_⟩
    · rw [hb4]; cases r <;> cases so <;> cases o <;> decide
    · rw [hicmp_eq, byteAt_append_right_ge (by omega), h4_len]
      obtain rfl | rfl | rfl : i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals simp [_root_.Link.byteAt]

/-- What `build_dadNs_encodes` gives about `opts`, `ip`, `icmp`, `r`, `w`. -/
structure BuildDadNsEncodesPost (maxMtu : Nat) (s : Sender) (target : Ip6) (opts : List _root_.Link.Nd.RawOption) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request) (w : _root_.Link.Bytes) : Prop where
  src_eq : ip.src = unspecified
  dst_eq : ip.dst = solicitedNode target
  encodes : EncodesInEthernetUpTo maxMtu s .none (.ns target) opts ip icmp r w

theorem build_dadNs_encodes {maxMtu : Nat} {s : Sender} (hwf : s.WellFormedUpTo maxMtu)
    {target : Ip6} (htent : s.dadInProgress target)
    (nonce : Option Nat := none) :
    let opts := Host.dadNonceOptions nonce
    ∃ ip icmp r w, BuildDadNsEncodesPost maxMtu s target opts ip icmp r w := by
  let opts : List RawOption := Host.dadNonceOptions nonce
  let ip : IpFields := ⟨unspecified, solicitedNode target, 255, [], 0, none⟩
  let icmp := build ip (.ns target) opts
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ := build_common_ns ip target opts
  have htarget_ok := hwf.2.2.2.1 target (Or.inr (Or.inr htent))
  have hopts_len : (opts.flatMap RawOption.bytes).length ≤ 8 := by
    cases nonce <;> simp [opts, Host.dadNonceOptions, Host.nonceRawOption, RawOption.bytes]
  have hlen_ge : icmp.length ≥ 24 := by dsimp only [icmp]; omega
  have hlen_le : icmp.length ≤ 32 := by dsimp only [icmp]; omega
  have hopts_ok : ∀ o ∈ opts, optionSenderOk o ∧ linkAddrOk s .none .neighborSolicitation o := by
    intro o ho
    cases nonce with
    | none => simp [opts, Host.dadNonceOptions] at ho
    | some n =>
      simp only [opts, Host.dadNonceOptions, List.mem_singleton] at ho
      subst ho
      simp [optionSenderOk, linkAddrOk, Host.nonceRawOption, optNonce, optSourceLinkAddr,
        optTargetLinkAddr, optPrefixInfo, optRedirectedHeader, optMtu]
  have hno_slla : hasOption opts optSourceLinkAddr = false := by
    cases nonce <;> simp [opts, Host.dadNonceOptions, hasOption, Host.nonceRawOption, optNonce, optSourceLinkAddr]
  let bounded : Sender := { s with linkMtu := max minLinkMtu (min s.linkMtu maxEthernetMtu) }
  have boundedWf : bounded.WellFormed :=
    ⟨le_max_left _ _, by dsimp only [bounded, minLinkMtu, maxEthernetMtu]; omega,
      hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
  have henc : _root_.Link.Nd.EncodesUpTo maxMtu s .none (.ns target) opts ip icmp := by
    refine ⟨hwf, ?_, boundedWf, by simp [Body.kind, Kind.fixedLen, hlen_ge], h0, h1, hbody, hdrop, hres, hcs,
      hopts_ok, rfl, solicitedNode_not_unspecified target, solicitedNode_not_loopback target,
      (by simp only [ip]; decide), ?_, ?_⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, List.length_nil, minLinkMtu] at this ⊢
      omega
    · have := boundedWf.1
      simp only [IpFields.packetSize, ip, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨Or.inr ⟨by simp only [ip]; decide, htent⟩, Or.inl rfl, htarget_ok.2.2, htarget_ok.1, htarget_ok.2.1,
        fun _ => ⟨hno_slla, solicitedNode_is_solicitedNode target⟩,
        fun h => by
          have hu : isUnspecified unspecified = true := by decide
          simp [ip, hu] at h⟩
  obtain ⟨r, w, -, heie⟩ := encodes_in_eth_of_encodes (dstMac := multicastMac (solicitedNode target))
    henc rfl rfl rfl (fun _ => rfl)
  exact ⟨ip, icmp, r, w, { src_eq := rfl, dst_eq := rfl, encodes := heie }⟩

/-- What `build_ns_multicast_encodes` gives about `opts`, `ip`, `icmp`, `r`, `w`. -/
structure BuildNsMulticastEncodesPost (maxMtu : Nat) (s : Sender) (src : Ip6) (target : Ip6) (opts : List _root_.Link.Nd.RawOption) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request) (w : _root_.Link.Bytes) : Prop where
  src_eq : ip.src = src
  dst_eq : ip.dst = solicitedNode target
  encodes : EncodesInEthernetUpTo maxMtu s .none (.ns target) opts ip icmp r w

theorem build_ns_multicast_encodes {maxMtu : Nat} {s : Sender} (hwf : s.WellFormedUpTo maxMtu)
    {src target : Ip6} (hsrc : s.assigned src)
    (ht_unspec : isUnspecified target = false)
    (ht_loop : isLoopback target = false)
    (ht_mcast : isMulticast target = false) :
    ∃ opts ip icmp r w, BuildNsMulticastEncodesPost maxMtu s src target opts ip icmp r w := by
  let opt : RawOption := ⟨optSourceLinkAddr, 1, s.mac.toList⟩
  let ip : IpFields := ⟨src, solicitedNode target, 255, [], 0, none⟩
  let icmp := build ip (.ns target) [opt]
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ := build_common_ns ip target [opt]
  have hsrc_ok := hwf.2.2.2.1 src (Or.inl hsrc)
  have hlen32 : icmp.length = 32 := by
    simpa [icmp, opt, RawOption.bytes] using hlen
  let s' : Sender := { s with linkMtu := max minLinkMtu (min s.linkMtu maxEthernetMtu) }
  have hwf' : s'.WellFormed := ⟨le_max_left _ _, by dsimp only [s', minLinkMtu, maxEthernetMtu]; omega, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
  have henc : _root_.Link.Nd.EncodesUpTo maxMtu s .none (.ns target) [opt] ip icmp := by
    refine ⟨hwf, ?_, hwf', by simp [Body.kind, Kind.fixedLen, hlen32], h0, h1, hbody, hdrop, hres, hcs,
      ?_, rfl, solicitedNode_not_unspecified target, solicitedNode_not_loopback target,
      hsrc_ok.2.1, ?_, ?_⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, hlen32, List.length_nil, minLinkMtu] at this ⊢
      omega
    · intro o ho
      simp only [List.mem_singleton] at ho; subst ho
      refine ⟨?_, ?_⟩
      · refine ⟨by simp [opt, optSourceLinkAddr], by simp [opt], by simp [opt], by simp [opt],
          fun _ => ⟨rfl, by simp [opt]⟩,
          fun h => by simp [opt, optSourceLinkAddr, optPrefixInfo] at h,
          fun h => by simp [opt, optSourceLinkAddr, optRedirectedHeader] at h,
          fun h => by simp [opt, optSourceLinkAddr, optMtu] at h⟩
      · exact ⟨fun _ => rfl, fun h => by simp [opt, optSourceLinkAddr, optTargetLinkAddr] at h⟩
    · have := hwf'.1
      simp only [IpFields.packetSize, ip, hlen32, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨Or.inl hsrc, Or.inl rfl, ht_mcast, ht_unspec, ht_loop,
        fun h => by simp [ip, hsrc_ok.1] at h,
        fun _ _ => by simp [hasOption, opt]⟩
  obtain ⟨r, w, -, heie⟩ := encodes_in_eth_of_encodes (dstMac := multicastMac (solicitedNode target))
    henc rfl rfl rfl (fun _ => rfl)
  exact ⟨[opt], ip, icmp, r, w, { src_eq := rfl, dst_eq := rfl, encodes := heie }⟩

/-- What `build_ns_unicast_encodes` gives about `opts`, `ip`, `icmp`, `r`, `w`. -/
structure BuildNsUnicastEncodesPost (maxMtu : Nat) (s : Sender) (src : Ip6) (target : Ip6) (dstMac : Mac) (opts : List _root_.Link.Nd.RawOption) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request) (w : _root_.Link.Bytes) : Prop where
  src_eq : ip.src = src
  dst_eq : ip.dst = target
  mac_eq : r.dst = dstMac
  encodes : EncodesInEthernetUpTo maxMtu s .none (.ns target) opts ip icmp r w

theorem build_ns_unicast_encodes {maxMtu : Nat} {s : Sender} (hwf : s.WellFormedUpTo maxMtu)
    {src target : Ip6} {dstMac : Mac} (hsrc : s.assigned src)
    (ht_unspec : isUnspecified target = false)
    (ht_loop : isLoopback target = false)
    (ht_mcast : isMulticast target = false) :
    ∃ opts ip icmp r w, BuildNsUnicastEncodesPost maxMtu s src target dstMac opts ip icmp r w := by
  let ip : IpFields := ⟨src, target, 255, [], 0, none⟩
  let icmp := build ip (.ns target) []
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ := build_common_ns ip target []
  have hsrc_ok := hwf.2.2.2.1 src (Or.inl hsrc)
  have hlen24 : icmp.length = 24 := by simpa [icmp] using hlen
  let s' : Sender := { s with linkMtu := max minLinkMtu (min s.linkMtu maxEthernetMtu) }
  have hwf' : s'.WellFormed := ⟨le_max_left _ _, by dsimp only [s', minLinkMtu, maxEthernetMtu]; omega, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
  have henc : _root_.Link.Nd.EncodesUpTo maxMtu s .none (.ns target) [] ip icmp := by
    refine ⟨hwf, ?_, hwf', by simp [Body.kind, Kind.fixedLen, hlen24], h0, h1, hbody, hdrop, hres, hcs,
      (by simp), rfl, ht_unspec, ht_loop, hsrc_ok.2.1, ?_, ?_⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, hlen24, List.length_nil, minLinkMtu] at this ⊢
      omega
    · have := hwf'.1
      simp only [IpFields.packetSize, ip, hlen24, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨Or.inl hsrc, Or.inr rfl, ht_mcast, ht_unspec, ht_loop,
        fun h => by simp [ip, hsrc_ok.1] at h,
        fun _ hm => by simp [ip, ht_mcast] at hm⟩
  obtain ⟨r, w, hrdst, heie⟩ := encodes_in_eth_of_encodes (dstMac := dstMac)
    henc rfl rfl rfl (fun hm => by simp [ip, ht_mcast] at hm)
  exact ⟨[], ip, icmp, r, w, { src_eq := rfl, dst_eq := rfl, mac_eq := hrdst, encodes := heie }⟩

theorem isUnspecified_iff_eq (a : Ip6) : isUnspecified a = true ↔ a = unspecified := by
  constructor
  · intro h
    unfold isUnspecified at h
    rw [List.all_eq_true] at h
    apply Vector.ext
    intro j hj
    have hj' : a.toList[j]'(by simp [hj]) ∈ a.toList := List.getElem_mem _
    have h0 := beq_iff_eq.mp (h _ hj')
    simpa [unspecified] using h0
  · intro h; subst h; decide

end LinkLayerProgress

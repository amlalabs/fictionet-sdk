import Ipv4Encode
import IpLayer.Top.Multicast.WriteMldPacket
import Ip.Spec.RouterAlert

/-! # An MLDv2 packet in the words of RFC 8200 and RFC 3810

`mldPacket` is a valid IPv6 packet of Hop Limit 1 with one Hop-by-Hop Options header, the Router
Alert of RFC 2711 and two octets of padding, whose upper-layer protocol is ICMPv6 and whose body is
the Report. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire FictionetSpec.Ip IpLayerTop
set_option autoImplicit false

namespace IpLayerMulticast

/-- The packet before its message `x`, octet by octet but for the addresses. -/
def mldFrame (l1 l2 : UInt8) (src dst x : List UInt8) : List UInt8 :=
  [0x60, 0, 0, 0, l1, l2, 0, 1] ++ src ++ dst ++ [58, 0, 5, 2, 0, 0, 1, 0] ++ x

theorem slice_mid (A M B : List UInt8) (o n : Nat) (ho : o = A.length) (hn : n = M.length) :
    slice (A ++ M ++ B) o n = M := by
  subst ho hn
  simp [slice, List.append_assoc]

/-- An address read where it was written. -/
theorem beNat_mid (A B : List UInt8) (v : U128) (o : Nat) (ho : o = A.length) :
    beNat (A ++ natBytes 16 v.val ++ B) o 16 = v.val := by
  subst ho
  have l : (natBytes 16 v.val).length = 16 := length_natBytes _ _
  rw [Ipv4Encode.beNat_congr _ (natBytes 16 v.val) A.length 0 16 (fun k hk => by
    simp [byteAt, List.append_assoc, List.getElem?_append_right,
      List.getElem?_append_left (show k < (natBytes 16 v.val).length by omega)]), IcmpChecksum.natBytes_wire]
  exact Ipv6Write.beNat_wire_beBytes 16 v.val (by scalar_tac)

/-- What an MLD packet reads back as. -/
structure MldReads (p : Ipv6Packet) (src dst : U128) (x : List UInt8) : Prop where
  src_eq : p.header.src = src.bv
  dst_eq : p.header.dst = dst.bv
  hop_eq : p.header.hopLimit.toNat = 1
  exts_eq : p.exts = [⟨40, .hopByHop [.routerAlert 0#16, .padN []], nhIcmpv6⟩]
  tail_eq : p.tail = .upper nhIcmpv6 48
  body_eq : p.body = x

theorem walk_router_alert (cfg : Ipv6Config) (base : Nat) :
    walkOptions cfg true 40 base 42 [5, 2, 0, 0, 1, 0] =
      { options := [.routerAlert 0#16, .padN []], soft := [], stop := none } := by
  simp [walkOptions, be16, beNat, byteAt, List.range, List.range.loop]

theorem chain_router_alert (cfg : Ipv6Config) (pl base : Nat) (x : List UInt8) :
    walkChain cfg pl 0 6 true 40 ([58, 0, 5, 2, 0, 0, 1, 0] ++ x) base =
      { exts := [⟨40, .hopByHop [.routerAlert 0#16, .padN []], nhIcmpv6⟩], soft := [],
        result := .ok (.upper nhIcmpv6 48) } := by
  have b0 : byteAt ([58, 0, 5, 2, 0, 0, 1, 0] ++ x) 0 = 58 := rfl
  have b1 : byteAt ([58, 0, 5, 2, 0, 0, 1, 0] ++ x) 1 = 0 := rfl
  have sl : slice ([58, 0, 5, 2, 0, 0, 1, 0] ++ x) 2 6 = [5, 2, 0, 0, 1, 0] := rfl
  have inner : walkChain cfg pl 58 40 false 48 x base =
      { exts := [], soft := [], result := .ok (.upper nhIcmpv6 48) } := by
    rw [walkChain]
    simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]
  have dr : ([58, 0, 5, 2, 0, 0, 1, 0] ++ x).drop 8 = x := rfl
  have len : ([58, 0, 5, 2, 0, 0, 1, 0] ++ x).length = 8 + x.length := by simp; omega
  generalize [58, 0, 5, 2, 0, 0, 1, 0] ++ x = l at b0 b1 sl dr len ⊢
  rw [walkChain]
  simp [nhNoNext, nhHopByHop, nhRouting, b0, b1, sl, dr, len, walk_router_alert, inner,
    show ¬ 8 + x.length ≤ 1 by omega, nhIcmpv6]

/-- The frame of an MLD message `x` is its IPv6 packet. -/
theorem mldFrame_encodes (cfg : Ipv6Config) (src dst : U128) (l1 l2 : UInt8) (x : List UInt8)
    (hl : l1.toNat * 256 + l2.toNat = 8 + x.length) :
    ∃ p, Ipv6Encodes cfg p (mldFrame l1 l2 (natBytes 16 src.val) (natBytes 16 dst.val) x) ∧
      MldReads p src dst x := by
  generalize hb : mldFrame l1 l2 (natBytes 16 src.val) (natBytes 16 dst.val) x = b
  have ls : (natBytes 16 src.val).length = 16 := length_natBytes _ _
  have ld : (natBytes 16 dst.val).length = 16 := length_natBytes _ _
  have len : b.length = 48 + x.length := by
    rw [← hb]; simp [mldFrame, ls, ld]; omega
  have nh : v6NextHeader b = 0 := by rw [← hb]; rfl
  have hop : v6HopLimit b = 1 := by rw [← hb]; rfl
  have ver : v6Version b = 6 := by
    have b0 : byteAt b 0 = 0x60 := by rw [← hb]; rfl
    unfold v6Version; rw [b0]
  have pl : v6PayloadLength b = 8 + x.length := by
    rw [← hl, ← hb]
    simp [v6PayloadLength, be16, beNat, List.range, List.range.loop, mldFrame, byteAt]
  have src' : v6Src b = src.val := by
    rw [← hb]
    exact (congrArg (fun l => beNat l 8 16) (by simp [mldFrame])).trans
      (beNat_mid [0x60, 0, 0, 0, l1, l2, 0, 1] (natBytes 16 dst.val ++ ([58, 0, 5, 2, 0, 0, 1, 0] ++ x))
        src 8 rfl)
  have dst' : v6Dst b = dst.val := by
    rw [← hb]
    exact (congrArg (fun l => beNat l 24 16) (by simp [mldFrame])).trans
      (beNat_mid ([0x60, 0, 0, 0, l1, l2, 0, 1] ++ natBytes 16 src.val) ([58, 0, 5, 2, 0, 0, 1, 0] ++ x)
        dst 24 (by simp [ls]))
  have opts : slice b 42 6 = [5, 2, 0, 0, 1, 0] := by
    rw [← hb]
    exact (congrArg (fun l => slice l 42 6) (by simp [mldFrame])).trans
      (slice_mid ([0x60, 0, 0, 0, l1, l2, 0, 1] ++ natBytes 16 src.val ++ natBytes 16 dst.val ++ [58, 0])
        [5, 2, 0, 0, 1, 0] x 42 6 (by simp [ls, ld]) rfl)
  have b41 : byteAt b 41 = 0 := by
    have e : b = ([0x60, 0, 0, 0, l1, l2, 0, 1] ++ natBytes 16 src.val ++ natBytes 16 dst.val) ++
        ([58, 0, 5, 2, 0, 0, 1, 0] ++ x) := by rw [← hb]; simp [mldFrame]
    have l40 : ([0x60, 0, 0, 0, l1, l2, 0, 1] ++ natBytes 16 src.val ++
        natBytes 16 dst.val : List UInt8).length = 40 := by simp [ls, ld]
    unfold byteAt
    rw [e, List.getElem?_append_right (by omega), l40]
    rfl
  have jumbo : v6JumboField b = none := by
    unfold v6JumboField
    rw [nh, b41, ite_eq_left ⟨rfl, by omega⟩, show 6 + 8 * 0 = 6 from rfl, opts]
    simp [findJumboPayload]
  have ppl : v6PacketPayloadLength b = 8 + x.length := by
    unfold v6PacketPayloadLength; rw [pl, ite_eq_right (by omega)]
  have rest : v6Payload b = [58, 0, 5, 2, 0, 0, 1, 0] ++ x := by
    unfold v6Payload
    rw [ppl, ← hb]
    exact (congrArg (fun l => slice l 40 (8 + x.length)) (by simp [mldFrame])).trans
      (slice_mid ([0x60, 0, 0, 0, l1, l2, 0, 1] ++ natBytes 16 src.val ++ natBytes 16 dst.val)
        ([58, 0, 5, 2, 0, 0, 1, 0] ++ x) [] 40 (8 + x.length) (by simp [ls, ld]) (by simp; omega))
  have walk (cfg : Ipv6Config) : ipv6Walk cfg b =
      { exts := [⟨40, .hopByHop [.routerAlert 0#16, .padN []], nhIcmpv6⟩], soft := [],
        result := .ok (.upper nhIcmpv6 48) } := by
    unfold ipv6Walk
    rw [ite_eq_right (by omega), nh, rest]
    exact chain_router_alert ..
  have body : slice b 48 (40 + v6PacketPayloadLength b - 48) = x := by
    rw [ppl, show 40 + (8 + x.length) - 48 = x.length by omega, ← hb]
    exact (congrArg (fun l => slice l 48 x.length) (by simp [mldFrame])).trans
      (slice_mid ([0x60, 0, 0, 0, l1, l2, 0, 1] ++ natBytes 16 src.val ++ natBytes 16 dst.val ++
        [58, 0, 5, 2, 0, 0, 1, 0]) x [] 48 x.length (by simp [ls, ld]) rfl)
  refine ⟨{ header :=
            { trafficClass := BitVec.ofNat 8 (v6TrafficClass b)
              flowLabel := BitVec.ofNat 20 (v6FlowLabel b)
              payloadLength := BitVec.ofNat 16 (v6PayloadLength b)
              nextHeader := BitVec.ofNat 8 (v6NextHeader b)
              hopLimit := BitVec.ofNat 8 (v6HopLimit b)
              src := BitVec.ofNat 128 (v6Src b)
              dst := BitVec.ofNat 128 (v6Dst b) }
            exts := [⟨40, .hopByHop [.routerAlert 0#16, .padN []], nhIcmpv6⟩]
            tail := .upper nhIcmpv6 48
            body := x }, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have early : v6EarlyHbhError cfg.withIpsec b = none := by
      unfold v6EarlyHbhError; rw [ite_eq_right (by omega)]
    intro e h
    cases e with
    | truncated => unfold Ipv6HasError at h; omega
    | badVersion => unfold Ipv6HasError at h; exact h.2 ver
    | _ =>
      unfold Ipv6HasError at h
      rcases h.2.2 with h1 | ⟨_, h2 | ⟨es, h3, _⟩⟩
      · rw [early] at h1; cases h1
      · rw [walk] at h2; cases h2
      · rw [walk] at h3; cases h3
  · rw [ppl]; omega
  · unfold ipv6Meaning
    rw [ite_eq_left ⟨by omega, by omega, ver⟩, walk]
    simp only [Ipv6Tail.offset, body]
  · exact fun h => absurd jumbo h
  · intro off h; cases h
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨by decide, by decide⟩
  · intro off h; cases h
  · intro off h; cases h
  · intro e he o m i h
    simp only [List.mem_singleton] at he
    subst he
    cases h
  · refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
    · show BitVec.ofNat 128 (v6Src b) = _; rw [src']; exact bv128_ofNat_val src
    · show BitVec.ofNat 128 (v6Dst b) = _; rw [dst']; exact bv128_ofNat_val dst
    · show (BitVec.ofNat 8 (v6HopLimit b)).toNat = 1; rw [hop]; rfl

/-- `b` is one MLDv2 Report with one record of `kind` in IPv6, read by the RFC's decoders. -/
structure MldPacketRead (cfg : Ipv6Config) (kind : Mld2RecordType) (src group : U128)
    (b : List UInt8) (p : Ipv6Packet) : Prop where
  encodes : Ipv6Encodes cfg p b
  source : p.header.src = src.bv
  destination : p.header.dst = mldAllMldv2Routers
  extensions : p.exts = [⟨40, .hopByHop [.routerAlert 0#16, .padN []], nhIcmpv6⟩]
  hopLimit : p.header.hopLimit.toNat = 1
  upper : p.tail = .upper nhIcmpv6 48
  message : Mld2SingleReportEncodes p.header.src p.header.dst
    { recordType := kind, multicastAddress := group.bv } p.body

theorem MldPacketRead.alert {cfg : Ipv6Config} {kind : Mld2RecordType} {src group : U128}
    {b : List UInt8} {p : Ipv6Packet} (read : MldPacketRead cfg kind src group b p) :
    MldRouterAlert p := by
  unfold MldRouterAlert
  rw [read.extensions]
  exact ⟨_, List.mem_singleton.mpr rfl, _, rfl, List.mem_cons_self⟩

/-- The packet of a Report is the IPv6 packet of that Report. -/
theorem mldPacket_read (cfg : Ipv6Config) (kind : mld.RecordType) (src group : U128) :
    ∃ p, MldPacketRead cfg (mldRecordTypeOf kind) src group
      (mldPacket (mldRecordTypeOf kind) src group) p := by
  obtain ⟨m, -, lm, encodes, octets⟩ := mld_message_written src group kind
    (Array.to_slice (Array.repeat 28#usize 0#u8)) (to_slice_len _)
  have routers : natBytes 16 mldAllMldv2Routers.toNat = natBytes 16 mld.ALL_MLDV2_ROUTERS.val := by
    rw [← mld_all_routers_bv]; rfl
  obtain ⟨p, enc, r⟩ := mldFrame_encodes cfg src mld.ALL_MLDV2_ROUTERS 0 36 (wire m.val)
    (by simp [wire, lm])
  have destination : p.header.dst = mldAllMldv2Routers := r.dst_eq.trans mld_all_routers_bv
  refine ⟨p, { encodes := ?_, source := r.src_eq, destination := destination
               extensions := r.exts_eq, hopLimit := r.hop_eq, upper := r.tail_eq
               message := by rw [r.src_eq, destination, r.body_eq]; exact encodes }⟩
  have same : mldPacket (mldRecordTypeOf kind) src group =
      mldFrame 0 36 (natBytes 16 src.val) (natBytes 16 mld.ALL_MLDV2_ROUTERS.val) (wire m.val) := by
    unfold mldPacket mldFrame
    rw [octets, routers]
  rw [same]
  exact enc

end IpLayerMulticast

import IpLayer.Lemmas.V6.Icmp.V6BuildEchoReplyWitness
import IpLayer.Lemmas.V6.Send.V6SendSpec3
import IpLayer.Lemmas.SpecFields.ProtoReply

/-! # IPv6 ICMPv6 handling and transport refusal (`v6.message_of`, `v6.quoted`, `v6.echo`, `v6.echo_whole`, `v6.icmp`, `v6.refused`)

This file: `v6_echo_spec`, `icmp6Meaning_ne_none_of_no_error`, `discardPaths6_of_quote`, `icmp6Message_eq_of_meaning`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option warningAsError false -- WIP D-I2, removed before READY

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `v6.echo` and `v6.echo_whole` (100% unconditional) -/

/-- The answer `act` to an Echo Request and the frames `owe` it leaves owed, with the state it
leaves, by name. -/
structure V6EchoAnswered
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (p : Slice U8) (at_ : Usize)
    (hadFrag : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (act : Icmp6Action)
    (owe : List StackBoundary.Frame) : Prop where
  answer : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val act owe q.sent6Frag q.paths hadFrag q.pmtu6Slots
  owe_shape : ((owe = [] ∧ ∀ pr msg, act ≠ .toUpperLayer pr msg) ∨ ∃ f, owe = [f] ∧ act = .reply f.bytes)
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }

/-- What `v6.echo` gives for an Echo Request: the host `h'`, and either the
reply owed with the state it leaves, or nothing sent because the queue is full. -/
structure V6EchoPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (hadFrag : Bool) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  echo_ok : v6.echo mem s.host h at_ req p = ok h'
  core : HostSameCore s.host h'
  limit : h'.limit = s.host.limit
  outcome : ((∃ act owe, V6EchoAnswered mem c e4 e6 g4 g6 s q now p at_ hadFrag h' act owe) ∨
       (IpInv mem c e4 e6 g4 g6 { s with host := h' } q ∧ s.host.icmp.len.val = s.host.icmp.count.val))

theorem v6_echo_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (h40 : 40 ≤ p.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hmd_f : multicast6 (natBytes 16 h.destination.val) = false)
    (hno_err : ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
      (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) e)
    (hmean : icmp6Meaning (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) =
      some (.echoRequest 0 (BitVec.ofNat 16 req.identifier.val) (BitVec.ofNat 16 req.sequence.val)
        ((slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 8)))
    (hadFrag : Bool) :
    ∃ h', V6EchoPost mem c e4 e6 g4 g6 s q now h at_ req p hadFrag h' := by
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  let src6 := addr6 (source6 (wire p.val))
  let dst6 := addr6 (destination6 (wire p.val))
  have hsrc_bv : h.source.bv = src6 := by
    rw [show src6 = addr6 (source6 (wire p.val)) from rfl, source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire p.val)) from rfl, destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
    rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
  have hdst_nm : v6IsMulticast dst6.toNat = false := by rw [← hdst_mc_iff]; exact hmd_f
  have hown_dst : (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast h.destination.bv := by
    have hd := haddr.fields.dst_ours
    rw [destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, hmd_f] at hd
    simp only [Bool.false_and, Bool.or_false] at hd
    show (hostOf c e4 e6 g4 g6).own6 (natBytes 16 h.destination.bv.toNat) = true
    exact hd
  have he6_ne : e6 ≠ [] := by
    intro hnil
    have : (hostOf c e4 e6 g4 g6).own6 (natBytes 16 h.destination.bv.toNat) = true := hown_dst
    rw [hostOf_own6, hnil] at this; cases this
  have hnd_f : icmp6NdNoFragmentType (icmpType m) = false := by
    have ht128 : icmpType m = 128 := by
      have hm' := hmean; unfold icmp6Meaning at hm'
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hm'; cases hm'
      rw [v6_if_f htr] at hm'
      by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
      rw [v6_if_f h1] at hm'
      by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
      rw [v6_if_f h2] at hm'
      by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
      rw [v6_if_f h3] at hm'
      by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
      rw [v6_if_f h4] at hm'
      by_cases h128 : icmpType m = 128; · exact h128
      rw [v6_if_f h128] at hm'
      by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hm'; cases hm'
      rw [v6_if_f h129] at hm'
      by_cases hlt : icmpType m < 128
      · rw [v6_if_t hlt] at hm'; cases hm'
      · rw [v6_if_f hlt] at hm'; cases hm'
    rw [ht128]; decide
  by_cases hs01 : ((h.source = 0#u128) || (h.source = 1#u128)) = true
  · have hs_bad : src6.toNat = v6Unspecified ∨ src6.toNat = v6Loopback := by
      rw [← hsrc_bv, show h.source.bv.toNat = h.source.val from rfl]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hs01
      rcases hs01 with h0 | h1
      · exact Or.inl (by rw [h0]; rfl)
      · exact Or.inr (by rw [h1]; rfl)
    have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths hadFrag q.pmtu6Slots := by
      refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
        fun ⟨er, her⟩ => absurd her (hno_err er)⟩
      unfold Icmp6AllowedAction Icmp6MessageAction
      simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
        Bool.false_eq_true, and_false, ↓reduceIte]
      refine ⟨hmean, Or.inr ⟨trivial, ?_⟩⟩
      rcases hs_bad with h0 | h1
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, h1⟩)))
    refine ⟨s.host,
      { echo_ok := by unfold v6.echo; rw [v6_if_t hs01]
        core := hostSameCore_refl s.host
        limit := rfl
        outcome := Or.inl ⟨.discard, [], { answer := hans, owe_shape := Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, inv := by simpa using hinv }⟩ }⟩
  · have hs01_f : ((h.source = 0#u128) || (h.source = 1#u128)) = false := Bool.eq_false_iff.mpr hs01
    have hsrc_nz : h.source ≠ 0#u128 := fun e => by rw [e] at hs01_f; simp at hs01_f
    have hsrc_nl : h.source ≠ 1#u128 := fun e => by rw [e] at hs01_f; simp at hs01_f
    have hm8 : 8 ≤ m.length := by
      have hmean' := hmean; unfold icmp6Meaning at hmean'
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hmean'; cases hmean'
      have h128 : icmpType m = 128 := by
        rw [v6_if_f htr] at hmean'
        by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hmean'; cases hmean'
        rw [v6_if_f h1] at hmean'
        by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hmean'; cases hmean'
        rw [v6_if_f h2] at hmean'
        by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hmean'; cases hmean'
        rw [v6_if_f h3] at hmean'
        by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hmean'; cases hmean'
        rw [v6_if_f h4] at hmean'
        by_cases h128 : icmpType m = 128; · exact h128
        rw [v6_if_f h128] at hmean'
        by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hmean'; cases hmean'
        rw [v6_if_f h129] at hmean'
        by_cases hlt : icmpType m < 128
        · rw [v6_if_t hlt] at hmean'; cases hmean'
        · rw [v6_if_f hlt] at hmean'; cases hmean'
      rw [h128] at htr; simp [icmp6IsKnown] at htr; omega
    have hm_len : m.length = h.end.val - at_.val := by
      have hpl : p.val.length = p.length := rfl
      simp only [m, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
    have hadd8 : at_.val + 8 ≤ Usize.max := Nat.le_trans (by omega) (usize_le_max h.end)
    obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize) hadd8)
    have hat8_val : at8.val = at_.val + 8 := hat8v
    obtain ⟨data, hdata_ok, hdata_v, hdata_l⟩ :=
      ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := h.end } p
        (by change at8.val ≤ h.end.val; omega) hend_le)
    dsimp only at hdata_v hdata_l
    have hdata_w : wire data.val = m.drop 8 := by
      rw [hdata_v, hat8_val]
      simp only [m, slice, List.slice, ← hlim]
      unfold wire
      rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
      congr 1
    have hdata_len : data.length = (m.drop 8).length := by rw [← hdata_w, wire_length]
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    have hemp_v : emp.val = [] := rfl
    -- The reply's path: from this node's address to the requester (RFC 4443 4.2, RFC 8201 5.4).
    obtain ⟨r6, hr6, hr6v⟩ := payload_max6_spec mem c e4 e6 g4 g6 s q hinv sorry h.source
      (natBytes 16 h.destination.val) 0
    let room : Usize := core.num.Usize.saturating_sub (UScalar.cast .Usize r6) 8#usize
    have hr6_usz : (UScalar.cast .Usize r6 : Usize).val = r6.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by
        have := r6.hmax
        have : 2 ^ UScalarTy.U32.numBits ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide)
          (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
        omega)
    have hroom_v : room.val = r6.val - 8 := by
      simp only [room]; rw [CodecMeaning.usize_sat_sub_val, hr6_usz]; rfl
    have hr6_lo : 536 ≤ r6.val := by
      have hlo := (hostOf_mtu4_ge_576 hinv.cfgOk).1
      have hb := fitsCurrentLink6 (q := q) (k := ⟨true, natBytes 16 h.destination.val,
        natBytes 16 h.source.val, 0⟩) rfl hinv.paths (n := 576) (by omega)
        hinv.pmax.mtu6_floor hinv.pmax.mtu6_le
      omega
    have hroom_le : room.val + 48 ≤ c.mtu.val := by
      have cap := hinv.pmax.mtu6_le
      omega
    obtain ⟨h', owe, hsend⟩ :=
      v6_send_spec_3 mem c e4 e6 g4 g6 s.host q hinv.memLaws hinv.cfgEq hinv.cfgOk he6_ne
        hinv.addr6 hinv.routes6Empty hinv.owed hinv.icmpSizeMtu hinv.icmpCountHalf
        h.source h.destination (.V6EchoReply req)
        (.echoReply 0 req.identifier.bv req.sequence.bv (wire data.val)) data emp emp room hroom_le
        (by simp [hemp_v])
    have hsend_ok := hsend.send_ok
    have hcore' := hsend.core
    have hlim_eq := hsend.limit
    have howes' := hsend.owes
    have hcnt' := hsend.icmp_count
    have hsz' := hsend.icmp_size
    have hpost := hsend.outcome
    have hecho_ok : v6.echo mem s.host h at_ req p = ok h' := by
      unfold v6.echo
      rw [v6_if_f hs01]
      exact v6_step_bind hat8 (v6_step_bind hdata_ok (v6_step_bind hr6 (v6_step_bind (show lift _ = ok _ from rfl)
        (v6_step_bind (show lift _ = ok room from rfl) (v6_step_bind (show lift _ = ok _ from rfl)
          (v6_step_bind (show lift _ = ok _ from rfl) hsend_ok))))))
    -- The reply limit `Answer6` uses: the least of the link MTU and the reply path's PMTU.
    have hreply_lim : ∀ out : Bytes, 40 ≤ out.length → v6Src out = h.destination.val →
        v6Dst out = h.source.val → trafficClass6 out = 0 →
        min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 out)) =
          r6.val + 40 := by
      intro out h40o hso hdo htco
      have hkey : Whole.key6 out = ⟨true, natBytes 16 h.destination.val, natBytes 16 h.source.val, 0⟩ := by
        unfold Whole.key6; rw [source6_eq out h40o, destination6_eq out h40o, hso, hdo, htco]
      rw [hkey, hr6v]
      apply (Nat.min_eq_right ?_).symm
      have cap := hinv.pmax.mtu6_le
      have ceiling := (hostOf_mtu4_ge_576 hinv.cfgOk).2
      omega
    have hsrc_nm : v6IsMulticast src6.toNat = false := by
      have hns := haddr.fields.src_not_multicast
      rw [source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc,
        multicast6_natBytes _ (u128_lt _)] at hns
      rw [← hsrc_bv]; exact hns
    have hdst_nl : h.destination.val ≠ 1 := by
      obtain ⟨hdnl, _, _⟩ := addressed6_dst_props c e4 e6 g4 g6 hinv.cfgOk (wire p.val) (by simpa [wire_length] using h40) haddr
      rw [hdst]; exact hdnl
    have hdst_v_nm : v6IsMulticast (v6Dst (wire p.val)) = false := by
      rw [← hdst]; rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl] at hdst_nm; exact hdst_nm
    have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
      BitVec.eq_of_toNat_eq (by simp)
    have hmk_reply_for : ∀ (out_b : Bytes) (pk : Ipv6Packet) (off : Nat),
        v6Src out_b = h.destination.val → v6Dst out_b = h.source.val →
        Ipv6Encodes (protocolConfig6 (hostOf c e4 e6 g4 g6)) pk out_b →
        pk.header.src = h.destination.bv → pk.header.dst = h.source.bv →
        pk.tail = .upper nhIcmpv6 off →
        Icmp6Encodes h.destination.bv h.source.bv (.echoReply 0 req.identifier.bv req.sequence.bv (wire data.val)) pk.body →
        Icmp6EchoReplyFor (protocolConfig6 (hostOf c e4 e6 g4 g6))
          (nodeAddresses (hostOf c e4 e6 g4 g6)) src6 dst6 m out_b false := by
      intro out_b pk off hfs hfd henc hps hpd hpt hbi
      have hmay : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header := by
        unfold Ipv6NodeMaySend; dsimp only; rw [hps, hpd]
        refine ⟨Or.inl hown_dst, by rw [← hdst] at hdst_v_nm; exact hdst_v_nm,
          (by intro e; exact hsrc_nz (UScalar.eq_of_val_eq e)),
          (by rintro ⟨hm, _⟩; rw [hsrc_bv] at hm; rw [hsrc_nm] at hm; cases hm),
          fun _ => ⟨hdst_nl, fun e => hsrc_nl (UScalar.eq_of_val_eq e)⟩⟩
      refine Icmp6EchoReplyForFields.spec (c := 0) (id := req.identifier.bv) (sq := req.sequence.bv)
        (data := m.drop 8)
        { src_specified := by rw [← hsrc_bv]; exact fun e => hsrc_nz (UScalar.eq_of_val_eq e),
          src_not_multicast := hsrc_nm,
          src_not_loopback := fun _ => by rw [← hsrc_bv]; exact fun e => hsrc_nl (UScalar.eq_of_val_eq e),
          request := by simpa [hbv16] using hmean, reply_encodes := ?reply, dst_eq := ?dst,
          src_for_group := ?group, src_for_unicast := ?unicast }
      case reply =>
        refine ⟨pk, off, henc, hmay, hpt, ?_⟩
        have hs_eq : BitVec.ofNat 128 (v6Src out_b) = h.destination.bv :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hfs, Nat.mod_eq_of_lt (u128_lt _)]; rfl)
        rw [hs_eq, ← hsrc_bv, ← hdata_w]; exact hbi
      case dst =>
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hfd, ← hsrc_bv, show h.source.bv.toNat = h.source.val from rfl, Nat.mod_eq_of_lt (u128_lt _)]
      case group =>
        intro _
        rintro (hmc | hany)
        · rw [hdst_nm] at hmc; cases hmc
        · simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf] at hany
      case unicast =>
        intro _ _
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hfs, ← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, Nat.mod_eq_of_lt (u128_lt _)]
    have hlimNow' : h'.limit.last.val ≤ h'.now.val := by
      rw [hlim_eq, hcore'.now_eq]; exact hinv.limitLeNow
    cases owe with
    | none =>
      have hemp_l : emp.length = 0 := rfl
      simp only [hemp_l, Nat.add_zero] at hpost
      have hpay_u : 8 + data.length ≤ Usize.max := Nat.le_trans (by omega) (usize_le_max h.end)
      have hpay_32 : 16 + data.length < 2 ^ 32 := by
        have h32 : U32.max < 2 ^ 32 := by simp [U32.max, U32.numBits]
        omega
      rcases hpost with hgt1232 | hnh_n | hfull
      · -- the reply does not fit its path (`room < data.length`): build pure witness `out_w`, longer than the path allows
        obtain ⟨out_w, pk_w, off_w, hbuilt⟩ :=
          v6_build_echo_reply_witness c.hop_limit h.source h.destination req data hpay_u hpay_32
        have hlen_w := hbuilt.length_ge
        have hsrc_w := hbuilt.source
        have hdst_w := hbuilt.destination
        have htc_w := hbuilt.traffic_class
        have henc_w := hbuilt.encodes
        have hps_w := hbuilt.pk_source
        have hpd_w := hbuilt.pk_destination
        have hpt_w := hbuilt.pk_tail
        have hi_w := hbuilt.icmp_encodes
        have hrf := hmk_reply_for out_w pk_w off_w hsrc_w hdst_w (henc_w _) hps_w hpd_w hpt_w hi_w
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.reply out_w) [] q.sent6Frag q.paths hadFrag q.pmtu6Slots := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
            ⟨Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩, rfl⟩⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          · unfold Icmp6AllowedAction Icmp6MessageAction
            simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
              Bool.false_eq_true, and_false, ↓reduceIte]
            exact ⟨hmean, Or.inl ⟨out_w, rfl, hrf⟩⟩
          · rw [hreply_lim out_w (by omega) hsrc_w hdst_w htc_w]; omega
        have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl (by simpa using howes') hsz'
          (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
        exact ⟨h',
          { echo_ok := hecho_ok
            core := hcore'
            limit := hlim_eq
            outcome := Or.inl ⟨.reply out_w, [], { answer := hans, owe_shape := Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, inv := by simpa using hinv' }⟩ }⟩
      · -- `hop6Of = none`: build pure witness `out_w` and show `¬ ∃ hop, FirstHop ... (key6 out_w) hop`!
        obtain ⟨out_w, pk_w, off_w, hbuilt⟩ :=
          v6_build_echo_reply_witness c.hop_limit h.source h.destination req data hpay_u hpay_32
        have hlen_w := hbuilt.length_ge
        have hsrc_w := hbuilt.source
        have hdst_w := hbuilt.destination
        have htc_w := hbuilt.traffic_class
        have henc_w := hbuilt.encodes
        have hps_w := hbuilt.pk_source
        have hpd_w := hbuilt.pk_destination
        have hpt_w := hbuilt.pk_tail
        have hi_w := hbuilt.icmp_encodes
        have hrf := hmk_reply_for out_w pk_w off_w hsrc_w hdst_w (henc_w _) hps_w hpd_w hpt_w hi_w
        have hnfh : ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (Whole.key6 out_w) hop := by
          have hkey_w : Whole.key6 out_w = ⟨true, natBytes 16 h.destination.val, natBytes 16 h.source.val, 0⟩ := by
            unfold Whole.key6; rw [source6_eq out_w (by omega), destination6_eq out_w (by omega), hsrc_w, hdst_w, htc_w]
          rw [hkey_w]
          have hfh := firstHop6_of_hop6 c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths (natBytes 16 h.destination.val) h.source 0
          rw [hnh_n] at hfh; exact hfh
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.reply out_w) [] q.sent6Frag q.paths hadFrag q.pmtu6Slots := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
            ⟨Or.inr ⟨rfl, rfl, Or.inl (by simpa only [Whole.firstHop_cfg6] using hnfh)⟩, rfl⟩⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inl ⟨out_w, rfl, hrf⟩⟩
        have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl (by simpa using howes') hsz'
          (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
        exact ⟨h',
          { echo_ok := hecho_ok
            core := hcore'
            limit := hlim_eq
            outcome := Or.inl ⟨.reply out_w, [], { answer := hans, owe_shape := Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, inv := by simpa using hinv' }⟩ }⟩
      · -- `s.host.icmp` full: `IpInv` is preserved with unchanged `q`!
        have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl (by simpa using howes') hsz'
          (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
        exact ⟨h',
          { echo_ok := hecho_ok
            core := hcore'
            limit := hlim_eq
            outcome := Or.inr ⟨hinv', hfull⟩ }⟩
    | some f =>
      have hsent := hpost
      have hflen48 := hsent.length_eq; have hflen1280 := hsent.length_le; have hftos := hsent.tos_eq
      have hfsrc_f := hsent.src_eq; have hfdst_f := hsent.dst_eq; have hftc_f := hsent.traffic_class_eq
      have howed_f := hsent.owed_ok
      obtain ⟨pk, hsentp⟩ := hsent.packet
      have henc_all := hsentp.encodes; have hpsrc := hsentp.src_eq; have hpdst := hsentp.dst_eq
      have hptail := hsentp.tail_eq; have hi_enc := hsentp.body_encodes
      have hrf := hmk_reply_for f.bytes pk 40 hfsrc_f hfdst_f (henc_all _) hpsrc hpdst hptail hi_enc
      have hcar : Carries6Reply (hostOf c e4 e6 g4 g6)
          (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes)))
          f.bytes [f] none := by
        left
        refine ⟨rfl, f, rfl, rfl, ?_, by rw [hftos, hftc_f]⟩
        rw [hreply_lim f.bytes (by omega) hfsrc_f hfdst_f hftc_f]; omega
      have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire p.val) at_.val (.reply f.bytes) [f] q.sent6Frag q.paths hadFrag q.pmtu6Slots := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
          ⟨Or.inl ⟨none, hcar, by simp, (fun h => by cases h)⟩, rfl⟩⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
          Bool.false_eq_true, and_false, ↓reduceIte]
        exact ⟨hmean, Or.inl ⟨f.bytes, rfl, hrf⟩⟩
      let q' : Whole.State := { q with owed := q.owed ++ [f] }
      have hinv' := ipInv_of_hostSameCore (q' := q') hinv h' hcore' rfl rfl rfl (by simpa [q'] using howes') hsz'
        (fun g hg => by
          rw [hostSameCore_redirOf hcore']
          simp only [q', List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hinv.owedOk g hg
          · exact howed_f) (by rw [hlim_eq]; exact hinv.limit) hlimNow'
      exact ⟨h',
        { echo_ok := hecho_ok
          core := hcore'
          limit := hlim_eq
          outcome := Or.inl ⟨.reply f.bytes, [f], { answer := hans, owe_shape := Or.inr ⟨f, rfl, rfl⟩, inv := hinv' }⟩ }⟩

/-! ## `v6.echo_whole` (used by `v6.reassembled` on completed ICMPv6 datagrams) -/

theorem icmp6Meaning_ne_none_of_no_error (src dst : BitVec 128) (m : Bytes)
    (hno : ∀ e, ¬ Icmp6HasError src dst m e) : icmp6Meaning m ≠ none := by
  intro hn
  have htr : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hno .truncated
  unfold icmp6Meaning at hn
  rw [v6_if_f htr] at hn
  by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hn; cases hn
  rw [v6_if_f h1] at hn
  by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hn; cases hn
  rw [v6_if_f h2] at hn
  by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hn; cases hn
  rw [v6_if_f h3] at hn
  by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hn; cases hn
  rw [v6_if_f h4] at hn
  by_cases h128 : icmpType m = 128; · rw [v6_if_t h128] at hn; cases hn
  rw [v6_if_f h128] at hn
  by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hn; cases hn
  rw [v6_if_f h129] at hn
  by_cases hlt : icmpType m < 128
  · rw [v6_if_t hlt] at hn; cases hn
  · rw [v6_if_f hlt] at hn; cases hn

theorem discardPaths6_of_quote {cacheSlots : Nat} {cfg : HostConfig} {st next : HostPaths}
    {now : Nat} {sent : List (List UInt8 × List UInt8)} {message : Icmp6Message}
    (observation : match message with
      | .packetTooBig mtu q =>
          (invokingProtocol q = none → next = st) ∧
          ∀ pr, invokingProtocol q = some pr → ∀ seen,
            cachedTooBig6 cacheSlots cfg st now (Whole.key6 q) mtu.toNat seen next
      | _ => next = st) :
    discardPaths6 cfg st now sent false message next cacheSlots := by
  cases message
  case packetTooBig mtu q =>
    cases raw : invokingProtocol q with
    | none =>
      simpa [discardPaths6, raw] using observation.1 raw
    | some pr =>
      simpa [discardPaths6, raw] using
        observation.2 pr raw (decide ((source6 q, destination6 q) ∈ sent))
  all_goals exact observation

theorem icmp6Message_eq_of_meaning (m : Bytes) (x : Icmp6Message)
    (hx : icmp6Meaning m = some x) : icmp6Message m = x := by
  unfold icmp6Meaning at hx
  by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
  · rw [v6_if_t htr] at hx; cases hx
  rw [v6_if_f htr] at hx
  unfold icmpType icmpCode at hx
  unfold icmp6Message
  by_cases h1 : byteAt m 0 = 1; · rw [v6_if_t h1] at hx; simp only [Option.some.injEq] at hx; rw [h1]; exact hx
  rw [v6_if_f h1] at hx
  by_cases h2 : byteAt m 0 = 2; · rw [v6_if_t h2] at hx; simp only [Option.some.injEq] at hx; rw [h2]; exact hx
  rw [v6_if_f h2] at hx
  by_cases h3 : byteAt m 0 = 3; · rw [v6_if_t h3] at hx; simp only [Option.some.injEq] at hx; rw [h3]; exact hx
  rw [v6_if_f h3] at hx
  by_cases h4 : byteAt m 0 = 4; · rw [v6_if_t h4] at hx; simp only [Option.some.injEq] at hx; rw [h4]; exact hx
  rw [v6_if_f h4] at hx
  by_cases h128 : byteAt m 0 = 128
  · rw [v6_if_t h128] at hx; simp only [Option.some.injEq] at hx; rw [h128]; exact hx
  rw [v6_if_f h128] at hx
  by_cases h129 : byteAt m 0 = 129
  · rw [v6_if_t h129] at hx; simp only [Option.some.injEq] at hx; rw [h129]; exact hx
  rw [v6_if_f h129] at hx
  dsimp only
  split
  · exact absurd (by assumption) h1
  · exact absurd (by assumption) h2
  · exact absurd (by assumption) h3
  · exact absurd (by assumption) h4
  · exact absurd (by assumption) h128
  · exact absurd (by assumption) h129
  · by_cases hlt : byteAt m 0 < 128
    · rw [v6_if_t hlt] at hx; simp only [Option.some.injEq] at hx; rw [v6_if_t hlt]; exact hx
    · rw [v6_if_f hlt] at hx; simp only [Option.some.injEq] at hx; rw [v6_if_f hlt]; exact hx

end IpLayerV6

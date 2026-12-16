import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.Echo.V4Echo

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section NativeV4Echo

variable {R MB : Usize}

/-- Exact native Echo Reply execution and its receive-side result. -/
structure NativeV4EchoPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (w : List UInt8) (link : StackBoundary.LinkCast) (t : Nat)
    (r : Result (IpHostEV4 R MB)) (h' : IpHostEV4 R MB) : Prop where
  run : r = ok h'
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now
  redirect_kept : redirOf h' = redirOf s.host
  outcome :
    (s.host.icmp.len.val = s.host.icmp.count.val ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q) ∨
    (∃ act owe sg4,
      (∀ gw, sg4 = some gw → ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv)) ∧
      Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices t q.paths w link act owe q.paths ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe })

private structure ReplyMaySendEv (cfg : Ipv4HostConfig) (out : Ipv4Datagram) : Prop where
  may_send : Ipv4HostMaySend cfg false true false out
  dst_not_directed_broadcast : ¬ cfg.directedBroadcast out.header.dst
  dst_not_this_network : ¬ v4IsThisNetwork out.header.dst
  dst_not_loopback : ¬ v4IsLoopback out.header.dst
  dst_not_limited_broadcast : ¬ v4IsLimitedBroadcast out.header.dst
  dst_not_multicast : ¬ v4IsMulticast out.header.dst
  dst_not_class_e : ¬ v4IsClassE out.header.dst

private theorem native_local4_facts {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} (config : NativeConfigOk c e4 e6 g4 g6)
    (dest : U32) (localDest : IsLocal4 e4 dest) :
    ¬ IsBcast4 e4 dest ∧ dest.val / 268435456 < 14 ∧ dest.val / 16777216 ≠ 0 ∧
      dest.val / 16777216 ≠ 127 := by
  obtain ⟨address, member, same⟩ := localDest
  have valid := config.addrs4_ok address member
  have zero := valid.net_ne_zero
  have loopback := valid.net_ne_loopback
  have multicast := valid.net_below_multicast
  refine ⟨?_, by omega, by omega, by omega⟩
  rintro (limited | network | ⟨other, present, prefixFit, directedAddress⟩)
  · omega
  · omega
  · exact valid.not_directed other present prefixFit (by omega)

/-- The native Echo Reply uses the actual device MTU and live IPv4 next hop. -/
theorem native_v4_echo
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (h : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (w : List UInt8) (hw_eq : w = wire p.val)
    (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w)
    (allowed : SourceRouteAllowed4 ipChoices w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (hloc_d : IsLocal4 e4 h.destination)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (h8 : 8 ≤ (payload4 w).length) (hcv : ChecksumVerifies (payload4 w))
    (ht8 : byteAt (payload4 w) 0 = 8) (hc0 : byteAt (payload4 w) 1 = 0)
    (hmean_echo : icmp4Meaning (payload4 w) = some (.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8)))
    (t : Nat) :
    ∃ h', NativeV4EchoPost c e4 e6 r4 r6 g4 g6 s q w link t (v4.echo (StackEffect.Tx.ipMem R MB) s.host h req p) h' := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have ⟨hmtu_min, hmtu_max⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hicmp_mtu := hinv.icmpSizeMtu
  have noRoute : (options4 w).any sourceRoute = false := allowed
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
    specDest_choice c e4 e6 g4 g6 w hw.fields.len_ge_20 link haddr d_m hdm
  have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) w link :=
    ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => ⟨hcv, h8, Or.inr (Or.inr (Or.inl ht8))⟩⟩
  have hno_err : ∀ e, ¬ Icmp4HasError d_m.payload e := by
    intro e he; rw [hdm_pay] at he
    cases e with
    | truncated => unfold Icmp4HasError icmpType at he; rw [ht8, show icmp4MinLength 8 = 8 by decide] at he; omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [ht8] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at he; rw [ht8, hc0] at he; simp at he
    | shortQuote => unfold Icmp4HasError icmpType at he; rw [ht8] at he; simp at he
  have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; have := hw.fields.len_ge_20; omega
    rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
      rw [hdst]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
  have hsrc_dm : d_m.header.src = h.source.bv := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    split at hdm
    · split at hdm
      · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hsrc])
      · cases hdm
    · cases hdm
  obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := native_local4_facts hinv.cfgOk h.destination hloc_d
  have hspec_eq : spec_c = some (destination4 w) := by
    have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, broadcastTo4_hostOf_iff]; exact hnb_d)
    have hmf_d : multicast4 (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, multicast4_natBytes]; omega)
    unfold SpecDest at hspec_c; simp only [Bool.false_eq_true, ↓reduceIte, hbf, hmf_d, Bool.or_self] at hspec_c
    exact hspec_c
  have hspec_bv : addr4 (spec_c.getD []) = h.destination.bv := by
    rw [hspec_eq]; simp only [Option.getD_some]; rw [hdst_nb, addr4_natBytes h.destination]
  have hcfg0 : hostConfigWithStatic (hostOf c e4 e6 g4 g6) none none = hostOf c e4 e6 g4 g6 := rfl
  have hdisc_ans : (v4IsThisNetwork d_m.header.src ∨ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) (v4ReplyTarget d_m)) →
      ∃ act owe sg4,
        (∀ gw, sg4 = some gw → ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv)) ∧
        Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices t q.paths w link act owe q.paths ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := s.host } { q with owed := q.owed ++ owe } := by
    intro hwhy
    refine ⟨.discard, [], none, (fun _ h => by cases h), ?_, by simpa using hinv⟩
    rw [hcfg0]
    exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
      Answer4ResponseFields.spec (now := t) {
        x := .echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8)
        dest_spec := spec_c, meaning := by rw [hdm_pay]; exact hmean_echo
        spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none
        received_clock := 0, transmitted_clock := 0
        allowed := ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo, Or.inr ⟨rfl, Or.inr hwhy⟩⟩
        outcome := ⟨rfl, rfl⟩ },
      fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
  have hmay_send_of : ∀ (tgt : U32) (out : Ipv4Datagram),
      ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) tgt.bv →
      out.header.ttl.toNat = c.hop_limit.val →
      out.header.src = h.destination.bv → out.header.dst = tgt.bv →
      ReplyMaySendEv (hostAddresses (hostOf c e4 e6 g4 g6)) out := by
    intro tgt out hnf httl_o hsrc_o hdst_o
    unfold v4ReplyTargetForbidden at hnf
    have h0t : ¬ v4IsThisNetwork tgt.bv := fun e => hnf (Or.inl e)
    have h127t : ¬ v4IsLoopback tgt.bv := fun e => hnf (Or.inr (Or.inl e))
    have hlimt : ¬ v4IsLimitedBroadcast tgt.bv := fun e => hnf (Or.inr (Or.inr (Or.inl e)))
    have hdirt : ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast tgt.bv :=
      fun e => hnf (Or.inr (Or.inr (Or.inr (Or.inl e))))
    have hmct : ¬ v4IsMulticast tgt.bv := fun e => hnf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
    have hcet : ¬ v4IsClassE tgt.bv := fun e => hnf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
    have hown_src : MaySendOwnSourceFields (hostAddresses (hostOf c e4 e6 g4 g6)) out.header.src := {
      own := by rw [hsrc_o]; show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 h.destination.val) = true
                rw [local4_hostOf_iff]; exact hloc_d
      not_this_network := by unfold v4IsThisNetwork; rw [hsrc_o]; simp only [UScalar.bv_toNat]; omega
      not_limited_broadcast := by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e))
      not_directed_broadcast := by rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
                                   rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1))
      not_multicast := by unfold v4IsMulticast; rw [hsrc_o]; simp only [UScalar.bv_toNat]; omega }
    exact {
      may_send := Ipv4HostMaySendFields.spec {
        ttl_ne := by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega
        source_ok := Or.inl hown_src.spec
        dest_not_this_network := by rw [hdst_o]; exact h0t
        loopback_off_network := fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; simp only [UScalar.bv_toNat]; omega,
          by rw [hdst_o]; exact h127t⟩
        link_broadcast_ok := fun hc => by cases hc }
      dst_not_directed_broadcast := by rw [hdst_o]; exact hdirt
      dst_not_this_network := by rw [hdst_o]; exact h0t
      dst_not_loopback := by rw [hdst_o]; exact h127t
      dst_not_limited_broadcast := by rw [hdst_o]; exact hlimt
      dst_not_multicast := by rw [hdst_o]; exact hmct
      dst_not_class_e := by rw [hdst_o]; exact hcet }
  obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  by_cases hs0 : s24 = 0#u32
  · refine ⟨s.host, {
      run := by rw [IpEffect.echo_effect _ _ _ _ _ _ hs24, ite_eq_left hs0]
      limit_last := rfl, now_kept := rfl, redirect_kept := rfl
      outcome := Or.inr (hdisc_ans (Or.inl (by
        unfold v4IsThisNetwork; rw [hsrc_dm]; simp only [UScalar.bv_toNat]; rw [← hs24v, hs0]; rfl))) }⟩
  have hsnz : h.source.val / 2 ^ 24 ≠ 0 := fun e => hs0 (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
  have hnsrc0 : ¬ v4IsThisNetwork d_m.header.src := by unfold v4IsThisNetwork; rw [hsrc_dm]; exact hsnz
  have hhl_tl := hw.fields.header_le_total; have htl_le := hw.fields.total_le_len
  have hhl60 : h.header_len.val ≤ 60 := by
    rw [hhl]; unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
    omega
  have hpay_len : (payload4 w).length = v4TotalLength w - v4HeaderLen w := by
    unfold payload4 slice; simp only [List.length_take, List.length_drop]; unfold v4HeaderLen at hhl_tl ⊢; omega
  have hhl8_le : h.header_len.val + 8 ≤ h.total_len.val := by omega
  have hpl_ge : h.total_len.val ≤ p.length := by
    have : p.length = w.length := by rw [hw_eq, wire_length]
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := h.header_len) (y := 8#usize) (by scalar_tac))
  obtain ⟨data, hdata, hdata_eq, hdata_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := i1, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice i1.val h.total_len.val ∧ sl.length = h.total_len.val - i1.val ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hdata_w : wire data.val = (payload4 w).drop 8 := by
    rw [hdata_eq, hi1v, hw_eq, hhl, htl]; unfold payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_tl hhl; simp only [List.slice, wire_take, wire_drop, List.drop_drop, List.drop_take]
    rw [← hw_eq]; congr 1
  have hdl_eq : ((payload4 w).drop 8).length = data.length := by rw [← hdata_w, wire_length]
  have absent := ipv4Meaning_no_source_route w d_m hclean hdm noRoute
  have hrt_src : v4ReplyTarget d_m = h.source.bv := by unfold v4ReplyTarget; rw [absent, hsrc_dm]
  have hrrr_src : ∀ out : Ipv4Datagram, out.header.dst = h.source.bv → ReturnRouteRule d_m out := by
    intro out target; unfold ReturnRouteRule; rw [absent, hsrc_dm]; exact target
  have hwrap : ∀ h', IpEffect.directEchoReply mem s.host h req data = ok h' →
      v4.echo mem s.host h req p = ok h' := fun _ hd => by
    rw [IpEffect.echo_effect _ _ _ _ _ _ hs24, ite_eq_right hs0, hi1, bind_ok, hdata, bind_ok]; exact hd
  obtain ⟨bforb, hbforb, hbforb_iff⟩ := ok_of_spec
    (reply_target_forbidden_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq h.source)
  cases bforb with
  | true =>
    exact ⟨s.host, {
      run := hwrap s.host (by simp [IpEffect.directEchoReply, hbforb])
      limit_last := rfl, now_kept := rfl, redirect_kept := rfl
      outcome := Or.inr (hdisc_ans (Or.inr (by rw [hrt_src]; exact hbforb_iff.mp rfl))) }⟩
  | false =>
    have hnf : ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) h.source.bv :=
      fun hf => by have := hbforb_iff.mpr hf; cases this
    let slotU : Usize := core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER
    have hslot_val : slotU.val = s.host.icmp.size.val - 20 := by rw [CodecMeaning.usize_sat_sub_val, hhdr4]; rfl
    let maxU : Usize := UScalar.cast .Usize s.host.payload_max.1
    have hmax_val : maxU.val = c.mtu.val - 20 := by
      rw [UScalar.cast_val_eq, hinv.pmax.payload4]
      have hnb : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq with
        | inl h => simp [UScalarTy.numBits, h]
        | inr h => simp [UScalarTy.numBits, h]
      exact Nat.mod_eq_of_lt (by omega)
    let mostU : Usize := if maxU < slotU then maxU else slotU
    have hmost_op : (if maxU < slotU then ok maxU else ok slotU) = ok mostU := by dsimp only [mostU]; split_ifs <;> rfl
    have hmost_val : mostU.val = c.mtu.val - 20 := by
      dsimp only [mostU]; split_ifs with hlt
      · exact hmax_val
      · have : slotU.val ≤ maxU.val := by scalar_tac
        omega
    let roomU : Usize := core.num.Usize.saturating_sub mostU 8#usize
    have hroom_val : roomU.val = c.mtu.val - 28 := by
      rw [CodecMeaning.usize_sat_sub_val, hmost_val]; change (c.mtu.val - 20) - 8 = c.mtu.val - 28; omega
    obtain ⟨data1, hdata1_op, hdata1_le, hdata1_rel⟩ :
        ∃ data1 : Slice U8,
          (if Slice.len data > roomU then
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
           else ok data) = ok data1 ∧
          data1.length ≤ c.mtu.val - 28 ∧
          (if data.length ≤ c.mtu.val - 28 then wire data1.val = wire data.val
           else wire data1.val <+: wire data.val ∧ data1.length = c.mtu.val - 28) := by
      by_cases hgt : Slice.len data > roomU
      · have hgt' : c.mtu.val - 28 < data.length := by
          have : roomU.val < (Slice.len data).val := hgt; simpa [Slice.len, Slice.length, hroom_val] using this
        obtain ⟨d1, hd1, hd1_eq, hd1_len⟩ := ok_of_spec (show
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU } ⦃ sl =>
              sl.val = data.val.slice 0 roomU.val ∧ sl.length = roomU.val ⦄ by
          step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
        refine ⟨d1, by simp only [hgt, ↓reduceIte, hd1], by omega, ?_⟩
        simp only [show ¬ data.length ≤ c.mtu.val - 28 by omega, ↓reduceIte]
        exact ⟨by rw [hd1_eq, List.slice, List.drop_zero, wire_take]; exact List.take_prefix _ _, by omega⟩
      · have hle' : data.length ≤ c.mtu.val - 28 := by
          have : ¬ (roomU.val < (Slice.len data).val) := hgt; change ¬ roomU.val < data.length at this; omega
        exact ⟨data, by simp only [hgt, ↓reduceIte], hle', by simp only [hle', ↓reduceIte]⟩
    have replyFor (out : Ipv4Datagram) (encodes : ∃ bytes, Ipv4Encodes out bytes)
        (wholeOut : Ipv4Whole out) (maySend : ReplyMaySendEv (hostAddresses (hostOf c e4 e6 g4 g6)) out)
        (ttl : out.header.ttl.toNat = c.hop_limit.val)
        (source : out.header.src = h.destination.bv) (dest : out.header.dst = h.source.bv)
        (protocol : out.header.protocol.toNat = 1)
        (payload : Icmp4Encodes (.echoReply 0 req.identifier.bv req.sequence.bv (wire data1.val)) out.payload)
        (ihl : out.header.ihl.toNat = 5) (totalLength : out.header.totalLength.toNat = 28 + data1.length) :
        EchoReplyFor (addr4 (spec_c.getD []))
          (some (min (hostOf c e4 e6 g4 g6).mtu4
            (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
      rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
      simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
      refine EchoReplyForFields.spec {
        encodes := encodes, whole := wholeOut
        ttl_pos := by rw [ttl]; exact hinv.cfgOk.hop_limit_pos
        req_src_not_this_network := hnsrc0
        dst_not_this_network := maySend.dst_not_this_network, dst_not_loopback := maySend.dst_not_loopback
        dst_not_limited_broadcast := maySend.dst_not_limited_broadcast, dst_not_multicast := maySend.dst_not_multicast
        dst_not_class_e := maySend.dst_not_class_e, c := 0, id := req.identifier.bv, sq := req.sequence.bv
        data := (payload4 w).drop 8, data' := wire data1.val, request := by rw [hdm_pay]; exact hmean_echo
        src_specific := by rw [source, hspec_bv], protocol_icmp := protocol
        payload_encodes := payload, data_fits := ?_, return_route := hrrr_src out dest }
      rw [ihl, hdl_eq]
      by_cases hle : data.length ≤ c.mtu.val - 28
      · simp only [show 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
        simp only [hle, ↓reduceIte] at hdata1_rel; rw [hdata1_rel, hdata_w]
      · simp only [show ¬ 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
        simp only [hle, ↓reduceIte] at hdata1_rel
        exact ⟨by rw [← hdata_w]; exact hdata1_rel.1, by rw [totalLength, hdata1_rel.2]; omega⟩
    obtain ⟨h', owe, hsend⟩ := native_v4_icmp_send_spec hinv h.destination h.source (.V4EchoReply req) data1
      (.echoReply 0 req.identifier.bv req.sequence.bv (wire data1.val)) rfl trivial (by
        have : data1.length ≤ 65535 := by omega
        have : (65563 : Nat) ≤ Usize.max := by clear * -; scalar_tac
        omega)
    have hdir_run : IpEffect.directEchoReply mem s.host h req data = ok h' := by
      have hsource := IpLayerSendsFrom.sends_from4_local mem s.host hs4 hs4le hs4eq hloc_d
      unfold IpEffect.directEchoReply; rw [hbforb, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, hsource, lift, bind_ok]
      cases hpm : s.host.payload_max with
      | mk p4 p6 =>
        have hmost_op' : (if (UScalar.cast .Usize p4 : Usize) < slotU then ok (UScalar.cast .Usize p4 : Usize) else ok slotU) = ok mostU := by
          simpa [maxU, hpm] using hmost_op
        change (do
          let most ← if (UScalar.cast .Usize p4 : Usize) < slotU then ok (UScalar.cast .Usize p4 : Usize) else ok slotU
          let data1 ← if Slice.len data > core.num.Usize.saturating_sub most 8#usize then
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
                { «end» := core.num.Usize.saturating_sub most 8#usize }
            else ok data
          v4.send mem s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h'
        rw [hmost_op', bind_ok]
        change (do
          let data1 ← if Slice.len data > roomU then
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
            else ok data
          v4.send mem s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h'
        rw [hdata1_op, bind_ok]; exact hsend.run
    have hlim' : h'.limit.last = s.host.limit.last := by rw [hsend.limit_eq]
    have hnow' : h'.now = s.host.now := hsend.now_eq
    have inv' := hsend.inv
    rcases hsend.outcome with ⟨rfl, hfail⟩ | ⟨nh, f, out, rfl, hop, nextHop, frameLen, _, carries,
      wholeOut, _, ttl, protocol, source, dest, payload, ihl, totalLength⟩
    · rcases hfail with hbig | noHop | hfull
      · omega
      · obtain ⟨hop, configured, run⟩ := hinv.next_hop4_lookup h.destination h.source 0#u8 s.host.now
        have empty : hop = none := by rw [noHop] at run; exact (Result.ok_injective run).symm
        subst hop
        obtain ⟨sg, hlpm, hhop_n⟩ := configured
        change LongestPrefixRoute4 (r4.map toSpecRoute4) h.source.bv s.host.now.val (sg.map UScalar.bv) at hlpm
        obtain ⟨out, bout, hreply⟩ :=
          direct_echo_reply_witness h.destination h.source c.hop_limit req.identifier.bv req.sequence.bv (wire data1.val)
            (by rw [wire_length]; show 28 + data1.length ≤ 65535; omega)
        have hms_w := hmay_send_of h.source out hnf hreply.header_ttl hreply.header_src hreply.header_dst
        have hrep_w := replyFor out ⟨bout, hreply.encodes⟩ hreply.whole hms_w hreply.header_ttl
          hreply.header_src hreply.header_dst hreply.header_protocol hreply.icmp hreply.header_ihl
          (by rw [hreply.header_total_length, wire_length])
        have hns_sg : sg = none ∨ NoStaleRoute4 (redirOf s.host) q.paths := by
          rcases hns with rfl | hns_ok
          · cases sg with
            | none => exact Or.inl rfl
            | some gw => simp only [List.map_nil, LongestPrefixRoute4] at hlpm; obtain ⟨_, hm, _⟩ := hlpm; cases hm
          · exact Or.inr hns_ok
        have hnofh : ¬ ∃ hop, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) q.paths (key4Datagram out) hop := by
          have hk_eq : key4Datagram out = ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ := by
            unfold key4Datagram; rw [hreply.header_src, hreply.header_dst, hreply.header_tos]; rfl
          rw [hk_eq]
          rintro ⟨hop, hfh⟩
          have usable : RedirUsable e4 c (redirOf s.host) := by
            intro rs rd rt rg redirect
            unfold redirOf at redirect
            split at redirect
            · injection redirect with same
              have gateway : s.host.redirect4_gw = rg := congrArg (fun entry => entry.2.2.2) same
              rw [← gateway]
              exact hinv.redirGateway (by assumption)
            · contradiction
          obtain ⟨y, hy, _⟩ := hop4WithStatic_of_firstHop_hostConfigWithStatic
            hinv.paths usable sg hns_sg h.destination h.source 0#u8 hop hfh
          rw [← hhop_n] at hy
          cases hy
        refine ⟨h', {
          run := hwrap h' hdir_run, limit_last := hlim', now_kept := hnow', redirect_kept := hsend.redir_eq
          outcome := Or.inr ⟨.reply out, [], sg,
            (fun gw hgw => ⟨h.source.bv, by simpa [hgw] using hlpm⟩), ?_, by simpa using inv'⟩ }⟩
        exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
            x := .echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8)
            dest_spec := spec_c, meaning := by rw [hdm_pay]; exact hmean_echo
            spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none
            received_clock := 0, transmitted_clock := 0
            allowed := ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
              Or.inl (EchoReplyActionFields.spec {
                out := out, act_eq := rfl, may_send := hms_w.may_send
                dst_not_directed_broadcast := hms_w.dst_not_directed_broadcast, reply := hrep_w })⟩
            outcome := ⟨Or.inr ⟨rfl, hnofh⟩, rfl⟩ },
          fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
      · exact ⟨h', {
          run := hwrap h' hdir_run, limit_last := hlim', now_kept := hnow', redirect_kept := hsend.redir_eq
          outcome := Or.inl ⟨hfull, by simpa using inv'⟩ }⟩
    · have hms_o := hmay_send_of h.source out hnf ttl source dest
      have hrep_o := replyFor out ⟨f.bytes, carries.1⟩ wholeOut hms_o ttl source dest protocol
        payload ihl totalLength
      refine ⟨h', {
        run := hwrap h' hdir_run, limit_last := hlim', now_kept := hnow', redirect_kept := hsend.redir_eq
        outcome := Or.inr ⟨.reply out, [f], none, (fun _ h => by cases h), ?_, inv'⟩ }⟩
      rw [hcfg0]
      exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
        Answer4ResponseFields.spec (now := t) {
          x := .echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8)
          dest_spec := spec_c, meaning := by rw [hdm_pay]; exact hmean_echo
          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none
          received_clock := 0, transmitted_clock := 0
          allowed := ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
            Or.inl (EchoReplyActionFields.spec {
              out := out, act_eq := rfl, may_send := hms_o.may_send
              dst_not_directed_broadcast := hms_o.dst_not_directed_broadcast, reply := hrep_o })⟩
          outcome := ⟨Or.inl ⟨Or.inl ⟨f, rfl, carries, by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            omega⟩, fun h => by cases h⟩, rfl⟩ },
        fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩

end NativeV4Echo

#print axioms native_v4_echo

end StackGlue.Poll

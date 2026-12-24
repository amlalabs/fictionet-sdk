import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import StackProofs.Top.Glue.PollNativeRoutedLiftSend4
import StackProofs.Top.Glue.PollAnyIpNextHopWithin4
import StackProofs.Top.Glue.PollNativeRouter4Hop
import StackProofs.Top.Glue.PollAnyIpV4Arrival
import IpLayer.Lemmas.V4.Echo.V4Echo

/-! # The answer to an IPv4 Echo Request, from an address held or taken in

The host answers from the address asked when it still sends from it at its clock. Else the
route that took the address in has ended, and nothing is sent. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private structure ReplyMaySendEv (cfg : Ipv4HostConfig) (out : Ipv4Datagram) : Prop where
  may_send : Ipv4HostMaySend cfg false true false out
  dst_not_directed_broadcast : ¬ cfg.directedBroadcast out.header.dst
  dst_not_this_network : ¬ v4IsThisNetwork out.header.dst
  dst_not_loopback : ¬ v4IsLoopback out.header.dst
  dst_not_limited_broadcast : ¬ v4IsLimitedBroadcast out.header.dst
  dst_not_multicast : ¬ v4IsMulticast out.header.dst

/-- A whole Echo Request to an address the host sends from at its stored clock, held or taken
in: the reply goes from that address, to a first hop of its own path. -/
theorem native_v4_echo_from
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (h : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (w : List UInt8) (hw_eq : w = wire p.val)
    (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w)
    (allowed : SourceRouteAllowed4 ipChoices w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast)
    (sends : (ipAdmissionView s.host).sends4 h.destination = true)
    (haddr : Addressed4 (hostConfigTaking (hostOf c e4 e6 g4 g6)
      ((ipAdmissionView s.host).takenFrom4 h.destination h.source)) w link)
    (dest : ¬ IsBcast4 e4 h.destination ∧ h.destination.val / 268435456 < 14 ∧
      h.destination.val / 16777216 ≠ 0 ∧ h.destination.val / 16777216 ≠ 127)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (h8 : 8 ≤ (payload4 w).length) (hcv : ChecksumVerifies (payload4 w))
    (ht8 : byteAt (payload4 w) 0 = 8) {code : BitVec 8}
    (hmean_echo : icmp4Meaning (payload4 w) = some (.echo code req.identifier.bv req.sequence.bv ((payload4 w).drop 8)))
    (t : Nat) :
    ∃ h', v4.echo (StackEffect.Tx.ipMem R MB) s.host h req p = ok h' ∧
      h'.limit.last = s.host.limit.last ∧ h'.now = s.host.now ∧ redirOf h' = redirOf s.host ∧
      ((s.host.icmp.len.val = s.host.icmp.count.val ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q) ∨
      ∃ act owe,
        Answer4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
            (selectRoute4 r4 h.source s.host.now) none)
          ((ipAdmissionView s.host).takenFrom4 h.destination h.source)) ipChoices t q.paths w link act owe q.paths ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
        RoutedOwe4 (hostConfigTaking (hostOf c e4 e6 g4 g6) ((ipAdmissionView s.host).takenFrom4 h.destination h.source))
          r4 r6 q.paths s.host.now.val owe) := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨reads, viewCfg, viewAddrs, viewRoutes⟩ := hinv.reading
  set view := ipAdmissionView s.host with viewIs
  set address := view.takenFrom4 h.destination h.source with addressIs
  let sel := selectRoute4 r4 h.source s.host.now
  let wide := hostConfigTaking (hostOf c e4 e6 g4 g6) address
  let routed := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sel none) address
  have ⟨hmtu_min, hmtu_max⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hicmp_mtu := hinv.icmpSizeMtu
  have noRoute : (options4 w).any sourceRoute = false := allowed
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hia : IcmpAccepted4 wide w link :=
    ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => ⟨hcv, h8, Or.inr (Or.inr (Or.inl ht8))⟩⟩
  have hno_err : ∀ e, ¬ Icmp4HasError d_m.payload e := by
    intro e he; rw [hdm_pay] at he
    cases e with
    | truncated => unfold Icmp4HasError icmpType at he; rw [ht8, show icmp4MinLength 8 = 8 by decide] at he; omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [ht8] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at he; rw [ht8] at he; simp at he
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
  obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := dest
  have hown : wide.local4 (natBytes 4 h.destination.val) = true := by
    show ((hostOf c e4 e6 g4 g6).local4 _ || address.names4 _) = true
    rw [addressIs]
    unfold IpAdmissionView.takenFrom4
    cases holds : view.holds4 h.destination with
    | true =>
      have held : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 h.destination.val) = true := by
        rw [local4_hostOf_iff]
        unfold IpAdmissionView.holds4 at holds
        rw [viewAddrs] at holds
        obtain ⟨e, inside, same_⟩ := List.any_eq_true.mp holds
        exact ⟨e, inside, congrArg UScalar.val (of_decide_eq_true same_)⟩
      rw [held]; rfl
    | false =>
      unfold IpAdmissionView.sends4 at sends
      rw [holds, Bool.false_or, Bool.and_eq_true] at sends
      simp [sends.1, TakenAddress.names4]
  let spec_c : Option (List UInt8) := some (destination4 w)
  have hspec_bv : addr4 (spec_c.getD []) = h.destination.bv := by
    show addr4 (destination4 w) = _; rw [hdst_nb, addr4_natBytes h.destination]
  have hspec_c : SpecDest wide false (destination4 w) spec_c := by
    have hbf : broadcastTo4 wide (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by
        show ¬ broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) = true
        rw [hdst_nb, broadcastTo4_hostOf_iff]; exact hnb_d)
    have hmf_d : multicast4 (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, multicast4_natBytes]; omega)
    unfold SpecDest; simp only [Bool.false_eq_true, ↓reduceIte, hbf, hmf_d, Bool.or_self]; rfl
  have hdst_dm : d_m.header.dst = h.destination.bv := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    split at hdm
    · split at hdm
      · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hdst])
      · cases hdm
    · cases hdm
  have hown_c : (∃ a, (hostAddresses wide).ownAddress a) →
      (hostAddresses wide).ownAddress (addr4 (spec_c.getD [])) := fun _ => by
    rw [hspec_bv]; exact hown
  have hdst_c : ¬ (v4IsLimitedBroadcast d_m.header.dst ∨ v4IsZeroBroadcast d_m.header.dst ∨
      (hostAddresses wide).directedBroadcast d_m.header.dst ∨
      v4IsMulticast d_m.header.dst) ∧ ¬ v4IsThisNetwork d_m.header.dst →
      addr4 (spec_c.getD []) = d_m.header.dst := fun _ => by rw [hspec_bv, hdst_dm]
  have hinv0 : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s { q with owed := q.owed ++ [] } := by simpa using hinv
  have hdisc_ans : (v4IsThisNetwork d_m.header.src ∨ v4ReplyTargetForbidden (hostAddresses wide) (v4ReplyTarget d_m)) →
      ∃ act owe, Answer4 routed ipChoices t q.paths w link act owe q.paths ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := s.host } { q with owed := q.owed ++ owe } ∧
        RoutedOwe4 wide r4 r6 q.paths s.host.now.val owe := by
    intro hwhy
    refine ⟨.discard, [], ?_, hinv0, .nil⟩
    exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
      Answer4ResponseFields.spec (now := t) {
        x := .echo code req.identifier.bv req.sequence.bv ((payload4 w).drop 8)
        dest_spec := spec_c, meaning := by rw [hdm_pay]; exact hmean_echo
        spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none
        received_clock := 0, transmitted_clock := 0
        allowed := ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo, Or.inr ⟨rfl, Or.inr hwhy⟩⟩
        outcome := ⟨rfl, rfl⟩ },
      fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
  have hmay_send_of : ∀ (tgt : U32) (out : Ipv4Datagram),
      ¬ v4ReplyTargetForbidden (hostAddresses wide) tgt.bv →
      out.header.ttl.toNat = c.hop_limit.val →
      out.header.src = h.destination.bv → out.header.dst = tgt.bv →
      ReplyMaySendEv (hostAddresses wide) out := by
    intro tgt out hnf httl_o hsrc_o hdst_o
    unfold v4ReplyTargetForbidden at hnf
    have h0t : ¬ v4IsThisNetwork tgt.bv := fun e => hnf (Or.inl e)
    have h127t : ¬ v4IsLoopback tgt.bv := fun e => hnf (Or.inr (Or.inl e))
    have hlimt : ¬ v4IsLimitedBroadcast tgt.bv := fun e => hnf (Or.inr (Or.inr (Or.inl e)))
    have hdirt : ¬ (hostAddresses wide).directedBroadcast tgt.bv :=
      fun e => hnf (Or.inr (Or.inr (Or.inr (Or.inl e))))
    have hmct : ¬ v4IsMulticast tgt.bv := fun e => hnf (Or.inr (Or.inr (Or.inr (Or.inr e))))
    have hown_src : MaySendOwnSourceFields (hostAddresses wide) out.header.src := {
      own := by rw [hsrc_o]; exact hown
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
      dst_not_multicast := by rw [hdst_o]; exact hmct }
  obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  by_cases hs0 : s24 = 0#u32
  · exact ⟨s.host, by rw [IpEffect.echo_effect _ _ _ _ _ _ hs24, ite_eq_left hs0], rfl, rfl, rfl,
      Or.inr (hdisc_ans (Or.inl (by
        unfold v4IsThisNetwork; rw [hsrc_dm]; simp only [UScalar.bv_toNat]; rw [← hs24v, hs0]; rfl)))⟩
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
    exact ⟨s.host, hwrap s.host (by simp [IpEffect.directEchoReply, hbforb]), rfl, rfl, rfl,
      Or.inr (hdisc_ans (Or.inr (by rw [hrt_src]; exact hbforb_iff.mp rfl)))⟩
  | false =>
    have hnf : ¬ v4ReplyTargetForbidden (hostAddresses wide) h.source.bv :=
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
        (wholeOut : Ipv4Whole out) (maySend : ReplyMaySendEv (hostAddresses wide) out)
        (ttl : out.header.ttl.toNat = c.hop_limit.val)
        (source : out.header.src = h.destination.bv) (dest : out.header.dst = h.source.bv)
        (protocol : out.header.protocol.toNat = 1)
        (payload : Icmp4Encodes (.echoReply 0 req.identifier.bv req.sequence.bv (wire data1.val)) out.payload)
        (ihl : out.header.ihl.toNat = 5) (totalLength : out.header.totalLength.toNat = 28 + data1.length) :
        EchoReplyFor (addr4 (spec_c.getD []))
          (some (min routed.mtu4 (q.paths.sendLimit routed (key4Datagram out)))) d_m out := by
      show EchoReplyFor (addr4 (spec_c.getD []))
        (some (min (hostOf c e4 e6 g4 g6).mtu4
          (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out
      rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
      simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
      refine EchoReplyForFields.spec {
        encodes := encodes, whole := wholeOut
        ttl_pos := by rw [ttl]; exact hinv.cfgOk.hop_limit_pos
        req_src_not_this_network := hnsrc0
        dst_not_this_network := maySend.dst_not_this_network, dst_not_loopback := maySend.dst_not_loopback
        dst_not_limited_broadcast := maySend.dst_not_limited_broadcast, dst_not_multicast := maySend.dst_not_multicast
        c := code, id := req.identifier.bv, sq := req.sequence.bv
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
    have hhopRun : Host.next_hop4_for_at mem s.host h.destination h.source 0#u8 s.host.now =
        ok (view.nextHop4 s.host.now h.destination h.source 0#u8) := reads.next_hop4_run _ _ _ _
    obtain ⟨h', owe, hsend⟩ := native_v4_icmp_send_hop hinv h.destination h.source (.V4EchoReply req) data1 data1
      (Or.inl rfl) (.echoReply 0 req.identifier.bv req.sequence.bv (wire data1.val)) rfl trivial (by
        have : data1.length ≤ 65535 := by omega
        have : (65563 : Nat) ≤ Usize.max := by clear * -; scalar_tac
        omega)
      hhopRun
    have hdir_run : IpEffect.directEchoReply mem s.host h req data = ok h' := by
      have hsource : Host.sends_from4 mem s.host h.destination = ok true := by rw [reads.sends4_run, sends]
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
    have hops (hop : List UInt8) :
        FirstHop routed q.paths ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ hop ↔
          ∃ next, view.nextHop4 s.host.now h.destination h.source 0#u8 = some next ∧ hop = natBytes 4 next.val :=
      nextHop4_firstHop_within (view := view) (e6 := e6) (g4 := g4) (g6 := g6) (clock := s.host.now)
        (source := h.destination) (destination := h.source) (tos := 0#u8) viewCfg viewAddrs viewRoutes (by
          rw [reads.redirect4]
          exact firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed (e6 := e6) (g4 := g4) (g6 := g6)
            hinv.paths hinv.redirUsable hns sel (fun empty => by show selectRoute4 r4 _ _ = none; rw [empty]; rfl)
            h.destination h.source 0#u8 hop)
    rcases hsend.outcome with ⟨rfl, hfail⟩ | ⟨nh, f, out, rfl, next, nextHop, frameLen, _, sent,
      wholeOut, tos, ttl, protocol, source, dest, payload, ihl, totalLength⟩
    · rcases hfail with hbig | noHop | hfull
      · omega
      · have hhop_n : view.nextHop4 s.host.now h.destination h.source 0#u8 = none :=
          Result.ok_injective (hhopRun.symm.trans noHop)
        obtain ⟨out, bout, hreply⟩ :=
          direct_echo_reply_witness h.destination h.source c.hop_limit req.identifier.bv req.sequence.bv (wire data1.val)
            (by rw [wire_length]; show 28 + data1.length ≤ 65535; omega)
        have hms_w := hmay_send_of h.source out hnf hreply.header_ttl hreply.header_src hreply.header_dst
        have hrep_w := replyFor out ⟨bout, hreply.encodes⟩ hreply.whole hms_w hreply.header_ttl
          hreply.header_src hreply.header_dst hreply.header_protocol hreply.icmp hreply.header_ihl
          (by rw [hreply.header_total_length, wire_length])
        have hnofh : ¬ ∃ hop, FirstHop routed q.paths (key4Datagram out) hop := by
          have hk_eq : key4Datagram out = ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ := by
            unfold key4Datagram; rw [hreply.header_src, hreply.header_dst, hreply.header_tos]; rfl
          rw [hk_eq]
          rintro ⟨hop, hfh⟩
          obtain ⟨_, is_, _⟩ := (hops hop).mp hfh
          rw [hhop_n] at is_; cases is_
        refine ⟨h', hwrap h' hdir_run, hlim', hnow', hsend.redir_eq,
          Or.inr ⟨.reply out, [], ?_, by simpa using inv', .nil⟩⟩
        exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
            x := .echo code req.identifier.bv req.sequence.bv ((payload4 w).drop 8)
            dest_spec := spec_c, meaning := by rw [hdm_pay]; exact hmean_echo
            spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none
            received_clock := 0, transmitted_clock := 0
            allowed := ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
              Or.inl (EchoReplyActionFields.spec {
                out := out, act_eq := rfl, may_send := hms_w.may_send
                dst_not_directed_broadcast := hms_w.dst_not_directed_broadcast, reply := hrep_w })⟩
            outcome := ⟨Or.inr ⟨rfl, hnofh⟩, rfl⟩ },
          fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
      · exact ⟨h', hwrap h' hdir_run, hlim', hnow', hsend.redir_eq, Or.inl ⟨hfull, by simpa using inv'⟩⟩
    · have carries := sent.carries (by omega)
      have hms_o := hmay_send_of h.source out hnf ttl source dest
      have hrep_o := replyFor out ⟨f.bytes, carries.1⟩ wholeOut hms_o ttl source dest protocol
        payload ihl totalLength
      refine ⟨h', hwrap h' hdir_run, hlim', hnow', hsend.redir_eq, Or.inr ⟨.reply out, [f], ?_, inv', ?_⟩⟩
      swap
      · intro f' inside
        obtain rfl := List.mem_singleton.mp inside
        have long : 20 ≤ f'.bytes.length := by omega
        have key : Whole.key4 f'.bytes = ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ := by
          rw [key4_of_carries4 carries]; unfold key4Datagram; rw [source, dest, tos]; rfl
        refine ⟨by_contra fun other => carries.1.1 .badVersion ⟨by omega, other⟩, ?_⟩
        rw [key, nextHop]
        have chosen := selectRoute4_ordered s.host.routes4.to_slice s.host.routes4_len h.source s.host.now
        rw [Array.val_to_slice, show s.host.routes4.val.take s.host.routes4_len.val = r4 from hinv.routes4Take] at chosen
        exact orderedFirstHop_of_router4 rfl hinv.paths.failed (by rw [addr4_natBytes]; exact chosen)
          ((hops _).mpr ⟨nh, next, rfl⟩)
      exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
        Answer4ResponseFields.spec (now := t) {
          x := .echo code req.identifier.bv req.sequence.bv ((payload4 w).drop 8)
          dest_spec := spec_c, meaning := by rw [hdm_pay]; exact hmean_echo
          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none
          received_clock := 0, transmitted_clock := 0
          allowed := ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
            Or.inl (EchoReplyActionFields.spec {
              out := out, act_eq := rfl, may_send := hms_o.may_send
              dst_not_directed_broadcast := hms_o.dst_not_directed_broadcast, reply := hrep_o })⟩
          outcome := ⟨Or.inl ⟨Or.inl ⟨f, rfl, carries, by
            show f.bytes.length ≤ min (hostOf c e4 e6 g4 g6).mtu4
              (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out))
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            omega⟩, fun h => by cases h⟩, rfl⟩ },
        fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩

/-- A datagram accepted for one of the wider host's own addresses, read again after the clock
of the host has moved: if the host still sends from that address, the wider host of the new
clock accepts it too, and takes in what a reply needs. -/
theorem takenFor4_later {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s s1 : StackDriven.IpState R MB} {q q1 : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (inv1 : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q1)
    {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header} (long : 20 ≤ (wire p.val).length)
    (hsrc : h.source.val = v4Src (wire p.val)) (hdst : h.destination.val = v4Dst (wire p.val))
    {link : StackBoundary.LinkCast}
    (addressed : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) link)
    (own : (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)).local4 (destination4 (wire p.val)) = true)
    (sends : (ipAdmissionView s1.host).sends4 h.destination = true) :
    (ipAdmissionView s1.host).takenFrom4 h.destination h.source = takenFor4 s1.host (wire p.val) ∧
      Addressed4 (hostTaking4 c e4 e6 g4 g6 s1.host (wire p.val)) (wire p.val) link := by
  obtain ⟨_, cfg0, addrs0, _⟩ := inv.reading
  obtain ⟨_, cfg1, addrs1, _⟩ := inv1.reading
  have from_ : wireSource4 (wire p.val) = h.source := word4_of hsrc
  have to_ : wireDestination4 (wire p.val) = h.destination := word4_of hdst
  have octets : destination4 (wire p.val) = natBytes 4 h.destination.val := slice4_word (by omega) hdst
  have holdsSame : (ipAdmissionView s1.host).holds4 = (ipAdmissionView s.host).holds4 := by
    funext a; unfold IpAdmissionView.holds4; rw [addrs0, addrs1]
  have heldLocal : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 h.destination.val) =
      (ipAdmissionView s.host).holds4 h.destination := by
    rw [Bool.eq_iff_iff, local4_hostOf_iff]
    unfold IpAdmissionView.holds4
    rw [addrs0, List.any_eq_true]
    exact ⟨fun ⟨e, inside, same_⟩ => ⟨e, inside, decide_eq_true (UScalar.eq_of_val_eq same_)⟩,
      fun ⟨e, inside, same_⟩ => ⟨e, inside, congrArg UScalar.val (of_decide_eq_true same_)⟩⟩
  -- The address is held at both clocks, or only taken in at both.
  cases holds : (ipAdmissionView s.host).holds4 h.destination with
  | true =>
    have none1 : (ipAdmissionView s1.host).takenFrom4 h.destination h.source = {} := by
      unfold IpAdmissionView.takenFrom4; rw [holdsSame, holds]; simp
    have none0 : (ipAdmissionView s.host).takenFrom4 h.destination h.source = {} := by
      unfold IpAdmissionView.takenFrom4; rw [holds]; simp
    have plain1 : takenFor4 s1.host (wire p.val) = {} := by
      unfold takenFor4 IpAdmissionView.arrivesFor4; rw [from_, to_, none1]; split <;> rfl
    have plain0 : takenFor4 s.host (wire p.val) = {} := by
      unfold takenFor4 IpAdmissionView.arrivesFor4; rw [from_, to_, none0]; split <;> rfl
    refine ⟨by rw [none1, plain1], ?_⟩
    unfold hostTaking4 at addressed ⊢
    rw [plain1]; rw [plain0] at addressed; exact addressed
  | false =>
    have named : (takenFor4 s.host (wire p.val)).names4 (natBytes 4 h.destination.val) = true := by
      have both : ((hostOf c e4 e6 g4 g6).local4 (natBytes 4 h.destination.val) ||
        (takenFor4 s.host (wire p.val)).names4 (natBytes 4 h.destination.val)) = true := by rw [← octets]; exact own
      rw [heldLocal, holds, Bool.false_or] at both
      exact both
    have guard0 : (!bcast4 (ipAdmissionView s.host).addresses4 h.destination &&
        ((ipAdmissionView s.host).config.loopback || !(ipAdmissionView s.host).holds4 h.source)) = true := by
      by_contra closed
      have empty : takenFor4 s.host (wire p.val) = {} := by
        unfold takenFor4 IpAdmissionView.arrivesFor4; rw [from_, to_]; exact ite_eq_right closed
      rw [empty] at named; cases named
    have open1 : takenFor4 s1.host (wire p.val) = (ipAdmissionView s1.host).takenFrom4 h.destination h.source := by
      unfold takenFor4 IpAdmissionView.arrivesFor4
      rw [from_, to_]
      exact ite_eq_left (by rw [addrs1, cfg1, holdsSame]; rw [addrs0, cfg0] at guard0; exact guard0)
    have takes1 : (ipAdmissionView s1.host).takes4 h.destination = true := by
      unfold IpAdmissionView.sends4 at sends
      rw [holdsSame, holds, Bool.false_or, Bool.and_eq_true] at sends
      exact sends.1
    have names1 : (takenFor4 s1.host (wire p.val)).v4 = some h.destination := by
      rw [open1]; unfold IpAdmissionView.takenFrom4; rw [takes1, holdsSame, holds]; rfl
    refine ⟨open1.symm, ?_⟩
    obtain ⟨destined, source, broadcast⟩ := addressed
    refine ⟨?_, ?_, broadcast⟩
    · unfold destined4 at destined ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true] at destined ⊢
      refine ⟨destined.1, .inl (.inl ?_)⟩
      show ((hostOf c e4 e6 g4 g6).local4 _ || (takenFor4 s1.host (wire p.val)).names4 _) = true
      rw [octets, TakenAddress.names4, names1]; simp
    · unfold validSource4InProfile at source ⊢
      simp only [Bool.and_eq_true] at source ⊢
      refine ⟨source.1, ?_⟩
      show (!((hostOf c e4 e6 g4 g6).rejectOwnSource4 && (takenFor4 s1.host (wire p.val)).v4.isNone && _)) = true
      rw [names1]; simp

/-- When the host no longer sends from the address asked, the Echo Request gets no answer and
changes nothing. -/
theorem native_v4_echo_silent {s : StackDriven.IpState R MB}
    (reads : IpAdmissionReads (ipMem R MB) s.host (ipAdmissionView s.host))
    (h : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (room : h.header_len.val + 8 ≤ h.total_len.val) (inside : h.total_len.val ≤ p.length)
    (ended : (ipAdmissionView s.host).sends4 h.destination = false) :
    v4.echo (ipMem R MB) s.host h req p = ok s.host := by
  obtain ⟨s24, hs24, _⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := h.header_len) (y := 8#usize) (by scalar_tac))
  obtain ⟨data, hdata, _⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := i1, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice i1.val h.total_len.val ∧ sl.length = h.total_len.val - i1.val ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  obtain ⟨s4, hs4, hs4le, _⟩ := reads.addresses4
  obtain ⟨forbidden, run, _⟩ := ok_of_spec (reply_target_forbidden_spec (ipMem R MB) (ipAdmissionView s.host).config
    (s4.val.take s.host.v4_len.val) [] [] [] s.host s4 hs4 hs4le rfl h.source)
  rw [IpEffect.echo_effect _ _ _ _ _ _ hs24]
  split
  · rfl
  · rw [hi1, bind_ok, hdata, bind_ok]
    unfold IpEffect.directEchoReply
    rw [run, bind_ok]
    cases forbidden with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, reads.sends4_run, ended, bind_ok]

#print axioms native_v4_echo_from
#print axioms native_v4_echo_silent
#print axioms takenFor4_later

end StackGlue.Poll

import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.V4.Base.V4Send
import IpLayer.Lemmas.V4.Echo.WriteRoutedEchoHdr

/-! # IP layer proofs: V4 Echo

This file: `v4_echo_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- What `v4.echo` does with an ICMPv4 Echo request `w`: either the reply ring is full and
nothing is queued, or the whole host answers with `act`, owing the frames `owe`. -/
structure V4EchoPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (h : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (w : List UInt8) (link : StackBoundary.LinkCast) (t : Nat)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : v4.echo mem s.host h req p = ok h'
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now
  outcome : (s.host.icmp.len.val = s.host.icmp.count.val ∧ IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
       (∃ act owe,
          Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act owe q.paths ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe })

/-- Unconditional IPv4 ICMP Echo Request handler (`v4.echo`), covering both direct
and source-routed Echo Replies, forbidden reply targets, and no-route cases. -/
theorem v4_echo_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (h : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (w : List UInt8) (hw_eq : w = wire p.val)
    (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast) (hnl_b : link ≠ .broadcast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (hloc_d : IsLocal4 e4 h.destination)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (h8 : 8 ≤ (payload4 w).length) (hcv : ChecksumVerifies (payload4 w))
    (ht8 : byteAt (payload4 w) 0 = 8) (hc0 : byteAt (payload4 w) 1 = 0)
    (hmean_echo : icmp4Meaning (payload4 w) = some (.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8)))
    (t : Nat) :
    ∃ h', V4EchoPost mem c e4 e6 g4 g6 s q h req p w link t h' := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hmtu := hostOf_mtu4_ge_576 hinv.cfgOk
  have hicmp_sz := hinv.icmpSize
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
    specDest_choice c e4 e6 g4 g6 hinv.cfgOk w hw.1 link haddr d_m hdm
  have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) w link :=
    ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => ⟨hcv, h8, Or.inr (Or.inr (Or.inl ht8))⟩⟩
  have hno_err : ∀ e, ¬ Icmp4HasError d_m.payload e := by
    intro e he; rw [hdm_pay] at he
    cases e with
    | truncated =>
      unfold Icmp4HasError icmpType at he; rw [ht8] at he
      rw [show icmp4MinLength 8 = 8 by decide] at he
      omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [ht8] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at he; rw [ht8, hc0] at he; simp at he
    | shortQuote => unfold Icmp4HasError icmpType at he; rw [ht8] at he; simp at he
  have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; have := hw.1; omega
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
      · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)])
      · cases hdm
    · cases hdm
  obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := local4_facts c e4 e6 g4 g6 hinv.cfgOk h.destination hloc_d
  have hspec_eq : spec_c = some (destination4 w) := by
    have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, broadcastTo4_hostOf_iff]; exact hnb_d)
    have hmf_d : multicast4 (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, multicast4_natBytes]; omega)
    unfold SpecDest at hspec_c
    simp only [Bool.false_eq_true, ↓reduceIte, hbf, hmf_d, Bool.or_self] at hspec_c
    exact hspec_c
  have hspec_bv : addr4 (spec_c.getD []) = h.destination.bv := by
    rw [hspec_eq]; simp only [Option.getD_some]; rw [hdst_nb, addr4_natBytes h.destination]
  -- Helper: build `Answer4 ... .discard []` from a discard reason:
  have hdisc_ans : (v4IsThisNetwork d_m.header.src ∨ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) (v4ReplyTarget d_m)) →
      ∃ act owe, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act owe q.paths ∧
        IpInv mem c e4 e6 g4 g6 { s with host := s.host } { q with owed := q.owed ++ owe } := by
    intro hwhy
    refine ⟨.discard, [], ⟨fun _ => ⟨d_m, hdm, fun _ =>
      ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
        by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
        ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo, Or.inr ⟨rfl, Or.inr hwhy⟩⟩, rfl, rfl⟩,
      fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩,
      by have : { q with owed := q.owed ++ [] } = q := by cases q; simp
         rw [this]; exact hinv⟩
  -- Helper: given a target `tgt : U32` not forbidden, build `Ipv4HostMaySend` + `¬ directedBroadcast`:
  have hmay_send_of : ∀ (tgt : U32) (out : Ipv4Datagram),
      ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) tgt.bv →
      out.header.ttl.toNat = c.hop_limit.val →
      out.header.src = h.destination.bv → out.header.dst = tgt.bv →
      Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out ∧
      ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast out.header.dst ∧
      ¬ v4IsThisNetwork out.header.dst ∧ ¬ v4IsLoopback out.header.dst ∧
      ¬ v4IsLimitedBroadcast out.header.dst ∧ ¬ v4IsMulticast out.header.dst ∧ ¬ v4IsClassE out.header.dst := by
    intro tgt out hnf httl_o hsrc_o hdst_o
    unfold v4ReplyTargetForbidden at hnf; push Not at hnf
    obtain ⟨h0t, h127t, hlimt, hdirt, hmct, hcet⟩ := hnf
    refine ⟨⟨by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega,
      Or.inl ⟨by rw [hsrc_o]; show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 h.destination.val) = true
                 rw [local4_hostOf_iff]; exact hloc_d,
        by unfold v4IsThisNetwork; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 0; omega,
        by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e)),
        by rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
           rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1)),
        by unfold v4IsMulticast; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 28 = 14; omega⟩,
      by rw [hdst_o]; exact h0t,
      fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 127; omega,
        by rw [hdst_o]; exact h127t⟩,
      fun hc => by cases hc⟩,
      by rw [hdst_o]; exact hdirt,
      by rw [hdst_o]; exact h0t, by rw [hdst_o]; exact h127t,
      by rw [hdst_o]; exact hlimt, by rw [hdst_o]; exact hmct, by rw [hdst_o]; exact hcet⟩
  obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  by_cases hs0 : s24 = 0#u32
  · refine ⟨s.host, by unfold v4.echo; simp [hs24, hs0], rfl, rfl, Or.inr ?_⟩
    apply hdisc_ans; left
    unfold v4IsThisNetwork; rw [hsrc_dm]
    have : h.source.val / 2 ^ 24 = 0 := by rw [← hs24v, hs0]; rfl
    exact this
  have hsnz : h.source.val / 2 ^ 24 ≠ 0 := fun e => hs0 (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
  have hnsrc0 : ¬ v4IsThisNetwork d_m.header.src := by
    unfold v4IsThisNetwork; rw [hsrc_dm]; exact hsnz
  -- Slice `data = p[h.header_len + 8 .. h.total_len]`:
  have hhl_tl := hw.2.2.2.1
  have htl_le := hw.2.2.2.2.1
  have hhl60 : h.header_len.val ≤ 60 := by
    rw [hhl]; unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
    omega
  have hpay_len : (payload4 w).length = v4TotalLength w - v4HeaderLen w := by
    unfold payload4 slice; simp only [List.length_take, List.length_drop]; unfold v4HeaderLen at hhl_tl ⊢; omega
  have hhl8_le : h.header_len.val + 8 ≤ h.total_len.val := by omega
  have hpl_ge : h.total_len.val ≤ p.length := by
    have hp_len : p.length = w.length := by rw [hw_eq, wire_length]
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := h.header_len) (y := 8#usize) (by scalar_tac))
  obtain ⟨data, hdata, hdata_eq, hdata_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := i1, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice i1.val h.total_len.val ∧ sl.length = h.total_len.val - i1.val ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hdata_w : wire data.val = (payload4 w).drop 8 := by
    rw [hdata_eq, hi1v, hw_eq, hhl, htl]; unfold payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_tl hhl
    simp only [List.slice, wire_take, wire_drop, List.drop_drop, List.drop_take]
    rw [← hw_eq]; congr 1
  have hdl_eq : ((payload4 w).drop 8).length = data.length := by rw [← hdata_w, wire_length]
  -- Helper for the direct reply path (used both when `header_len = 20` and when `reverse_source_route = none`):
  have hdirect_path :
      v4ReplyTarget d_m = h.source.bv →
      (∀ out : Ipv4Datagram, out.header.dst = h.source.bv → ReturnRouteRule d_m out) →
      ∃ h', (do
        let b ← v4.reply_target_forbidden mem s.host h.source
        if b then ok s.host
        else
          let slot ← lift (core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER)
          let (i2, _) := s.host.payload_max
          let max ← lift (UScalar.cast .Usize i2)
          let most ← if max < slot then ok max else ok slot
          let room ← lift (core.num.Usize.saturating_sub most 8#usize)
          let data1 ← if Slice.len data > room then
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := room }
            else ok data
          v4.send mem s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h' ∧
      h'.limit.last = s.host.limit.last ∧ h'.now = s.host.now ∧
      ((s.host.icmp.len.val = s.host.icmp.count.val ∧ IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
       (∃ act owe,
          Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act owe q.paths ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe })) := by
    intro hrt_src hrrr_src
    obtain ⟨bforb, hbforb, hbforb_iff⟩ := ok_of_spec
      (reply_target_forbidden_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq h.source)
    cases bforb with
    | true =>
      refine ⟨s.host, by simp [hbforb], rfl, rfl, Or.inr ?_⟩
      apply hdisc_ans; right; rw [hrt_src]; exact hbforb_iff.mp rfl
    | false =>
      have hnf : ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) h.source.bv :=
        fun hf => by have := hbforb_iff.mpr hf; cases this
      let slotU : Usize := core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER
      have hslot_val : slotU.val = s.host.icmp.size.val - 20 := by
        rw [CodecMeaning.usize_sat_sub_val, hhdr4]; rfl
      let maxU : Usize := UScalar.cast .Usize s.host.payload_max.1
      have hmax_val : maxU.val = c.mtu.val - 20 := by
        rw [UScalar.cast_val_eq, hinv.pmax.1]
        have hnb : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
          cases System.Platform.numBits_eq with
          | inl h => simp [UScalarTy.numBits, h]
          | inr h => simp [UScalarTy.numBits, h]
        exact Nat.mod_eq_of_lt (by omega)
      let mostU : Usize := if maxU < slotU then maxU else slotU
      have hmost_op : (if maxU < slotU then ok maxU else ok slotU) = ok mostU := by
        dsimp only [mostU]; split_ifs <;> rfl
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
            have : roomU.val < (Slice.len data).val := hgt
            simpa [Slice.len, Slice.length, hroom_val] using this
          obtain ⟨d1, hd1, hd1_eq, hd1_len⟩ := ok_of_spec (show
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
                { «end» := roomU } ⦃ sl => sl.val = data.val.slice 0 roomU.val ∧ sl.length = roomU.val ⦄ by
            step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
          refine ⟨d1, by simp only [hgt, ↓reduceIte, hd1], by omega, ?_⟩
          simp only [show ¬ data.length ≤ c.mtu.val - 28 by omega, ↓reduceIte]
          refine ⟨?_, by omega⟩
          rw [hd1_eq, List.slice, List.drop_zero, wire_take]; exact List.take_prefix _ _
        · have hle' : data.length ≤ c.mtu.val - 28 := by
            have : ¬ (roomU.val < (Slice.len data).val) := hgt
            change ¬ roomU.val < data.length at this; omega
          exact ⟨data, by simp only [hgt, ↓reduceIte], hle', by simp only [hle', ↓reduceIte]⟩
      obtain ⟨h', hsend⟩ :=
        v4_send_spec mem c e4 e6 g4 g6 s q hinv h.destination h.source (.V4EchoReply req) data1
          (.echoReply 0 req.identifier.bv req.sequence.bv (wire data1.val)) rfl trivial
          (by have : data1.length ≤ 65535 := by omega
              have : (65563 : Nat) ≤ Usize.max := by scalar_tac
              omega)
      have hv4s := hsend.run
      have hlim' := hsend.limit
      have hnow' := hsend.now
      have hsend_res := hsend.outcome
      have hdir_run : (do
          let b ← v4.reply_target_forbidden mem s.host h.source
          if b then ok s.host
          else
            let slot ← lift (core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER)
            let (i2, _) := s.host.payload_max
            let max ← lift (UScalar.cast .Usize i2)
            let most ← if max < slot then ok max else ok slot
            let room ← lift (core.num.Usize.saturating_sub most 8#usize)
            let data1 ← if Slice.len data > room then
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := room }
              else ok data
            v4.send mem s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h' := by
        rw [hbforb, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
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
          rw [hmost_op', bind_ok, hdata1_op, bind_ok, hv4s]
      rcases hsend_res with ⟨hfail, hinv'⟩ |
        ⟨nh, f, out, _, _, _, hcar, hwhole_o, hihl_o, htos_o, htot_o, _, _, _, _, httl_o, hpr_o,
         hsrc_o, hdst_o, _, hx_o, _, hf_len, _, _, hinv'⟩
      · rcases hfail with hgt_mtu | hnone | hfull
        · omega
        · -- `hop4For = none`: exhibit pure witness `out` via `direct_echo_reply_witness`!
          obtain ⟨out, bout, hreply⟩ :=
            direct_echo_reply_witness h.destination h.source c.hop_limit req.identifier.bv req.sequence.bv (wire data1.val)
              (by rw [wire_length]; show 28 + data1.length ≤ 65535; omega)
          have henc_w := hreply.encodes
          have hwh_w := hreply.whole
          have hihl_w := hreply.header_ihl
          have htl_w := hreply.header_total_length
          have htos_w := hreply.header_tos
          have httl_w := hreply.header_ttl
          have hpr_w := hreply.header_protocol
          have hsrc_w := hreply.header_src
          have hdst_w := hreply.header_dst
          have hx_w := hreply.icmp
          obtain ⟨hmay_w, hndir_w, h0w, h127w, hlimw, hmcw, hcew⟩ :=
            hmay_send_of h.source out hnf httl_w hsrc_w hdst_w
          have hrep_w : EchoReplyFor (addr4 (spec_c.getD []))
              (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            refine ⟨⟨bout, henc_w⟩, hwh_w, by rw [httl_w]; exact hinv.cfgOk.hop_limit_pos,
              hnsrc0, h0w, h127w, hlimw, hmcw, hcew,
              0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, wire data1.val,
              by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_w, hspec_bv], hpr_w, hx_w, ?_, hrrr_src out hdst_w⟩
            rw [hihl_w, hdl_eq]
            by_cases hle : data.length ≤ c.mtu.val - 28
            · simp only [show 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
              simp only [hle, ↓reduceIte] at hdata1_rel; rw [hdata1_rel, hdata_w]
            · simp only [show ¬ 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
              simp only [hle, ↓reduceIte] at hdata1_rel
              exact ⟨by rw [← hdata_w]; exact hdata1_rel.1, by rw [htl_w, wire_length]; change 28 + data1.length = _; omega⟩
          have hnofh : ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (key4Datagram out) hop := by
            have hk_eq : key4Datagram out = ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ := by
              unfold key4Datagram; rw [hsrc_w, hdst_w, htos_w]; rfl
            rw [hk_eq]
            have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths h.destination h.source 0#u8
            rw [hnone] at hfh; exact hfh
          refine ⟨h', hdir_run, congrArg icmp.Limit.last hlim', hnow', Or.inr ⟨.reply out, [], ?_, ?_⟩⟩
          · exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
                by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
                  Or.inl ⟨out, rfl, hmay_w, hndir_w, hrep_w⟩⟩,
                Or.inr ⟨rfl, hnofh⟩, rfl⟩,
              fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
          · have : { q with owed := q.owed ++ [] } = q := by cases q; simp
            rw [this]; exact hinv'
        · -- Queue full: nothing is queued.
          exact ⟨h', hdir_run, congrArg icmp.Limit.last hlim', hnow', Or.inl ⟨hfull, hinv'⟩⟩
      · -- Reply frame `f` queued!
        obtain ⟨hmay_o, hndir_o, h0o, h127o, hlimo, hmco, hceo⟩ :=
          hmay_send_of h.source out hnf httl_o hsrc_o hdst_o
        have hrep_o : EchoReplyFor (addr4 (spec_c.getD []))
            (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
          rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
          simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
          refine ⟨⟨f.bytes, hcar.1⟩, hwhole_o, by rw [httl_o]; exact hinv.cfgOk.hop_limit_pos,
            hnsrc0, h0o, h127o, hlimo, hmco, hceo,
            0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, wire data1.val,
            by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_o, hspec_bv], hpr_o, hx_o, ?_, hrrr_src out hdst_o⟩
          rw [hihl_o, hdl_eq]
          by_cases hle : data.length ≤ c.mtu.val - 28
          · simp only [show 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
            simp only [hle, ↓reduceIte] at hdata1_rel; rw [hdata1_rel, hdata_w]
          · simp only [show ¬ 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
            simp only [hle, ↓reduceIte] at hdata1_rel
            exact ⟨by rw [← hdata_w]; exact hdata1_rel.1, by rw [htot_o, hdata1_rel.2]; omega⟩
        refine ⟨h', hdir_run, congrArg icmp.Limit.last hlim', hnow', Or.inr ⟨.reply out, [f], ?_, hinv'⟩⟩
        exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
          ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
            by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
            ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
              Or.inl ⟨out, rfl, hmay_o, hndir_o, hrep_o⟩⟩,
            Or.inl ⟨Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
              simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
              omega⟩, fun h => by cases h⟩, rfl⟩,
          fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
  -- Now dispatch `h.header_len > 20` vs `h.header_len = 20`:
  by_cases hgt20 : h.header_len > v4.HEADER
  · have hhl_le_p : h.header_len.val ≤ p.length := by omega
    have h20 : (v4.HEADER).val = 20 := by rw [hhdr4]; rfl
    have h20_le : 20 ≤ h.header_len.val := by
      rw [hhl]; unfold v4HeaderLen; have := hw.2.2.1; omega
    obtain ⟨opts, hopts, hopts_eq, hopts_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
          { start := v4.HEADER, «end» := h.header_len } ⦃ sl =>
          sl.val = p.val.slice 20 h.header_len.val ∧ sl.length = h.header_len.val - 20 ⦄ by
      rw [hhdr4]; step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hopts_w : wire opts.val = slice w 20 (v4HeaderLen w - 20) := by
      rw [hopts_eq, hhl]; unfold slice List.slice; rw [wire_take, wire_drop, ← hw_eq]
    obtain ⟨orsr, horsr, hrsr_spec⟩ := ok_of_spec
      (reverse_source_route_spec w hw hclean d_m hdm h.source hsrc opts hopts_w)
    cases orsr with
    | none =>
      obtain ⟨hrt_src, hrrr_src⟩ := hrsr_spec
      obtain ⟨h', hdir_run, hlim', hnow', hres⟩ := hdirect_path hrt_src hrrr_src
      refine ⟨h', { run := ?_, limit_last := hlim', now_kept := hnow', outcome := hres }⟩
      unfold v4.echo; simp only [hs24, hs0, hi1, hdata, hgt20, hopts, horsr, ↓reduceIte, bind_ok]
      exact hdir_run
    | some rtuple =>
      rcases rtuple with ⟨opt_kind, dst, hops, cnt⟩
      obtain ⟨hk_sr, hcnt_pos_r, hcnt_le9_r, hrt_dst, hrrr_dst⟩ := hrsr_spec
      obtain ⟨bforb, hbforb, hbforb_iff⟩ := ok_of_spec
        (reply_target_forbidden_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq dst)
      cases bforb with
      | true =>
        refine ⟨s.host, { run := ?_, limit_last := rfl, now_kept := rfl, outcome := Or.inr ?_ }⟩
        · unfold v4.echo; simp only [hs24, hs0, hi1, hdata, hgt20, hopts, horsr, ↓reduceIte, bind_ok]
          change (do let b ← v4.reply_target_forbidden mem s.host dst; if b = true then ok s.host else _) = ok s.host
          simp only [hbforb, ↓reduceIte, bind_ok]
        · apply hdisc_ans; right; rw [hrt_dst]; exact hbforb_iff.mp rfl
      | false =>
        have hnf : ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) dst.bv :=
          fun hf => by have := hbforb_iff.mpr hf; cases this
        let route : v4.ReturnRoute := { opt_kind := opt_kind, dst := dst, hops := hops, count := cnt }
        obtain ⟨h', hroute⟩ :=
          send_echo_with_route_spec mem c e4 e6 g4 g6 s q hinv hcnt_pos h.destination route
            hk_sr hcnt_pos_r hcnt_le9_r req data
        have hsend_r := hroute.run
        have hlim' := hroute.limit_last
        have hnow' := hroute.now_kept
        have hres_r := hroute.outcome
        have hecho_run : v4.echo mem s.host h req p = ok h' := by
          unfold v4.echo
          simp only [hs24, hs0, hi1, hdata, hgt20, hopts, horsr, ↓reduceIte, bind_ok]
          change (do let b ← v4.reply_target_forbidden mem s.host dst; if b = true then ok s.host else v4.send_echo_with_route mem s.host h.destination route req data) = ok h'
          simp only [hbforb, Bool.false_eq_true, ↓reduceIte, bind_ok]
          exact hsend_r
        let hdr_len := 20 + (4 + cnt.val * 4)
        let room := c.mtu.val - hdr_len - 8
        rcases hres_r with ⟨hnone, rfl⟩ | ⟨hfull, rfl⟩ |
          ⟨nh, f, out, pay_w, _, hfle, _, hcar, hwh_o, hihl_o, htos_o, htot_o, httl_o, hpr_o,
           hsrc_o, hdst_o, hx_o, hpay_rel, hopt_mem, _, hinv'⟩
        · -- `hop4For = none`: exhibit pure witness `out` via `route_echo_reply_witness`!
          let pay_w : Bytes := (wire data.val).take room
          have hpay_len_w : pay_w.length ≤ room := by simp [pay_w]
          have h9_hops : hops.val.length = 9 := hops.property.trans (by rfl)
          obtain ⟨out, bout, hreply⟩ :=
            route_echo_reply_witness h.destination opt_kind hk_sr dst (hops.val.take cnt.val)
              (by rw [List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; exact hcnt_pos_r)
              (by rw [List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; exact hcnt_le9_r)
              c.hop_limit req.identifier.bv req.sequence.bv pay_w
              (by rw [List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; omega)
          have henc_w := hreply.encodes
          have hwh_w := hreply.whole
          have hihl_w := hreply.header_ihl
          have htl_w := hreply.header_total_length
          have htos_w := hreply.header_tos
          have httl_w := hreply.header_ttl
          have hpr_w := hreply.header_protocol
          have hsrc_w := hreply.header_src
          have hdst_w := hreply.header_dst
          have hx_w := hreply.icmp
          have hopt_w := hreply.route_option
          obtain ⟨hmay_w, hndir_w, h0w, h127w, hlimw, hmcw, hcew⟩ :=
            hmay_send_of dst out hnf httl_w hsrc_w hdst_w
          have hihl_mul : out.header.ihl.toNat * 4 = hdr_len := by
            rw [hihl_w, List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; dsimp only [hdr_len]; omega
          have hrep_w : EchoReplyFor (addr4 (spec_c.getD []))
              (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            refine ⟨⟨bout, henc_w⟩, hwh_w, by rw [httl_w]; have := hinv.cfgOk.hop_limit_pos; omega,
              hnsrc0, h0w, h127w, hlimw, hmcw, hcew,
              0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, pay_w,
              by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_w, hspec_bv], hpr_w, hx_w, ?_, hrrr_dst out hdst_w hopt_w⟩
            rw [hihl_mul, hdl_eq]
            by_cases hle : data.length ≤ room
            · simp only [show hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              dsimp only [pay_w]; rw [List.take_of_length_le (by rw [wire_length]; exact hle), hdata_w]
            · simp only [show ¬ hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              refine ⟨by dsimp only [pay_w]; rw [← hdata_w]; exact List.take_prefix _ _, ?_⟩
              rw [htl_w, List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]
              simp only [pay_w, List.length_take, wire_length]
              have hmin_r : min room data.length = room := Nat.min_eq_left (by omega)
              rw [hmin_r]; dsimp only [room, hdr_len]; omega
          have hnofh : ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (key4Datagram out) hop := by
            have hk_eq : key4Datagram out = ⟨false, natBytes 4 h.destination.val, natBytes 4 dst.val, 0⟩ := by
              unfold key4Datagram; rw [hsrc_w, hdst_w, htos_w]; rfl
            rw [hk_eq]
            have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths h.destination dst 0#u8
            rw [hnone] at hfh; exact hfh
          refine ⟨s.host, hecho_run, hlim', hnow', Or.inr ⟨.reply out, [], ?_, ?_⟩⟩
          · exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
                by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
                  Or.inl ⟨out, rfl, hmay_w, hndir_w, hrep_w⟩⟩,
                Or.inr ⟨rfl, hnofh⟩, rfl⟩,
              fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
          · have : { q with owed := q.owed ++ [] } = q := by cases q; simp
            rw [this]; exact hinv
        · exact ⟨s.host, hecho_run, hlim', hnow', Or.inl ⟨hfull, hinv⟩⟩
        · -- Source-routed reply frame `f` queued!
          obtain ⟨hmay_o, hndir_o, h0o, h127o, hlimo, hmco, hceo⟩ :=
            hmay_send_of dst out hnf httl_o hsrc_o hdst_o
          have hihl_mul : out.header.ihl.toNat * 4 = hdr_len := by
            rw [hihl_o]; dsimp only [route, hdr_len]; omega
          have hrep_o : EchoReplyFor (addr4 (spec_c.getD []))
              (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            refine ⟨⟨f.bytes, hcar.1⟩, hwh_o, by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega,
              hnsrc0, h0o, h127o, hlimo, hmco, hceo,
              0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, pay_w,
              by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_o, hspec_bv], hpr_o, hx_o, ?_, hrrr_dst out hdst_o hopt_mem⟩
            rw [hihl_mul, hdl_eq]
            by_cases hle : data.length ≤ room
            · simp only [show hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              have hle' : data.length ≤ c.mtu.val - (20 + (4 + route.count.val * 4)) - 8 := hle
              simp only [hle', ↓reduceIte] at hpay_rel; rw [hpay_rel, hdata_w]
            · simp only [show ¬ hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              have hle' : ¬ data.length ≤ c.mtu.val - (20 + (4 + route.count.val * 4)) - 8 := hle
              simp only [hle', ↓reduceIte] at hpay_rel
              exact ⟨by rw [← hdata_w]; exact hpay_rel.1, by rw [htot_o, hpay_rel.2]; dsimp only [route, room, hdr_len]; omega⟩
          refine ⟨h', { run := hecho_run, limit_last := hlim', now_kept := hnow', outcome := Or.inr ⟨.reply out, [f], ?_, hinv'⟩ }⟩
          exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
              by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
                Or.inl ⟨out, rfl, hmay_o, hndir_o, hrep_o⟩⟩,
              Or.inl ⟨Or.inl ⟨f, rfl, hcar, by
                rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
                simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
                exact hfle⟩, fun h => by cases h⟩, rfl⟩,
            fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
  · -- `h.header_len = 20`: no IPv4 options at all!
    have hhl20 : v4HeaderLen w = 20 := by
      have : h.header_len.val ≤ 20 := by
        have : ¬ (20 < h.header_len.val) := by intro hc; exact hgt20 (by rw [hhdr4]; scalar_tac)
        omega
      have : 20 ≤ v4HeaderLen w := by unfold v4HeaderLen; have := hw.2.2.1; omega
      omega
    have hno_opts : d_m.header.options = [] := by
      unfold ipv4Meaning at hdm; dsimp only at hdm
      rw [hhl20] at hdm
      simp only [Nat.sub_self, slice, List.take_zero, frameIpv4Options, interpretAll] at hdm
      split at hdm
      · injection hdm with hd; subst hd; rfl
      · cases hdm
    have hrt_src : v4ReplyTarget d_m = h.source.bv := by unfold v4ReplyTarget; rw [hno_opts, hsrc_dm]; rfl
    have hrrr_src : ∀ out : Ipv4Datagram, out.header.dst = h.source.bv → ReturnRouteRule d_m out := by
      intro out hout; unfold ReturnRouteRule; rw [hno_opts, hsrc_dm]; exact hout
    obtain ⟨h', hdir_run, hlim', hnow', hres⟩ := hdirect_path hrt_src hrrr_src
    refine ⟨h', { run := ?_, limit_last := hlim', now_kept := hnow', outcome := hres }⟩
    unfold v4.echo; simp only [hs24, hs0, hi1, hdata, hgt20, ↓reduceIte, bind_ok]
    exact hdir_run

end IpLayerV4

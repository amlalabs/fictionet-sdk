import IpLayerV4Echo
import IpLayerRedirect
import IpLayerFrontFitting

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

open scoped Classical

/-- With nothing owed, `Icmp::reroute4` changes nothing. -/
theorem reroute4_nil {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (src dst : U32) (tos : U8) (gw : U32)
    (h : q.len.val = 0) :
    icmp.Icmp.reroute4 mem q src dst tos gw = ok q := by
  unfold icmp.Icmp.reroute4
  rw [icmp.Icmp.reroute4_loop]
  have : ¬ (0#usize < q.len) := by scalar_tac
  simp [this]

theorem handle_redirect_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (sender : U32) (hsender : sender.val = v4Src w)
    (msg : Slice U8) (hmsg : wire msg.val = payload4 w)
    (h8 : 8 ≤ msg.length) (hcv : ChecksumVerifies (payload4 w))
    (ht5 : byteAt (payload4 w) 0 = 5) (t : Nat) :
    ∃ h', v4.handle_redirect mem s.host sender msg = ok h' ∧
      ∃ act st' owed',
        Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act [] st' ∧
        Rerouted (hostOf c e4 e6 g4 g6) st' q.owed owed' ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' } ∧
        h'.limit.last = s.host.limit.last ∧
        h'.now = s.host.now := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
    specDest_choice c e4 e6 g4 g6 hinv.cfgOk w hw.1 link haddr d_m hdm
  have hmlen : (payload4 w).length = msg.length := by rw [← hmsg, wire_length]
  have hbyte : ∀ i (hi : i < msg.length), byteAt (payload4 w) i = (msg.val[i]'(by simpa [Slice.length] using hi)).val := by
    intro i hi
    rw [← hmsg, byteAt_wire msg.val i (by simpa [Slice.length] using hi)]
  have hdm_src : d_m.header.src = addr4 (source4 w) := by
    obtain ⟨d', _, hdm', _, _, _, hsrc'⟩ := meaning4 w hw hclean.1
    have : d' = d_m := Option.some.inj (hdm'.symm.trans hdm)
    rw [← this, hsrc']
  have hsrc_nb : source4 w = natBytes 4 sender.val := by
    have h4 : (source4 w).length = 4 := by simp [source4, slice]; have := hw.1; omega
    rw [← natBytes_addr4 (source4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (source4 w) 0 4 = sender.val := by
      rw [hsender]; unfold source4 v4Src be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt sender)]
  have hdisc : ((∀ e, ¬ Icmp4HasError d_m.payload e) →
      ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act [] q.paths) →
      ∃ act st' owed', Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act [] st' ∧
        Rerouted (hostOf c e4 e6 g4 g6) st' q.owed owed' ∧
        IpInv mem c e4 e6 g4 g6 { s with host := s.host } { q with paths := st', owed := owed' } ∧
        s.host.limit.last = s.host.limit.last ∧ s.host.now = s.host.now := by
    intro hok_noerr
    by_cases herr : ∃ e, Icmp4HasError d_m.payload e
    · refine ⟨.discard, q.paths, q.owed, ⟨fun _ => ⟨d_m, hdm, fun hno => False.elim (by obtain ⟨e, he⟩ := herr; exact hno e he),
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩, rerouted_refl _ _ _, hinv, rfl, rfl⟩
    · push Not at herr
      obtain ⟨act, hans⟩ := hok_noerr (fun e => herr e)
      exact ⟨act, q.paths, q.owed, hans, rerouted_refl _ _ _, hinv, rfl, rfl⟩
  -- Helper to produce `Icmp4HasError` witness directly:
  have herr_disc : (∃ e, Icmp4HasError (payload4 w) e) →
      ∃ act st' owed', Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act [] st' ∧
        Rerouted (hostOf c e4 e6 g4 g6) st' q.owed owed' ∧
        IpInv mem c e4 e6 g4 g6 { s with host := s.host } { q with paths := st', owed := owed' } ∧
        s.host.limit.last = s.host.limit.last ∧ s.host.now = s.host.now := by
    intro ⟨e, he⟩
    refine ⟨.discard, q.paths, q.owed, ⟨fun _ => ⟨d_m, hdm, fun hno => False.elim (hno e (by rw [hdm_pay]; exact he)),
      fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩, rerouted_refl _ _ _, hinv, rfl, rfl⟩
  by_cases hlt28 : Slice.len msg < 28#usize
  · refine ⟨s.host, by unfold v4.handle_redirect; simp [hlt28], ?_⟩
    apply herr_disc
    refine ⟨.shortQuote, ?_⟩
    unfold Icmp4HasError icmpType; dsimp only
    have hlt28_m : msg.length < 28 := by scalar_tac
    have h8_p : 8 ≤ (payload4 w).length := by omega
    have hq_len : ((payload4 w).drop 8).length = msg.length - 8 := by rw [List.length_drop, hmlen]
    rw [ht5]
    refine ⟨by decide, h8_p, ?_⟩
    simp only [show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega,
      ↓reduceIte]
    rw [hq_len]; exact lt_of_lt_of_le (by omega) (le_max_left 20 _)
  have hge28 : 28 ≤ msg.length := by scalar_tac
  obtain ⟨code, hcode, hcodev⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
  have hcode_b : byteAt (payload4 w) 1 = code.val := by rw [hbyte 1 (by omega), hcodev]
  by_cases hcode3 : code > 3#u8
  · refine ⟨s.host, by unfold v4.handle_redirect; simp only [hlt28, hcode, hcode3, ↓reduceIte, bind_ok], ?_⟩
    have hcgt3 : 3 < code.val := by scalar_tac
    have hmean5_gt : icmp4Meaning d_m.payload = some (.redirect code.bv (BitVec.ofNat 32 (be32 (payload4 w) 4)) ((payload4 w).drop 8)) := by
      rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
      rw [ht5, hcode_b]
      have hc_bv : BitVec.ofNat 8 code.val = code.bv :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt code)]; rfl)
      rw [hc_bv]
      simp [show ¬ (payload4 w).length < 8 by omega]
    exact hdisc (fun hnoerr => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
      ⟨.redirect code.bv (BitVec.ofNat 32 (be32 (payload4 w) 4)) ((payload4 w).drop 8), spec_c, hmean5_gt, hspec_c, false, none, none, 0, 0,
        ⟨hown_c, hdst_c, hmean5_gt, Or.inr (Or.inr ⟨Or.inr (by simp; omega), rfl⟩)⟩, rfl, rfl⟩,
      fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
  have hcode_le3 : code.val ≤ 3 := by scalar_tac
  obtain ⟨g0, hg0, hg0v⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
  obtain ⟨g1, hg1, hg1v⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
  obtain ⟨g2, hg2, hg2v⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
  obtain ⟨g3, hg3, hg3v⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
  let gw : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [g0, g1, g2, g3])
  have hgw_val : gw.val = be32 (payload4 w) 4 := by
    have h1 := u32_from_be_bytes_val (Array.make 4#usize [g0, g1, g2, g3])
    change gw.val = _ at h1
    rw [h1, Array.make_val]; unfold be32 beNat
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
    rw [hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega),
      hg0v, hg1v, hg2v, hg3v]
    simp [byteAt, wire]
  obtain ⟨qs, hqs, hqs_eq, hqs_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) msg { start := 8#usize } ⦃ sl =>
        sl.val = msg.val.drop 8 ∧ sl.length = msg.length - 8 ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hqs_w : wire qs.val = (payload4 w).drop 8 := by rw [hqs_eq, ← hmsg, wire_drop]
  have hqs_20 : 20 ≤ qs.length := by omega
  have hqs_byte : ∀ i (hi : i < qs.length), byteAt ((payload4 w).drop 8) i =
      (qs.val[i]'(by simpa [Slice.length] using hi)).val := by
    intro i hi
    rw [← hqs_w, byteAt_wire qs.val i (by simpa [Slice.length] using hi)]
  obtain ⟨qb0, hqb0, hqb0v⟩ := slice_idx_ok qs 0#usize 0 rfl (by omega)
  obtain ⟨qver, hqver, hqverv⟩ := ok_of_spec (show qb0 >>> 4#i32 ⦃ v => v.val = qb0.val >>> 4 ⦄ by
    step as ⟨v, hv, _⟩; exact hv)
  have hqver_w : qver.val = v4Version ((payload4 w).drop 8) := by
    rw [hqverv, Nat.shiftRight_eq_div_pow]; unfold v4Version; rw [hqs_byte 0 (by omega), hqb0v]
  have hqihl_w : (qb0 &&& 15#u8).val = v4Ihl ((payload4 w).drop 8) := by
    rw [UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold v4Ihl; rw [hqs_byte 0 (by omega), hqb0v]
  have hqihl_lt16 : (UScalar.cast .Usize (qb0 &&& 15#u8) : Usize).val < 16 := by
    rw [U8.cast_Usize_val_eq, hqihl_w]; unfold v4Ihl; have := Ipv4Decode.byteAt_lt ((payload4 w).drop 8) 0; omega
  obtain ⟨qhl, hqhl, hqhlv⟩ := ok_of_spec (Usize.mul_spec (x := UScalar.cast .Usize (qb0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  have hqhl_w : qhl.val = v4HeaderLen ((payload4 w).drop 8) := by
    rw [hqhlv, U8.cast_Usize_val_eq, hqihl_w]; rfl
  have hq_len_w : ((payload4 w).drop 8).length = qs.length := by rw [← hqs_w, wire_length]
  have hmean5 : icmp4Meaning d_m.payload = some (.redirect code.bv gw.bv ((payload4 w).drop 8)) := by
    rw [hdm_pay]
    unfold icmp4Meaning icmp4MinLength icmpType icmpCode
    rw [ht5, hcode_b, ← hgw_val]
    have hc_bv : BitVec.ofNat 8 code.val = code.bv :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt code)]; rfl)
    have hgw_bv : BitVec.ofNat 32 gw.val = gw.bv :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt gw)]; rfl)
    rw [hc_bv, hgw_bv]
    simp [show ¬ (payload4 w).length < 8 by omega]
  -- Helper step to unwrap `v4.handle_redirect` down to the quote check:
  have hpre_eq : v4.handle_redirect mem s.host sender msg =
      (if (((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)
       then ok s.host
       else do
         let b ← v4.on_arrival_net mem s.host gw
         if b then
           let q_tos ← Slice.index_usize qs 1#usize
           let i13 ← Slice.index_usize qs 12#usize
           let i14 ← Slice.index_usize qs 13#usize
           let i15 ← Slice.index_usize qs 14#usize
           let i16 ← Slice.index_usize qs 15#usize
           let q_src ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i13, i14, i15, i16]))
           let i17 ← Slice.index_usize qs 16#usize
           let i18 ← Slice.index_usize qs 17#usize
           let i19 ← Slice.index_usize qs 18#usize
           let i20 ← Slice.index_usize qs 19#usize
           let q_dst ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i17, i18, i19, i20]))
           let b1 ← Host.is_direct4 mem s.host q_src q_dst
           if b1 then ok s.host
           else
             let o ← Host.next_hop4_for_at mem s.host q_src q_dst q_tos s.host.now
             match o with
             | none => ok s.host
             | some hop =>
               if hop != sender then ok s.host
               else do
                 let i21 ←
                   redirStage1 mem s.host q_src q_dst q_tos
                 let i22 ← icmp.Icmp.reroute4 mem i21 q_src q_dst q_tos gw
                 ok { s.host with
                   last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
                   redirect4_src := q_src, redirect4_dst := q_dst, redirect4_tos := q_tos,
                   redirect4_set := true, redirect4_gw := gw }
         else ok s.host) := by
    unfold v4.handle_redirect
    simp only [hlt28, hcode, hcode3, hg0, hg1, hg2, hg3, hqs, hqb0, hqver, hqhl, lift, bind_ok, ↓reduceIte, gw]
    rfl
  by_cases hbadq : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = true
  · refine ⟨s.host, by rw [hpre_eq]; simp only [hbadq, ↓reduceIte], ?_⟩
    simp only [Bool.or_eq_true] at hbadq
    rcases hbadq with ((h1 | h2) | h3) | h4
    · exfalso; have : qs.length < 20 := by scalar_tac
      omega
    · -- `qver ≠ 4` -> `quotedProtocol = none`!
      have hne4 : v4Version ((payload4 w).drop 8) ≠ 4 := fun h => by
        have : qver = 4#u8 := UScalar.eq_of_val_eq (by rw [hqver_w, h]; rfl)
        simp [this] at h2
      have hqp_none : quotedProtocol ((payload4 w).drop 8) = none := by unfold quotedProtocol; simp [hne4]
      exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
        ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
          ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inr ⟨Or.inl hqp_none, rfl⟩)⟩, rfl, rfl⟩,
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
    · -- `qihl < 5` -> `quotedProtocol = none`!
      have hlt5 : v4Ihl ((payload4 w).drop 8) < 5 := by
        have : (qb0 &&& 15#u8).val < 5 := by scalar_tac
        omega
      have hqp_none : quotedProtocol ((payload4 w).drop 8) = none := by
        unfold quotedProtocol; simp [show ¬ v4Ihl ((payload4 w).drop 8) ≥ 5 by omega]
      exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
        ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
          ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inr ⟨Or.inl hqp_none, rfl⟩)⟩, rfl, rfl⟩,
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
    · -- `qs.length < qhl` -> `Icmp4HasError .shortQuote`!
      apply herr_disc
      refine ⟨.shortQuote, ?_⟩
      unfold Icmp4HasError icmpType; dsimp only
      have hlt_hl : ((payload4 w).drop 8).length < v4HeaderLen ((payload4 w).drop 8) := by
        have : qs.length < qhl.val := by scalar_tac
        omega
      rw [ht5]
      refine ⟨by decide, by omega, ?_⟩
      simp only [show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega,
        ↓reduceIte]
      exact lt_of_lt_of_le hlt_hl (le_max_right 20 _)
  -- Valid quote header: `qs.length ≥ 20`, `qver = 4`, `qihl ≥ 5`, `qs.length ≥ qhl`!
  have hbadq_f : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = false :=
    Bool.eq_false_iff.mpr hbadq
  simp only [Bool.or_eq_true, not_or] at hbadq
  have hv4_q : v4Version ((payload4 w).drop 8) = 4 := by
    have : qver = 4#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hbadq.1.1.2)
    rw [← hqver_w, this]; rfl
  have hihl5_q : 5 ≤ v4Ihl ((payload4 w).drop 8) := by
    have : ¬ (qb0 &&& 15#u8).val < 5 := fun h => hbadq.1.2 (by scalar_tac)
    omega
  have hqp_some : quotedProtocol ((payload4 w).drop 8) ≠ none := by
    unfold quotedProtocol
    have hc1 : ((payload4 w).drop 8).length ≥ 20 := by omega
    simp only [hc1, hv4_q, hihl5_q, and_self, ↓reduceIte]
    intro h; cases h
  obtain ⟨bon, hbon, hbon_spec⟩ := ok_of_spec
    (on_arrival_net_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq gw)
  cases bon with
  | false =>
    refine ⟨s.host, by rw [hpre_eq, hbadq_f]; simp [hbon], ?_⟩
    have hnot_arr := hbon_spec rfl
    exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
      ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
        ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inl (by
          dsimp only; rw [UScalar.bv_toNat]; exact hnot_arr), rfl⟩)⟩, rfl, rfl⟩,
      fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
  | true =>
    obtain ⟨qtos, hqtos, hqtosv⟩ := slice_idx_ok qs 1#usize 1 rfl (by omega)
    obtain ⟨s0, hs0, hs0v⟩ := slice_idx_ok qs 12#usize 12 rfl (by omega)
    obtain ⟨s1, hs1, hs1v⟩ := slice_idx_ok qs 13#usize 13 rfl (by omega)
    obtain ⟨s2, hs2, hs2v⟩ := slice_idx_ok qs 14#usize 14 rfl (by omega)
    obtain ⟨s3, hs3, hs3v⟩ := slice_idx_ok qs 15#usize 15 rfl (by omega)
    obtain ⟨d0, hd0, hd0v⟩ := slice_idx_ok qs 16#usize 16 rfl (by omega)
    obtain ⟨d1, hd1, hd1v⟩ := slice_idx_ok qs 17#usize 17 rfl (by omega)
    obtain ⟨d2, hd2, hd2v⟩ := slice_idx_ok qs 18#usize 18 rfl (by omega)
    obtain ⟨d3, hd3, hd3v⟩ := slice_idx_ok qs 19#usize 19 rfl (by omega)
    let qsrc : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [s0, s1, s2, s3])
    let qdst : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [d0, d1, d2, d3])
    have hqtos_w : v4Tos ((payload4 w).drop 8) = qtos.val := by
      unfold v4Tos; rw [hqs_byte 1 (by omega), hqtosv]
    have hqsrc_w : source4 ((payload4 w).drop 8) = natBytes 4 qsrc.val := by
      have hqsv : qsrc.val = be32 ((payload4 w).drop 8) 12 := by
        have h1 := u32_from_be_bytes_val (Array.make 4#usize [s0, s1, s2, s3])
        change qsrc.val = _ at h1; rw [h1, Array.make_val]; unfold be32 beNat
        rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
        rw [hqs_byte 12 (by omega), hqs_byte 13 (by omega), hqs_byte 14 (by omega), hqs_byte 15 (by omega),
          hs0v, hs1v, hs2v, hs3v]
        simp [byteAt, wire]
      have h4 : (source4 ((payload4 w).drop 8)).length = 4 := by simp [source4, slice]; omega
      rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (source4 ((payload4 w).drop 8)) 0 4 = qsrc.val := by
        rw [hqsv]; unfold source4 be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt qsrc)]
    have hqdst_v : v4Dst ((payload4 w).drop 8) = qdst.val := by
      have hqdv : qdst.val = be32 ((payload4 w).drop 8) 16 := by
        have h1 := u32_from_be_bytes_val (Array.make 4#usize [d0, d1, d2, d3])
        change qdst.val = _ at h1; rw [h1, Array.make_val]; unfold be32 beNat
        rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
        rw [hqs_byte 16 (by omega), hqs_byte 17 (by omega), hqs_byte 18 (by omega), hqs_byte 19 (by omega),
          hd0v, hd1v, hd2v, hd3v]
        simp [byteAt, wire]
      exact hqdv.symm
    have hqdst_bv : (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat = qdst.val := by
      rw [hqdst_v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt qdst)]
    let kq : PathKey := ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩
    obtain ⟨bdir, hbdir, hbdir_eq⟩ := ok_of_spec
      (is_direct4_spec mem s.host e6 g4 g6 s4 hs4 hs4le qsrc qdst)
    rw [hinv.cfgEq, hs4eq] at hbdir_eq
    have hstep_dir : v4.handle_redirect mem s.host sender msg =
        (if bdir then ok s.host
         else do
           let o ← Host.next_hop4_for_at mem s.host qsrc qdst qtos s.host.now
           match o with
           | none => ok s.host
           | some hop =>
             if hop != sender then ok s.host
             else do
               let i21 ←
                 redirStage1 mem s.host qsrc qdst qtos
               let i22 ← icmp.Icmp.reroute4 mem i21 qsrc qdst qtos gw
               ok { s.host with
                 last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
                 redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
                 redirect4_set := true, redirect4_gw := gw }) := by
      rw [hpre_eq, hbadq_f]
      simp only [Bool.false_eq_true, ↓reduceIte, hbon, hqtos, hs0, hs1, hs2, hs3,
        hd0, hd1, hd2, hd3, hbdir, lift, bind_ok, qsrc, qdst]
    cases bdir with
    | true =>
      -- Direct destination: `¬ RedirectAcceptable4`, so `.updateRoute` with `st' = q.paths` satisfies `Answer4`!
      refine ⟨s.host, by rw [hstep_dir]; rfl, ?_⟩
      exact hdisc (fun hnoerr => ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv
          (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
        ⟨fun _ => ⟨d_m, hdm, fun _ =>
          ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
            ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩,
            rfl, ⟨fun hacc => (by
              exfalso
              have hdt := hacc.2.2.1
              dsimp only at hdt
              rw [hqsrc_w, hqdst_bv] at hdt
              change direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false at hdt
              rw [← hbdir_eq] at hdt; cases hdt),
              fun _ => Or.inl rfl⟩⟩,
          fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩,
          fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
            unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩⟩)
    | false =>
      obtain ⟨ohop, hohop, hohop_eq⟩ := ok_of_spec
        (next_hop4_for_at_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 qsrc qdst qtos s.host.now)
      rw [hinv.cfgEq, hs4eq] at hohop_eq
      cases ohop with
      | none =>
        refine ⟨s.host, by rw [hstep_dir]; simp [hohop], ?_⟩
        have hnofh : ¬ FirstHop (hostOf c e4 e6 g4 g6) q.paths kq (natBytes 4 sender.val) := by
          rw [firstHop4_iff_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths]
          rintro ⟨y, hy, _⟩; rw [← hohop_eq] at hy; cases hy
        exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
          ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
            ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inr (by
              dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, hdm_src, hsrc_nb, addr4_natBytes sender, UScalar.bv_toNat]
              exact hnofh), rfl⟩)⟩, rfl, rfl⟩,
          fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
      | some hop =>
        by_cases hne : hop != sender
        · refine ⟨s.host, by rw [hstep_dir]; simp only [hohop, bind_ok, hne, Bool.false_eq_true, ↓reduceIte], ?_⟩
          have hhop_ne : hop ≠ sender := bne_iff_ne.mp hne
          have hnofh : ¬ FirstHop (hostOf c e4 e6 g4 g6) q.paths kq (natBytes 4 sender.val) := by
            rw [firstHop4_iff_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths]
            rintro ⟨y, hy, hnb⟩
            rw [← hohop_eq] at hy; injection hy with hy; subst hy
            exact hhop_ne (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hnb.symm))
          exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inr (by
                dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, hdm_src, hsrc_nb, addr4_natBytes sender, UScalar.bv_toNat]
                exact hnofh), rfl⟩)⟩, rfl, rfl⟩,
            fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
        · -- Matching sender: update the Redirect cache!
          have hndir_f : direct4 (hostOf c e4 [] [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := by
            rw [← direct4_indep c e4 e6 g4 g6]; exact hbdir_eq.symm
          obtain ⟨i21, i22, back, hrun1, hrun2, hc22, hsz22, howes22, hok22⟩ :=
            redirect_apply mem c e4 e6 g4 g6 s q hinv qsrc qdst qtos gw hndir_f
          let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb :=
            { s.host with
              last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
              redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
              redirect4_set := true, redirect4_gw := gw }
          let st' : HostPaths := { q.paths with routes := [⟨kq, natBytes 4 gw.val⟩] }
          let owed' : List StackBoundary.Frame := q.owed.map
            (redirFrame back ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ (natBytes 4 gw.val))
          have hp' : PathsInv c (redirOf h') st' := by
            refine ⟨hinv.paths.1, hinv.paths.2.1, ?_, ?_⟩
            · intro e he
              simp only [st', List.mem_singleton] at he; subst he
              exact ⟨fun hc => (by cases hc), fun _ => Or.inl ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl⟩⟩
            · intro rs rd rt rg hro
              simp only [redirOf, h', ↓reduceIte, Option.some.injEq] at hro
              have hrs : qsrc = rs := congrArg Prod.fst hro
              have hrd : qdst = rd := congrArg (fun x => x.2.1) hro
              have hrt : qtos = rt := congrArg (fun x => x.2.2.1) hro
              have hrg : gw = rg := congrArg (fun x => x.2.2.2) hro
              subst hrs; subst hrd; subst hrt; subst hrg
              have hgw4_ne0 : c.gateway4 ≠ 0#u32 := by
                intro hgw0
                have hdir_f : direct4 (hostOf c e4 [] [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := hndir_f
                unfold hop4For at hohop_eq
                rw [hdir_f] at hohop_eq
                cases hro0 : redirOf s.host with
                | none => rw [hro0] at hohop_eq; simp [hgw0] at hohop_eq
                | some q0 => rcases q0 with ⟨a, b, d, g⟩; exact (hinv.paths.2.2.2 a b d g hro0).1 hgw0
              exact ⟨hgw4_ne0, by simp [HostPaths.route, st', kq]⟩
          have hredir_h' : redirOf h' = some (qsrc, qdst, qtos, gw) := by simp [redirOf, h']
          have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' } :=
            { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
              pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
              groups4 := hinv.groups4, groups6 := hinv.groups6,
              last4 := fun _ _ hc => by simp [h'] at hc,
              last4Redir := fun _ => rfl,
              last6 := hinv.last6, reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
              owed := howes22,
              icmpCountHalf := by simpa [h', hc22] using hinv.icmpCountHalf,
              icmpSize := by simpa [h', hsz22] using hinv.icmpSize,
              owedOk := fun f' hf' => by
                obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
                rw [hredir_h']
                exact hok22 f hf,
              limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hp',
              sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults,
              frozen := hinv.frozen_of rfl rfl rfl (by simp [h', hc22]) rfl, sound := hinv.sound,
              v4Live := hinv.v4Live,
              pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4 }
          have hred_ok : Redirected q.paths (source4 w) kq (natBytes 4 gw.val) st' :=
            ⟨by simp [HostPaths.route, st'], fun e he => Or.inr (by simpa [st'] using he), rfl, rfl, Or.inl rfl⟩
          have hrerouted : Rerouted (hostOf c e4 e6 g4 g6) st' q.owed owed' := by
            refine rerouted_map _ _ _ _ (fun f hf => ?_)
            refine ⟨by rw [redirFrame_bytes], by rw [redirFrame_tos], Or.inr ?_⟩
            have hfh := ((hok22 f hf).2.2.2 st' (by rw [← hredir_h']; exact hp')).1
            simp only [redirFrame_bytes] at hfh
            unfold Whole.frameKey
            exact hfh
          refine ⟨h', by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, hohop, hne, bind_ok]; rw [hrun1, bind_ok, hrun2, bind_ok], ?_⟩
          have hno_err : ∀ e, ¬ Icmp4HasError d_m.payload e := by
            intro e he
            rw [hdm_pay] at he
            have hhl_le_q : v4HeaderLen ((payload4 w).drop 8) ≤ ((payload4 w).drop 8).length := by
              have : ¬ qs.length < qhl.val := fun h => hbadq.2 (by scalar_tac)
              omega
            cases e with
            | truncated =>
              unfold Icmp4HasError icmpType at he; rw [ht5, hmlen] at he
              rw [show icmp4MinLength 5 = 8 by decide] at he
              omega
            | badChecksum => exact he.2 hcv
            | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [ht5] at he; simp at he
            | undefinedCode => unfold Icmp4HasError icmp4CodeZeroTypes icmpType at he; rw [ht5] at he; simp at he
            | shortQuote =>
              unfold Icmp4HasError icmpType at he
              simp only [ht5, show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte] at he
              omega
          refine ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv
              (code.bv.toNat = 1 ∨ code.bv.toNat = 3), st', owed',
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩,
                rfl, ⟨fun _ => by dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hred_ok,
                  fun _ => Or.inr (by dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hred_ok)⟩⟩,
              fun ⟨e, he⟩ => False.elim (hno_err e he)⟩,
             fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
               unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩,
            hrerouted, hinv', rfl, rfl⟩

theorem valid_icmp4_meaning (m : List UInt8) (h8 : 8 ≤ m.length)
    (hk : (icmpError4 (byteAt m 0) = true ∧ byteAt m 0 ≠ 4) ∨ byteAt m 0 = 0 ∨ byteAt m 0 = 8 ∨
      ((byteAt m 0 = 13 ∨ byteAt m 0 = 14) ∧ 20 ≤ m.length) ∨
      ((byteAt m 0 = 17 ∨ byteAt m 0 = 18) ∧ 12 ≤ m.length)) :
    ∃ x, icmp4Meaning m = some x := by
  have hmin : ¬ m.length < icmp4MinLength (icmpType m) := by
    unfold icmp4MinLength icmpType
    split
    · rename_i h13
      rcases hk with ⟨he, _⟩ | h | h | ⟨_, h20⟩ | ⟨h, _⟩
      · simp [icmpError4] at he; omega
      · omega
      · omega
      · omega
      · omega
    · split
      · rename_i h17
        rcases hk with ⟨he, _⟩ | h | h | ⟨h, _⟩ | ⟨_, h12⟩
        · simp [icmpError4] at he; omega
        · omega
        · omega
        · omega
        · omega
      · omega
  unfold icmp4Meaning
  simp only [hmin, ↓reduceIte]
  by_cases h0 : icmpType m = 0; · simp [h0]
  simp only [h0, ↓reduceIte]
  by_cases h3 : icmpType m = 3; · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : icmpType m = 4; · simp [h4]
  simp only [h4, ↓reduceIte]
  by_cases h5 : icmpType m = 5; · simp [h5]
  simp only [h5, ↓reduceIte]
  by_cases h8' : icmpType m = 8; · simp [h8']
  simp only [h8', ↓reduceIte]
  by_cases h11 : icmpType m = 11; · simp [h11]
  simp only [h11, ↓reduceIte]
  by_cases h12 : icmpType m = 12; · simp [h12]
  simp only [h12, ↓reduceIte]
  by_cases h13 : icmpType m = 13; · simp [h13]
  simp only [h13, ↓reduceIte]
  by_cases h14 : icmpType m = 14; · simp [h14]
  simp only [h14, ↓reduceIte]
  by_cases h15 : icmpType m = 15; · simp [h15]
  simp only [h15, ↓reduceIte]
  by_cases h16 : icmpType m = 16; · simp [h16]
  simp only [h16, ↓reduceIte]; exact ⟨_, rfl⟩

theorem match_cast_not : ∀ (c : v4.Cast4), c ≠ .Not →
    (match c with
     | .Ours => ok false
     | .Broadcast => ok false
     | .Multicast => ok false
     | .Not => ok true
     | .Acquiring => ok false) = ok false
  | .Ours, _ => rfl
  | .Broadcast, _ => rfl
  | .Multicast, _ => rfl
  | .Not, h => absurd rfl h
  | .Acquiring, _ => rfl

private theorem be32_from_octets (w : List UInt8) (i : Nat) (a b c d : U8)
    (ha : byteAt w i = a.val) (hb : byteAt w (i + 1) = b.val)
    (hc : byteAt w (i + 2) = c.val) (hd : byteAt w (i + 3) = d.val) :
    (core.num.U32.from_be_bytes (Array.make 4#usize [a, b, c, d])).val = be32 w i := by
  rw [u32_from_be_bytes_val, Array.make_val, Ipv4Decode.be32_eq, ha, hb, hc, hd]
  simp [wire, beNat, byteAt, show List.range 4 = [0, 1, 2, 3] from rfl]

private theorem be16_from_octets (w : List UInt8) (i : Nat) (a b : U8)
    (ha : byteAt w i = a.val) (hb : byteAt w (i + 1) = b.val) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [a, b])).val = be16 w i := by
  rw [CodecMeaning.u16_from_be_bytes, Array.make_val, Ipv4Decode.be16_eq, ha, hb]
  simp [Wire.beNat]

private theorem address_bytes (w : List UInt8) (i : Nat) (x : U32)
    (hlen : i + 4 ≤ w.length) (hx : x.val = be32 w i) :
    slice w i 4 = natBytes 4 x.val := by
  have hlen' : (slice w i 4).length = 4 := by simp [slice]; omega
  rw [← natBytes_addr4 _ hlen']; congr 1
  simp only [addr4, BitVec.toNat_ofNat]
  have hread : beNat (slice w i 4) 0 4 = x.val := by
    rw [hx]; unfold be32
    simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [List.getElem?_take, List.getElem?_drop]
  rw [hread, Nat.mod_eq_of_lt (u32_lt x)]

private theorem unicast4_native (dst : U32) :
    routes.is_unicast4 dst = ok (decide
      (dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14)) := by
  unfold routes.is_unicast4
  obtain ⟨s, run, val, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := dst) (y := 24#i32) (by decide) (by decide))
  obtain ⟨t, run', val', _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := dst) (y := 28#i32) (by decide) (by decide))
  rw [Nat.shiftRight_eq_div_pow] at val val'
  rw [run, bind_ok, run', bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have h0 : s = 0#u32 ↔ s.val = 0 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  have h127 : s = 127#u32 ↔ s.val = 127 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  simp only [Ne, h0, h127]
  change (s.val ≠ 0 ∧ s.val ≠ 127) ∧ t.val < 14 ↔ _
  rw [val, val', and_assoc]
  rfl

/-- Learning from an ICMPv4 report changes exactly the tagged path cache.
The packet surrounding this message establishes whether the report is used. -/
theorem fragmentation_needed_observed {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (localAddr : U32)
    (msg : Slice U8) (hlen : 8 ≤ msg.length) (link : Nat)
    (hlink : 68 ≤ link) (hwidth : link ≤ 65535)
    (hpayload : h.payload_max.1.val = link - 20)
    (floor : ∀ row ∈ h.pmtu4.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) :
    ∃ p : Std.Array PathMtu4 61#usize,
      v4.fragmentation_needed mem h localAddr msg = ok { h with pmtu4 := p } ∧
      IpLayerPmtu.ipv4CacheOf p =
        (let q := (wire msg.val).drop 8
         let dst := addr4 (destination4 q)
         if (quotedProtocol4 q).isSome = true ∧ source4 q = natBytes 4 localAddr.val ∧
             dst.toNat / 2 ^ 24 ≠ 0 ∧ dst.toNat / 2 ^ 24 ≠ 127 ∧ dst.toNat / 2 ^ 28 < 14
         then (IpLayerPmtu.ipv4CacheOf h.pmtu4).learn link dst
           (be16 (wire msg.val) 6) (v4TotalLength q) (v4HeaderLen q)
         else IpLayerPmtu.ipv4CacheOf h.pmtu4) ∧
      ∀ row ∈ p.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val := by
  unfold v4.fragmentation_needed
  obtain ⟨q, hq, eq, qlen⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        msg { start := 8#usize } ⦃ sl => sl.val = msg.val.drop 8 ∧ sl.length = msg.length - 8 ⦄ by
    step as ⟨sl, eq, len⟩; exact ⟨eq, len⟩)
  rw [hq, bind_ok]
  let w := wire q.val
  have w_eq : w = (wire msg.val).drop 8 := by rw [show w = wire q.val from rfl, eq, wire_drop]
  have w_len : w.length = q.length := by simp [w, Slice.length]
  have hbyte : ∀ i (hi : i < q.length),
      byteAt w i = (q.val[i]'(by simpa [Slice.length] using hi)).val := by
    intro i hi
    exact byteAt_wire q.val i (by simpa [Slice.length] using hi)
  dsimp only
  rw [← w_eq]
  obtain ⟨oq, run, read⟩ := ok_of_spec (Ipv4Rejoin.ipv4_quoted q)
  rw [run, bind_ok]
  cases oq with
  | none =>
    have absent : quotedProtocol4 w = none := by
      unfold quotedProtocol4
      apply ite_eq_right
      intro ⟨long, version, ihl, fits⟩
      change quotedProtocol w = none ∨ q.length < v4HeaderLen w at read
      rcases read with hn | short
      · rw [quotedProtocol, ite_eq_left ⟨long, version, ihl⟩] at hn
        cases hn
      · exact (Nat.not_lt_of_ge (by rw [← w_len]; exact fits)) short
    exact ⟨h.pmtu4, rfl, by simp [absent], floor⟩
  | some original =>
    change quotedProtocol w = some original.protocol.val ∧
      original.header_len.val = v4HeaderLen w ∧ v4HeaderLen w ≤ q.length at read
    have fields : 20 ≤ w.length ∧ v4Version w = 4 ∧ 5 ≤ v4Ihl w := by
      unfold quotedProtocol at read
      split at read
      · assumption
      · cases read.1
    have parse : (quotedProtocol4 w).isSome = true := by
      simp [quotedProtocol4, fields.1, show byteAt w 0 / 16 = 4 from fields.2.1, fields.2.2,
        show v4Ihl w * 4 ≤ w.length by rw [w_len]; exact read.2.2]
    have q20 : 20 ≤ q.length := by rw [← w_len]; exact fields.1
    obtain ⟨s0, hs0, sv0⟩ := slice_idx_ok q 12#usize 12 rfl (by omega)
    obtain ⟨s1, hs1, sv1⟩ := slice_idx_ok q 13#usize 13 rfl (by omega)
    obtain ⟨s2, hs2, sv2⟩ := slice_idx_ok q 14#usize 14 rfl (by omega)
    obtain ⟨s3, hs3, sv3⟩ := slice_idx_ok q 15#usize 15 rfl (by omega)
    obtain ⟨d0, hd0, dv0⟩ := slice_idx_ok q 16#usize 16 rfl (by omega)
    obtain ⟨d1, hd1, dv1⟩ := slice_idx_ok q 17#usize 17 rfl (by omega)
    obtain ⟨d2, hd2, dv2⟩ := slice_idx_ok q 18#usize 18 rfl (by omega)
    obtain ⟨d3, hd3, dv3⟩ := slice_idx_ok q 19#usize 19 rfl (by omega)
    let source := core.num.U32.from_be_bytes (Array.make 4#usize [s0, s1, s2, s3])
    let dst := core.num.U32.from_be_bytes (Array.make 4#usize [d0, d1, d2, d3])
    have srcValue : source.val = be32 w 12 :=
      be32_from_octets w 12 s0 s1 s2 s3
        ((hbyte 12 (by omega)).trans (congrArg UScalar.val sv0.symm))
        ((hbyte 13 (by omega)).trans (congrArg UScalar.val sv1.symm))
        ((hbyte 14 (by omega)).trans (congrArg UScalar.val sv2.symm))
        ((hbyte 15 (by omega)).trans (congrArg UScalar.val sv3.symm))
    have dstValue : dst.val = be32 w 16 :=
      be32_from_octets w 16 d0 d1 d2 d3
        ((hbyte 16 (by omega)).trans (congrArg UScalar.val dv0.symm))
        ((hbyte 17 (by omega)).trans (congrArg UScalar.val dv1.symm))
        ((hbyte 18 (by omega)).trans (congrArg UScalar.val dv2.symm))
        ((hbyte 19 (by omega)).trans (congrArg UScalar.val dv3.symm))
    have srcBytes : source4 w = natBytes 4 source.val :=
      address_bytes w 12 source (by omega) srcValue
    have dstBits : addr4 (destination4 w) = dst.bv := by
      rw [show destination4 w = natBytes 4 dst.val from address_bytes w 16 dst (by omega) dstValue,
        addr4_natBytes]
    have srcEq : natBytes 4 source.val = natBytes 4 localAddr.val ↔ source = localAddr := by
      constructor
      · intro bytes
        apply UScalar.eq_of_val_eq
        have values := congrArg addr4 bytes
        rw [addr4_natBytes, addr4_natBytes] at values
        exact congrArg BitVec.toNat values
      · rintro rfl; rfl
    simp only [hs0, hs1, hs2, hs3, hd0, hd1, hd2, hd3, lift, bind_ok,
      ← show source = core.num.U32.from_be_bytes (Array.make 4#usize [s0, s1, s2, s3]) from rfl,
      ← show dst = core.num.U32.from_be_bytes (Array.make 4#usize [d0, d1, d2, d3]) from rfl]
    by_cases hs : source = localAddr
    · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [unicast4_native dst, bind_ok]
      have qualifies : ((quotedProtocol4 w).isSome = true ∧ source4 w = natBytes 4 localAddr.val ∧
          (addr4 (destination4 w)).toNat / 2 ^ 24 ≠ 0 ∧
          (addr4 (destination4 w)).toNat / 2 ^ 24 ≠ 127 ∧
          (addr4 (destination4 w)).toNat / 2 ^ 28 < 14) ↔
          (dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14) := by
        rw [srcBytes, srcEq, dstBits, UScalar.bv_toNat]
        simp [parse, hs]
      by_cases unicast : dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
      · rw [ite_eq_left (decide_eq_true unicast), ite_eq_left (qualifies.mpr unicast), dstBits]
        obtain ⟨t0, ht0, tv0⟩ := slice_idx_ok q 2#usize 2 rfl (by omega)
        obtain ⟨t1, ht1, tv1⟩ := slice_idx_ok q 3#usize 3 rfl (by omega)
        let total := core.num.U16.from_be_bytes (Array.make 2#usize [t0, t1])
        have totalVal : total.val = v4TotalLength w :=
          be16_from_octets w 2 t0 t1
            ((hbyte 2 (by omega)).trans (congrArg UScalar.val tv0.symm))
            ((hbyte 3 (by omega)).trans (congrArg UScalar.val tv1.symm))
        simp only [ht0, ht1, lift, bind_ok, ← show total = core.num.U16.from_be_bytes (Array.make 2#usize [t0, t1]) from rfl]
        unfold Pmtu4Cache.learn
        rw [← totalVal, ← read.2.1]
        have fits : (core.convert.num.FromUsizeU16.from total).val = total.val :=
          U16.cast_Usize_val_eq total
        by_cases small : total.val ≤ 68 ∨ total.val ≤ original.header_len.val
        · rcases small with base | head
          · have stop : total ≤ 68#u16 := base
            exact ⟨h.pmtu4, by rw [ite_eq_left stop], by simp [base], floor⟩
          · by_cases base : total.val ≤ 68
            · have stop : total ≤ 68#u16 := base
              exact ⟨h.pmtu4, by rw [ite_eq_left stop], by simp [base], floor⟩
            · have nbase : ¬ total ≤ 68#u16 := base
              have stop : core.convert.num.FromUsizeU16.from total ≤ original.header_len := by
                change (core.convert.num.FromUsizeU16.from total).val ≤ _
                rw [fits]; exact head
              exact ⟨h.pmtu4, by simp [nbase, lift, stop], by simp [head], floor⟩
        · have nbase : ¬ total ≤ 68#u16 := fun v => small (Or.inl v)
          have nhead : ¬ core.convert.num.FromUsizeU16.from total ≤ original.header_len := by
            change ¬ (core.convert.num.FromUsizeU16.from total).val ≤ _
            rw [fits]; exact fun v => small (Or.inr v)
          simp only [nbase, ↓reduceIte, lift, bind_ok, nhead, ite_eq_right small]
          obtain ⟨a0, ha0, av0⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
          obtain ⟨a1, ha1, av1⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
          let announced := core.num.U16.from_be_bytes (Array.make 2#usize [a0, a1])
          have announceVal : announced.val = be16 (wire msg.val) 6 :=
            be16_from_octets _ 6 a0 a1
              ((byteAt_wire msg.val 6 (by simpa [Slice.length] using (by omega : 6 < msg.length))).trans
                (congrArg UScalar.val av0.symm))
              ((byteAt_wire msg.val 7 (by simpa [Slice.length] using (by omega : 7 < msg.length))).trans
                (congrArg UScalar.val av1.symm))
          simp only [ha0, ha1, lift, bind_ok, ← announceVal, ← show announced = core.num.U16.from_be_bytes (Array.make 2#usize [a0, a1]) from rfl]
          have floorSlot : (IpLayerPmtu.pathSlot4 h dst).mtu ≠ 0#u16 →
              68 ≤ (IpLayerPmtu.pathSlot4 h dst).mtu.val :=
            floor _ (List.getElem_mem (by simp [Array.length, Nat.mod_lt _ (by decide : 0 < 61)]))
          by_cases legacy : announced = 0#u16
          · have zero : announced.val = 0 := congrArg UScalar.val legacy
            rw [ite_eq_left legacy, ite_eq_left zero]
            obtain ⟨payload, readPayload, payloadVal⟩ := IpLayerPmtu.payload_max4_native mem h dst
            let cache := IpLayerPmtu.ipv4CacheOf h.pmtu4
            have linkLimit : payload.val + 20 = cache.limit link dst.bv := by
              unfold cache
              rw [IpLayerPmtu.ipv4CacheOf_limit, payloadVal, hpayload]
              split
              · rename_i hit
                have := floorSlot hit.1
                omega
              · omega
            have payloadBound : payload.val ≤ link - 20 := by
              rw [payloadVal, hpayload]
              split
              · exact min_le_left _ _
              · rfl
            let hdr := UScalar.cast .U32 v4.HEADER
            have hdrVal : hdr.val = 20 := by
              simp [hdr, v4.HEADER, fictionet_proto_ip.ipv4.HEADER_MIN, UScalar.cast_val_eq]
            obtain ⟨estimate, computed, computedVal⟩ := ok_of_spec
              (UScalar.add_spec (x := payload) (y := hdr) (by scalar_tac))
            have estimateVal : estimate.val = cache.limit link dst.bv := by
              rw [computedVal, hdrVal, linkLimit]
            have castTotal : (core.convert.num.FromU32U16.from total).val = total.val :=
              U16.cast_U32_val_eq total
            have comparison : estimate ≤ core.convert.num.FromU32U16.from total ↔
                cache.limit link dst.bv ≤ total.val := by
              change estimate.val ≤ _ ↔ _
              rw [estimateVal, castTotal]
            simp only [readPayload, lift, bind_ok, show UScalar.cast .U32 v4.HEADER = hdr from rfl,
              computed]
            let corrected := if estimate ≤ core.convert.num.FromU32U16.from total
              then core.num.U16.saturating_sub total (UScalar.cast .U16 original.header_len)
              else total
            have correction : corrected.val = if cache.limit link dst.bv ≤ total.val
                then total.val - original.header_len.val else total.val := by
              dsimp only [corrected]
              by_cases large : cache.limit link dst.bv ≤ total.val
              · rw [ite_eq_left (comparison.mpr large), ite_eq_left large]
                have hdrSmall : original.header_len.val < 65536 := by
                  rw [read.2.1]
                  unfold v4HeaderLen v4Ihl
                  omega
                have hdrCast : (UScalar.cast .U16 original.header_len).val = original.header_len.val := by
                  rw [UScalar.cast_val_eq]
                  exact Nat.mod_eq_of_lt hdrSmall
                change (max 0 (total.val - (UScalar.cast .U16 original.header_len).val)) % 65536 = _
                rw [Nat.zero_max, hdrCast, Nat.mod_eq_of_lt (by have := u16_lt total; omega)]
              · rw [ite_eq_right (fun v => large (comparison.mp v)), ite_eq_right large]
            have correctRun :
                (if estimate ≤ core.convert.num.FromU32U16.from total then
                  ok (core.num.U16.saturating_sub total (UScalar.cast .U16 original.header_len))
                else ok total) = ok corrected := by
              unfold corrected
              split <;> rfl
            rw [correctRun, bind_ok]
            obtain ⟨mtu, plateauRun, mtuVal, mtuFloor⟩ :=
              IpLayerPmtu.fragmentation_needed_plateau mem h dst corrected
            rw [plateauRun]
            obtain ⟨p, run, lower, preserve⟩ :=
              IpLayerPmtu.lower_pmtu4_observed mem h dst mtu link hlink hwidth hpayload mtuFloor floorSlot
            exact ⟨p, run, by rw [lower, mtuVal, correction], preserve floor⟩
          · have nzero : announced.val ≠ 0 := fun v => legacy (UScalar.eq_of_val_eq v)
            rw [ite_eq_right legacy, ite_eq_right nzero]
            by_cases lower : announced < total
            · have lowerVal : announced.val < total.val := lower
              rw [ite_eq_left lower, ite_eq_left lowerVal]
              let mtu := core.cmp.impls.OrdU16.max announced 68#u16
              have mtuVal : mtu.val = max 68 announced.val := by
                unfold mtu core.cmp.impls.OrdU16.max
                change (if 68#u16 < announced then announced else 68#u16).val = _
                by_cases large : 68 < announced.val
                · rw [ite_eq_left (show 68#u16 < announced from large), max_eq_right (Nat.le_of_lt large)]
                · rw [ite_eq_right (show ¬ (68#u16 < announced) from large),
                    max_eq_left (Nat.le_of_not_gt large)]
                  rfl
              obtain ⟨p, run, cache, preserve⟩ := IpLayerPmtu.lower_pmtu4_observed mem h dst mtu link
                hlink hwidth hpayload (by rw [mtuVal]; exact le_max_left _ _) floorSlot
              exact ⟨p, run, by rw [cache, mtuVal], preserve floor⟩
            · exact ⟨h.pmtu4, by rw [ite_eq_right lower],
                by rw [ite_eq_right (show ¬ announced.val < total.val from lower)], floor⟩
      · have no : ¬ decide (dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14) = true :=
          fun h => unicast (of_decide_eq_true h)
        exact ⟨h.pmtu4, by rw [ite_eq_right no], by rw [ite_eq_right (fun v => unicast (qualifies.mp v))], floor⟩
    · have bad : (source != localAddr) = true := bne_iff_ne.mpr hs
      have wrong : source4 w ≠ natBytes 4 localAddr.val := by intro eq; exact hs (srcEq.mp (srcBytes.symm.trans eq))
      exact ⟨h.pmtu4, by rw [bad]; rfl, by simp only [wrong, false_and, and_false, ↓reduceIte], floor⟩

private theorem pmtu4_no_observe_of_type (cache : Pmtu4Cache) (cfg : HostConfig)
    (w : List UInt8) (link : StackBoundary.LinkCast) (h : icmpType (payload4 w) ≠ 3) :
    cache.observeIcmp cfg w link = cache := by
  simp [Pmtu4Cache.observeIcmp, h]

theorem v4_is_icmp_error_spec (m : Slice U8) :
    v4.is_icmp_error m =
      ok (decide (0 < m.length ∧
        (byteAt (wire m.val) 0 = 3 ∨ byteAt (wire m.val) 0 = 4 ∨
         byteAt (wire m.val) 0 = 5 ∨ byteAt (wire m.val) 0 = 11 ∨ byteAt (wire m.val) 0 = 12))) := by
  unfold v4.is_icmp_error
  obtain ⟨emp, hemp, hemp_iff⟩ := ok_of_spec (show core.slice.Slice.is_empty m ⦃ b => b = true ↔ m.length = 0 ⦄ by
    unfold core.slice.Slice.is_empty; simp [Slice.len, Slice.length, WP.spec_ok])
  rw [hemp, bind_ok]
  cases emp with
  | true =>
    have h0 : m.length = 0 := hemp_iff.mp rfl
    simp [h0]
  | false =>
    have hpos : 0 < m.length := by
      have : m.length ≠ 0 := fun e => by have := hemp_iff.mpr e; cases this
      omega
    obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (show Slice.index_usize m 0#usize ⦃ b => b = m.val[0]'(by simpa [Slice.length] using hpos) ⦄ by
      step as ⟨b, hb⟩; exact hb)
    have hba0 : byteAt (wire m.val) 0 = b0.val := by
      rw [hb0v]; unfold byteAt wire
      simp [List.getElem?_eq_getElem (show 0 < m.val.length by simpa [Slice.length] using hpos)]
    simp only [Bool.false_eq_true, ↓reduceIte, hb0, bind_ok, hpos, true_and, hba0]
    cases hb : b0 with
    | mk bv =>
      have hbv : b0.val = bv.toNat := by rw [hb]; rfl
      by_cases h3 : bv = 3#8
      · subst h3; simp [show (3#8#uscalar : U8).val = 3 from rfl]
      by_cases h4 : bv = 4#8
      · subst h4; simp [show (4#8#uscalar : U8).val = 4 from rfl]
      by_cases h5 : bv = 5#8
      · subst h5; simp [show (5#8#uscalar : U8).val = 5 from rfl]
      by_cases h11 : bv = 11#8
      · subst h11; simp [show (11#8#uscalar : U8).val = 11 from rfl]
      by_cases h12 : bv = 12#8
      · subst h12; simp [show (12#8#uscalar : U8).val = 12 from rfl]
      have hne : bv.toNat ≠ 3 ∧ bv.toNat ≠ 4 ∧ bv.toNat ≠ 5 ∧ bv.toNat ≠ 11 ∧ bv.toNat ≠ 12 :=
        ⟨fun e => h3 (BitVec.eq_of_toNat_eq e), fun e => h4 (BitVec.eq_of_toNat_eq e),
         fun e => h5 (BitVec.eq_of_toNat_eq e), fun e => h11 (BitVec.eq_of_toNat_eq e),
         fun e => h12 (BitVec.eq_of_toNat_eq e)⟩
      have hbv_eq : (bv#uscalar : U8).val = bv.toNat := rfl
      rw [hbv_eq, show decide (bv.toNat = 3 ∨ bv.toNat = 4 ∨ bv.toNat = 5 ∨ bv.toNat = 11 ∨ bv.toNat = 12) = false by
        simp [hne]]
      split <;> (try rfl) <;>
        (rename_i heq; have hbv := congrArg UScalar.bv heq;
         first | exact absurd hbv h3 | exact absurd hbv h4 | exact absurd hbv h5 | exact absurd hbv h11 | exact absurd hbv h12)

/-- Helper for `Answer4` on an accepted ICMPv4 message with `kind ∈ {3, 11, 12}`
(unconditional, handling `Icmp4HasError .shortQuote`, `quotedProtocol = none`,
and `quotedProtocol = some pr` including `pr = 1`). -/
theorem answer4_of_error_kind
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (t : Nat) (st : HostPaths) (w : List UInt8) (link : StackBoundary.LinkCast)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (spec_c : Option (List UInt8)) (hspec_c : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec_c)
    (hown_c : (∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
      (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec_c.getD [])))
    (hdst_c : ¬ (v4IsLimitedBroadcast d_m.header.dst ∨ v4IsZeroBroadcast d_m.header.dst ∨
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d_m.header.dst ∨
      v4IsMulticast d_m.header.dst) ∧ ¬ v4IsThisNetwork d_m.header.dst →
      addr4 (spec_c.getD []) = d_m.header.dst)
    (h8 : 8 ≤ (payload4 w).length)
    (htk : byteAt (payload4 w) 0 = 3 ∨ byteAt (payload4 w) 0 = 11 ∨ byteAt (payload4 w) 0 = 12) :
    ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t st w link act [] st := by
  by_cases hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) w link
  · by_cases herr : ∃ e, Icmp4HasError d_m.payload e
    · exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun hne => False.elim (let ⟨e, he⟩ := herr; hne e he),
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun h => absurd hia h⟩⟩
    · let q0 := (payload4 w).drop 8
      cases hqp : deliveredQuotedProtocol4 q0 with
      | none =>
        rcases htk with h3 | h11 | h12
        · have hmn : icmp4Meaning d_m.payload = some (.destinationUnreachable
              (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (if icmpCode (payload4 w) = 4 then some (BitVec.ofNat 16 (be16 (payload4 w) 6)) else none) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h3, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, rfl⟩,
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.timeExceeded
              (BitVec.ofNat 8 (icmpCode (payload4 w))) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h11, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, rfl⟩,
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.parameterProblem
              (BitVec.ofNat 8 (icmpCode (payload4 w))) (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h12, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, rfl⟩,
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
      | some pr =>
        rcases htk with h3 | h11 | h12
        · have hmn : icmp4Meaning d_m.payload = some (.destinationUnreachable
              (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (if icmpCode (payload4 w) = 4 then some (BitVec.ofNat 16 (be16 (payload4 w) 6)) else none) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h3, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.destinationUnreachable (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (if icmpCode (payload4 w) = 4 then some (BitVec.ofNat 16 (be16 (payload4 w) 6)) else none) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, ?_⟩,
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
          split_ifs <;> simp [TooBigReceived4, hostOf, RfcFormIpReading.ipHostOf]
        · have hmn : icmp4Meaning d_m.payload = some (.timeExceeded
              (BitVec.ofNat 8 (icmpCode (payload4 w))) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h11, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.timeExceeded (BitVec.ofNat 8 (icmpCode (payload4 w))) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, rfl⟩,
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.parameterProblem
              (BitVec.ofNat 8 (icmpCode (payload4 w))) (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h12, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.parameterProblem (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, rfl⟩,
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
  · exact ⟨.discard, ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩

/-- Unconditional IPv4 whole-datagram delivery (`v4.deliver`): non-ICMP transport
datagrams and ICMP errors ALWAYS refine `Whole.Step.recv4`/`Whole.Step.icmp4`
(never bailing out on `icmp.len > 0`). Echo Request and Redirect first settle
the owed queue when it is not empty (`Host.settle_owed`: the outgrown head
messages are dropped, `ds`, each an `outTooBig` at `t`); only they can then
hit the bail-out disjunct, when a message that fits is still owed (both have
`v4Protocol = 1`, matching Form 2 `controlOnly`). -/
theorem v4_deliver_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (hot : v4.taken p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (hwh : Whole4 (wire p.val))
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (httl : h.ttl.val = v4Ttl (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val))
    (hdst : h.destination.val = v4Dst (wire p.val))
    (hcast_ne : cast ≠ .Not)
    (hcast_acq : cast ≠ .Acquiring)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination)
    (hmc : cast = .Multicast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ h.destination.val / 2 ^ 28 = 14 ∧ IsGroup4 g4 h.destination ∧ ¬ IsLocal4 e4 h.destination ∧ ¬ IsBcast4 e4 h.destination) :
    ∃ a h', v4.deliver mem s.host now h { cast := cast, link := link } p = ok (a, h') ∧
      (match a with | .Refused _ | .Held => False | _ => True) ∧
      ∃ (ds : List StackBoundary.Frame) (q0 : Whole.State),
      Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (ds.map (Whole.Ev.outTooBig t)) q0 ∧
      q0 = { q with owed := q0.owed } ∧
      (ds ≠ [] → h'.now.val = max now.val s.host.now.val) ∧
      (∃ h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb,
        IpInv mem c e4 e6 g4 g6 { s with host := h1 } q0 ∧ h1.limit.last = s.host.limit.last ∧
        (ds = [] → h1 = s.host) ∧ (ds ≠ [] → h1.now.val = max now.val s.host.now.val)) ∧
      ((∃ e q',
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 e q' ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [.input (.ipv4 (wire p.val) (castOf link))] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
          (match a with
           | .Done => (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = []
           | .Up u => ∃ u', (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [u'] ∧ ReadUp4 u u' ∧
               (∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)
           | _ => False) ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
          (((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none ∧ h'.now = s.host.now) ∨
           ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t ∧
             h'.now.val = max now.val s.host.now.val)) ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
          h'.limit.last = s.host.limit.last ∧
          q'.sent4 = q.sent4 ∧
          q'.errors6 = q.errors6) ∨
       (a = .Done ∧ h'.limit.last = s.host.limit.last ∧ v4Protocol (wire p.val) = 1 ∧
         q.owed.dropWhile (IpLayerFrontFitting.outgrown (hostOf c e4 e6 g4 g6) q.paths) ≠ [] ∧
         IpInv mem c e4 e6 g4 g6 { s with host := h' } q0 ∧
         (ds = [] → h' = s.host))) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := ⟨hwf, hwh, haddr, hclean⟩
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  by_cases hp1 : h.protocol = 1#u8
  · -- ICMPv4 path (`v4.icmp`)!
    have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, hp1]; rfl
    obtain ⟨eff, host1, htick, heff_val, hhost1_eq⟩ := host_tick_val mem s.host now
    have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val]; exact Nat.le_max_left _ _
    have hnow1_max : host1.now.val = max now.val s.host.now.val := by
      rw [hhost1_eq, heff_val]; omega
    have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := host1 } q := by
      rw [hhost1_eq]; exact ipInv_with_now hinv eff heff_ge
    have hr4z : host1.routes4_len = 0#usize := by rw [hhost1_eq]; exact hinv.defaults.2.1
    have hhl_tl : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.2.2.2.1
    have htl_le : v4TotalLength (wire p.val) ≤ p.length := by rw [← hlen]; exact hwf.2.2.2.2.1
    obtain ⟨msg, hmsg_op, hmsg_eq, hmsg_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
          { start := h.header_len, «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice h.header_len.val h.total_len.val ∧
          sl.length = h.total_len.val - h.header_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hmsg_w : wire msg.val = payload4 (wire p.val) := by
      rw [hmsg_eq, hhl, htl]; unfold payload4 slice v4HeaderLen
      simp only [List.slice, wire_take, wire_drop]
    have hmsg_wlen : (payload4 (wire p.val)).length = msg.length := by
      rw [← hmsg_w, wire_length]
    obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
    have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire p.val)) := by
      rw [← hmsg_w]; exact hcsum_iff
    have step_bind : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β},
        x = ok a → f a = r → (do let y ← x; f y) = r := by
      intro _ _ x a f r hx hf; rw [hx, bind_ok, hf]
    have htick_done :
        (do
          let (now1, host1') ← Host.tick mem s.host now
          if host1'.routes4_len != 0#usize then do
            let host2 ← Host.set_now mem host1' now1
            ok (fictionet_core.layer.Arrival.Done, host2)
          else ok (fictionet_core.layer.Arrival.Done, host1')) =
        (ok (fictionet_core.layer.Arrival.Done, host1) :
          Result (fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken × Host M A4 A6 R4 R6 Sl Re Ms Mb)) := by
      rw [htick, bind_ok]
      change (if host1.routes4_len != 0#usize then _ else _) = _
      rw [hr4z]; rfl
    have htick_bind : ∀ {β : Type} (f : Host M A4 A6 R4 R6 Sl Re Ms Mb → Result β),
        (do
          let (now1, host1') ← Host.tick mem s.host now
          let host2 ← if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1'
          f host2) = f host1 := by
      intro β f
      rw [htick, bind_ok]
      change ((if host1.routes4_len != 0#usize then Host.set_now mem host1 eff else ok host1) >>= f) = f host1
      rw [hr4z]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    -- The same tick from any host with no IPv4 routes (a settled one).
    have htick_bindx : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb) (effx : U64) {β : Type}
        (f : Host M A4 A6 R4 R6 Sl Re Ms Mb → Result β),
        Host.tick mem hx now = ok (effx, { hx with now := effx }) → hx.routes4_len = 0#usize →
        (do
          let (now1, host1') ← Host.tick mem hx now
          let host2 ← if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1'
          f host2) = f { hx with now := effx } := by
      intro hx effx β f ht hr
      rw [ht, bind_ok]
      change ((if hx.routes4_len != 0#usize then Host.set_now mem { hx with now := effx } effx
        else ok { hx with now := effx }) >>= f) = _
      rw [hr]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    have bind_congr : ∀ {α β : Type} (x : Result α) (f g : α → Result β),
        (∀ a, f a = g a) → (do let y ← x; f y) = (do let y ← x; g y) :=
      fun _ _ _ h => by rw [funext h]; rfl
    -- What an Echo Request and a Redirect do once nothing (or nothing that
    -- fits) is owed: tick, then answer or update the cache.
    let echoK : Host M A4 A6 R4 R6 Sl Re Ms Mb →
        Result (fictionet_core.layer.Arrival
          (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          fictionet_interface_packets.Taken × Host M A4 A6 R4 R6 Sl Re Ms Mb) := fun hx => do
      let (now1, host2) ← Host.tick mem hx now
      let host3 ← if host2.routes4_len != 0#usize then Host.set_now mem host2 now1 else ok host2
      let i2 ← Slice.index_usize msg 4#usize
      let i3 ← Slice.index_usize msg 5#usize
      let i4 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3]))
      let i5 ← Slice.index_usize msg 6#usize
      let i6 ← Slice.index_usize msg 7#usize
      let i7 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]))
      let host4 ← v4.echo mem host3 h { identifier := i4, sequence := i7 } p
      ok (fictionet_core.layer.Arrival.Done, host4)
    let redirK : Host M A4 A6 R4 R6 Sl Re Ms Mb →
        Result (fictionet_core.layer.Arrival
          (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          fictionet_interface_packets.Taken × Host M A4 A6 R4 R6 Sl Re Ms Mb) := fun hx => do
      let (now1, host2) ← Host.tick mem hx now
      let host3 ← if host2.routes4_len != 0#usize then Host.set_now mem host2 now1 else ok host2
      let host4 ← v4.handle_redirect mem host3 h.source msg
      ok (fictionet_core.layer.Arrival.Done, host4)
    have hdeliv_prefix : v4.deliver mem s.host now h { cast := cast, link := link } p =
        (if (Slice.len msg < 8#usize) || (csum != 0#u16) then ok (fictionet_core.layer.Arrival.Done, host1)
         else do
           let kind ← Slice.index_usize msg 0#usize
           let code ← Slice.index_usize msg 1#usize
           if kind = 8#u8 then do
             let b ← match cast with
               | .Ours => ok true
               | .Broadcast => ok false
               | .Multicast => ok false
               | .Not => ok false
               | .Acquiring => ok false
             if (code = 0#u8) && b then
               if s.host.icmp.len > 0#usize then do
                 let hs ← Host.settle_owed mem s.host now
                 if hs.icmp.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, hs)
                 else echoK hs
               else echoK s.host
             else ok (fictionet_core.layer.Arrival.Done, host1)
           else if kind = 5#u8 then
             if s.host.icmp.len > 0#usize then do
               let hs ← Host.settle_owed mem s.host now
               if hs.icmp.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, hs)
               else redirK hs
             else redirK s.host
           else
             if ((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8) then ok (fictionet_core.layer.Arrival.Done, host1)
             else do
               let (host2, arrived) ←
                 if kind = 3#u8 then
                   if code = 4#u8 then do
                     let (c4, local4) ← match cast with
                       | .Ours => ok (v4.Cast4.Ours, true)
                       | .Broadcast => ok (v4.Cast4.Broadcast, false)
                       | .Multicast => ok (v4.Cast4.Multicast, false)
                       | .Not => ok (v4.Cast4.Not, false)
                       | .Acquiring => ok (v4.Cast4.Acquiring, false)
                     let h2 ← if local4 then v4.fragmentation_needed mem host1 h.destination msg else ok host1
                     ok (h2, ({ cast := c4, link := link } : v4.Arrived))
                   else ok (host1, ({ cast := cast, link := link } : v4.Arrived))
                 else ok (host1, ({ cast := cast, link := link } : v4.Arrived))
               let o1 ← v4.quoted mem host2 h arrived p
               match o1 with
               | none => ok (fictionet_core.layer.Arrival.Done, host2)
               | some e => ok (fictionet_core.layer.Arrival.Up e, host2)) := by
      unfold v4.deliver v4.icmp
      simp only [hicmp_n, hp1, ↓reduceIte, hot, bind_ok, hmsg_op, hcsum_op]
      by_cases hbad0 : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
      · simp only [hbad0, ↓reduceIte]; exact htick_done
      · simp only [hbad0, Bool.false_eq_true, ↓reduceIte]
        refine bind_congr _ _ _ fun kind => ?_
        refine bind_congr _ _ _ fun code => ?_
        by_cases hk80 : kind = 8#u8
        · simp only [hk80, ↓reduceIte]
          refine bind_congr _ _ _ fun b => ?_
          by_cases hcb0 : ((code = 0#u8) && b) = true
          · simp only [hcb0, ↓reduceIte]; rfl
          · simp only [hcb0, Bool.false_eq_true, ↓reduceIte]; exact htick_done
        · simp only [hk80, ↓reduceIte]
          by_cases hk50 : kind = 5#u8
          · simp only [hk50, ↓reduceIte]; rfl
          · simp only [hk50, ↓reduceIte]; exact htick_bind _
    by_cases hbad : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
    · -- Short message or bad checksum → `¬ IcmpAccepted4`!
      have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
        intro hia
        obtain ⟨hcv, h8, _⟩ := hia.2.2 none
        unfold control4 at hcv h8; rw [hmsg_wlen] at h8
        have hlt8_f : ¬ (Slice.len msg < 8#usize) := by
          change ¬ (msg.length < 8); omega
        have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
        simp [hlt8_f, hcs0] at hbad
      have hnolearn : q.pmtu4.observeIcmp (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) = q.pmtu4 := by
        unfold Pmtu4Cache.observeIcmp
        dsimp only
        split
        · rename_i learn
          have valid : ChecksumVerifies (payload4 (wire p.val)) := learn.2.2.1
          have hquote := learn.2.2.2.2.2.1
          have long : 20 ≤ ((payload4 (wire p.val)).drop 8).length := by
            by_contra short
            simp [quotedProtocol4, short] at hquote
            exact short (by simpa only [List.length_drop] using hquote.1)
          rw [List.length_drop, hmsg_wlen] at long
          have notShort : ¬ (Slice.len msg < 8#usize) := by
            change ¬ msg.length < 8
            omega
          have csumOk : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr valid)
          simp [notShort, csumOk] at hbad
        · rfl
      refine ⟨.Done, host1, by rw [hdeliv_prefix, hbad]; simp only [↓reduceIte], trivial, [], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, Or.inl ?_⟩
      refine ⟨.icmp4 t (wire p.val) (castOf link) .none .discard [], q,
        ⟨hp1v, hacc, fun h => hnia h.1, q.paths, q.owed,
          ⟨fun h => absurd h hnia, fun _ => ⟨rfl, rfl, rfl⟩⟩, rerouted_refl _ _ _, by rw [hnolearn]; cases q; simp⟩,
        rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hnow1_max⟩, hinv1, by rw [hhost1_eq], rfl, rfl⟩
    · -- Valid length ≥ 8 and valid checksum!
      have hbad_f' : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = false :=
        Bool.eq_false_iff.mpr hbad
      have hbad_f := hbad_f'
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbad_f
      have h8m : 8 ≤ msg.length := by
        have : ¬ (msg.length < 8) := hbad_f.1; omega
      have h8 : 8 ≤ (payload4 (wire p.val)).length := by omega
      have hcv : ChecksumVerifies (payload4 (wire p.val)) :=
        hcsum_cv.mp (by rw [hbad_f.2]; rfl)
      obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
      obtain ⟨code, hcode_op, hcode_eq⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
      have hbt0 : byteAt (payload4 (wire p.val)) 0 = kind.val := by
        rw [← hmsg_w, hkind_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
      have hbt1 : byteAt (payload4 (wire p.val)) 1 = code.val := by
        rw [← hmsg_w, hcode_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 1 < msg.val.length by simpa [Slice.length] using (show 1 < msg.length by omega))]
      obtain ⟨d_m, hdm, hdm_pay⟩ := hmean_ex
      obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
        specDest_choice c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 (castOf link) haddr d_m hdm
      have hlim1_eq : host1.limit.last = s.host.limit.last := by rw [hhost1_eq]
      by_cases hk8 : kind = 8#u8
      · have ht8 : byteAt (payload4 (wire p.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
        have hnolearn (cache : Pmtu4Cache) := pmtu4_no_observe_of_type cache
          (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) (by change byteAt (payload4 (wire p.val)) 0 ≠ 3; omega)
        have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
          rintro ⟨_, q0, pr0, heq4, _, _⟩
          rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
        by_cases hcond8 : (code = 0#u8) ∧ cast = .Ours
        · obtain ⟨hc0_u, hcast_ours⟩ := hcond8
          have hc0 : byteAt (payload4 (wire p.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
          obtain ⟨_, hloc_d, hnl_b⟩ := hours.mp hcast_ours
          have hnl_c : castOf link ≠ .broadcast := by cases link <;> simp [castOf] at hnl_b ⊢
          obtain ⟨i2, hi2, hi2v⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
          obtain ⟨i3, hi3, hi3v⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
          obtain ⟨i5, hi5, hi5v⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
          obtain ⟨i6, hi6, hi6v⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
          let idU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])
          let sqU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6])
          have hid_eq : idU.bv = BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 4) := by
            apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
            have hval : idU.val = i2.val * 256 + i3.val := by
              dsimp only [idU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]
              simp [Wire.beNat]
            have hbe : be16 (payload4 (wire p.val)) 4 = i2.val * 256 + i3.val := by
              rw [← hmsg_w]; unfold be16 beNat byteAt wire
              simp [List.range_succ, hi2v, hi3v,
                List.getElem?_eq_getElem (show 4 < msg.val.length by simpa [Slice.length] using (show 4 < msg.length by omega)),
                List.getElem?_eq_getElem (show 5 < msg.val.length by simpa [Slice.length] using (show 5 < msg.length by omega))]
            rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i2; have := u8_lt i3; omega)]
          have hsq_eq : sqU.bv = BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 6) := by
            apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
            have hval : sqU.val = i5.val * 256 + i6.val := by
              dsimp only [sqU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]
              simp [Wire.beNat]
            have hbe : be16 (payload4 (wire p.val)) 6 = i5.val * 256 + i6.val := by
              rw [← hmsg_w]; unfold be16 beNat byteAt wire
              simp [List.range_succ, hi5v, hi6v,
                List.getElem?_eq_getElem (show 6 < msg.val.length by simpa [Slice.length] using (show 6 < msg.length by omega)),
                List.getElem?_eq_getElem (show 7 < msg.val.length by simpa [Slice.length] using (show 7 < msg.length by omega))]
            rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i5; have := u8_lt i6; omega)]
          have hmean_echo : icmp4Meaning (payload4 (wire p.val)) =
              some (.echo 0 idU.bv sqU.bv ((payload4 (wire p.val)).drop 8)) := by
            unfold icmp4Meaning icmp4MinLength icmpType icmpCode
            rw [ht8, hc0, ← hid_eq, ← hsq_eq]
            simp [show ¬ (payload4 (wire p.val)).length < 8 by omega]
          -- From a host owing nothing (`s.host` itself, or the settled one).
          have hecho_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb) (qx : Whole.State),
              IpInv mem c e4 e6 g4 g6 { s with host := hx } qx → hx.icmp.len.val = 0 →
              hx.icmp.count = s.host.icmp.count →
              s.host.now.val ≤ hx.now.val → hx.now.val ≤ max now.val s.host.now.val →
              ∃ h' act owe, echoK hx = ok (.Done, h') ∧
                Answer4 (hostOf c e4 e6 g4 g6) ipChoices t qx.paths (wire p.val) (castOf link) act owe qx.paths ∧
                IpInv mem c e4 e6 g4 g6 { s with host := h' } { qx with owed := qx.owed ++ owe } ∧
                h'.now.val = max now.val s.host.now.val ∧ h'.limit.last = hx.limit.last := by
            intro hx qx hinvx hlenx hcntx hge hle
            obtain ⟨effx, hx1, htickx, heffx, hhx1⟩ := host_tick_val mem hx now
            subst hhx1
            have heffx' : effx.val = max now.val s.host.now.val := by rw [heffx]; omega
            have hinvx1 : IpInv mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx :=
              ipInv_with_now hinvx effx (by rw [heffx]; exact Nat.le_max_left _ _)
            obtain ⟨h', hecho, hlim', hnow', hres⟩ :=
              v4_echo_spec mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx hinvx1
                (by show 0 < hx.icmp.count.val; rw [hcntx]; exact hcnt_pos) h { identifier := idU, sequence := sqU } p
                (wire p.val) rfl hwf hwh hclean hp1v (castOf link) hnl_c haddr hloc_d
                hhl htl hsrc hdst d_m hdm hdm_pay h8 hcv ht8 hc0 hmean_echo t
            rcases hres with ⟨hpos, _⟩ | ⟨act, owe, hans, hinv'⟩
            · exfalso
              have h1 : hx.icmp.len.val = hx.icmp.count.val := hpos
              have h2 : hx.icmp.count = s.host.icmp.count := hcntx
              rw [h2] at h1; omega
            · refine ⟨h', act, owe, ?_, hans, hinv', by rw [hnow']; exact heffx', hlim'⟩
              refine (htick_bindx hx effx _ htickx hinvx.defaults.2.1).trans ?_
              simp only [bind_ok, hi2, hi3, hi5, hi6, lift, idU, sqU, hecho]
          by_cases hicmp_pos : s.host.icmp.len > 0#usize
          · obtain ⟨i', n', q0, ds, hsettle, hft, hnnil, hncons, hinv0⟩ :=
              IpLayerFrontFitting.settle_owed_spec mem c e4 e6 g4 g6 s q now t hinv
            have hdeliv_settle : v4.deliver mem s.host now h { cast := cast, link := link } p =
                (if i'.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, { s.host with icmp := i', now := n' })
                 else echoK { s.host with icmp := i', now := n' }) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok, hcast_ours]
              simp only [hk8, ↓reduceIte, bind_ok, hc0_u, decide_true, Bool.true_and, hicmp_pos, hsettle]
            have hn_ge : s.host.now.val ≤ n'.val := by
              by_cases hd : ds = []
              · rw [hnnil hd]
              · rw [hncons hd]; exact Nat.le_max_right _ _
            have hn_le : n'.val ≤ max now.val s.host.now.val := by
              by_cases hd : ds = []
              · rw [hnnil hd]; exact Nat.le_max_right _ _
              · rw [hncons hd]
            have hq0 := hft.stateEq
            by_cases hpos1 : i'.len > 0#usize
            · refine ⟨.Done, { s.host with icmp := i', now := n' }, by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte], trivial, ds, q0, hft.runs, hq0,
                hncons, ⟨{ s.host with icmp := i', now := n' }, hinv0, rfl, (fun hd => by rw [hft.same hd, hnnil hd]), hncons⟩, Or.inr ⟨rfl, rfl, hp1v, ?_, hinv0, fun hd => by rw [hft.same hd, hnnil hd]⟩⟩
              rw [← hft.rest]; intro hnil
              have h1 := hinv0.owed.2.2.2.2.2.1
              rw [hnil] at h1
              have h2 : 0 < i'.len.val := hpos1
              simp only [List.length_nil] at h1; omega
            · have hlen0 : i'.len.val = 0 := by
                have : ¬ (0 < i'.len.val) := hpos1
                omega
              obtain ⟨h', act, owe, hk, hans, hinv', hnow', hlim'⟩ :=
                hecho_from { s.host with icmp := i', now := n' } q0 hinv0 hlen0 hft.count hn_ge hn_le
              refine ⟨.Done, h', by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte]; exact hk, trivial, ds, q0,
                hft.runs, hq0, fun _ => hnow',
                ⟨{ s.host with icmp := i', now := n' }, hinv0, rfl, (fun hd => by rw [hft.same hd, hnnil hd]), hncons⟩, Or.inl ?_⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link) .none act owe, { q0 with owed := q0.owed ++ owe },
                ⟨hp1v, hacc, hri_none, q0.paths, q0.owed, hans, rerouted_refl _ _ _, by rw [hnolearn]⟩,
                rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, hinv', hlim', by rw [hq0], by rw [hq0]⟩
          · have hicmp0 : s.host.icmp.len.val = 0 := by scalar_tac
            obtain ⟨h', act, owe, hk, hans, hinv', hnow', hlim'⟩ :=
              hecho_from s.host q hinv hicmp0 rfl (le_refl _) (Nat.le_max_right _ _)
            have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, h') := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok, hcast_ours]
              simp only [hk8, ↓reduceIte, bind_ok, hc0_u, decide_true, Bool.true_and, hicmp_pos]
              exact hk
            refine ⟨.Done, h', hdeliv_ok, trivial, [], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, Or.inl ?_⟩
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none act owe, { q with owed := q.owed ++ owe },
              ⟨hp1v, hacc, hri_none, q.paths, q.owed, hans, rerouted_refl _ _ _, by rw [hnolearn]⟩,
              rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, hinv', hlim', rfl, rfl⟩
        · -- `kind = 8` but `code ≠ 0` or `cast ≠ .Ours` → discard!
          have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
            rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hkind_op, bind_ok, hcode_op, bind_ok]
            cases hcc : cast with
            | Not => exact absurd hcc hcast_ne
            | Acquiring => exact absurd hcc hcast_acq
            | Broadcast | Multicast => simp [hk8]
            | Ours =>
              have hcne : code ≠ 0#u8 := fun e => hcond8 ⟨e, hcc⟩
              simp [hk8, hcne]
          have hans : Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire p.val) (castOf link) .discard [] q.paths := by
            refine ⟨fun hia => ⟨d_m, hdm, fun hnoerr => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
            by_cases hc0_u : code = 0#u8
            · have hcast_no : cast ≠ .Ours := fun e => hcond8 ⟨hc0_u, e⟩
              have hc0 : byteAt (payload4 (wire p.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
              have hme : icmp4Meaning d_m.payload = some (.echo 0
                  (BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 4))
                  (BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 6))
                  ((payload4 (wire p.val)).drop 8)) := by
                rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
                rw [ht8, hc0]; simp [show ¬ (payload4 (wire p.val)).length < 8 by omega]
              have hdm_dst : d_m.header.dst = h.destination.bv := by
                unfold ipv4Meaning at hdm; dsimp only at hdm
                split at hdm
                · split at hdm
                  · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)])
                  · cases hdm
                · cases hdm
              refine ⟨_, spec_c, hme, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, hme, Or.inr ⟨rfl, Or.inl ?_⟩⟩, rfl, rfl⟩
              rw [hdm_dst]
              cases hcc : cast with
              | Not => exact absurd hcc hcast_ne
              | Acquiring => exact absurd hcc hcast_acq
              | Ours => exact absurd hcc hcast_no
              | Broadcast =>
                obtain ⟨_, hbi, _⟩ := hbc.mp hcc
                rcases hbi with h1 | h2 | ⟨e, he, hp, hd⟩
                · left; unfold v4IsLimitedBroadcast; simpa using h1
                · right; left; unfold v4IsZeroBroadcast; simpa using h2
                · right; right; left
                  show (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
                  rw [broadcast4_hostOf_iff]; exact ⟨e, he, hp, hd⟩
              | Multicast =>
                obtain ⟨_, hmc_d, _, _, _⟩ := hmc.mp hcc
                right; right; right; unfold v4IsMulticast
                simp only [UScalar.bv_toNat, hmc_d]
            · exfalso
              apply hnoerr .undefinedCode
              rw [hdm_pay]; unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes
              rw [ht8, hbt1]
              refine ⟨by omega, by decide, fun e => hc0_u (UScalar.eq_of_val_eq e)⟩
          refine ⟨.Done, host1, hdeliv_ok, trivial, [], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, Or.inl ?_⟩
          refine ⟨.icmp4 t (wire p.val) (castOf link) .none .discard [], q,
            ⟨hp1v, hacc, hri_none, q.paths, q.owed, hans, rerouted_refl _ _ _, by rw [hnolearn]; cases q; simp⟩,
            rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hnow1_max⟩, hinv1, hlim1_eq, rfl, rfl⟩
      · by_cases hk5 : kind = 5#u8
        · have ht5 : byteAt (payload4 (wire p.val)) 0 = 5 := by rw [hbt0, hk5]; rfl
          have hnolearn (cache : Pmtu4Cache) := pmtu4_no_observe_of_type cache
            (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) (by change byteAt (payload4 (wire p.val)) 0 ≠ 3; omega)
          have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
            rintro ⟨_, q0, pr0, heq4, _, _⟩
            rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
          -- From a host owing nothing (`s.host` itself, or the settled one).
          have hredir_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb) (qx : Whole.State),
              IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
              s.host.now.val ≤ hx.now.val → hx.now.val ≤ max now.val s.host.now.val →
              ∃ h' act st' owed', redirK hx = ok (.Done, h') ∧
                Answer4 (hostOf c e4 e6 g4 g6) ipChoices t qx.paths (wire p.val) (castOf link) act [] st' ∧
                Rerouted (hostOf c e4 e6 g4 g6) st' qx.owed owed' ∧
                IpInv mem c e4 e6 g4 g6 { s with host := h' } { qx with paths := st', owed := owed' } ∧
                h'.now.val = max now.val s.host.now.val ∧ h'.limit.last = hx.limit.last := by
            intro hx qx hinvx hge hle
            obtain ⟨effx, hx1, htickx, heffx, hhx1⟩ := host_tick_val mem hx now
            subst hhx1
            have heffx' : effx.val = max now.val s.host.now.val := by rw [heffx]; omega
            have hinvx1 : IpInv mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx :=
              ipInv_with_now hinvx effx (by rw [heffx]; exact Nat.le_max_left _ _)
            obtain ⟨h', hred_run, hred_res⟩ :=
              handle_redirect_spec mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx hinvx1
                (wire p.val) hwf hwh hclean hp1v (castOf link) haddr d_m hdm hdm_pay
                h.source hsrc msg hmsg_w h8m hcv ht5 t
            obtain ⟨act, st', owed', hans, hrer, hinv', hlim', hnow'⟩ := hred_res
            refine ⟨h', act, st', owed', ?_, hans, hrer, hinv', by rw [hnow']; exact heffx', hlim'⟩
            refine (htick_bindx hx effx _ htickx hinvx.defaults.2.1).trans ?_
            simp only [hred_run, bind_ok]
          by_cases hicmp_pos : s.host.icmp.len > 0#usize
          · obtain ⟨i', n', q0, ds, hsettle, hft, hnnil, hncons, hinv0⟩ :=
              IpLayerFrontFitting.settle_owed_spec mem c e4 e6 g4 g6 s q now t hinv
            have hdeliv_settle : v4.deliver mem s.host now h { cast := cast, link := link } p =
                (if i'.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, { s.host with icmp := i', now := n' })
                 else redirK { s.host with icmp := i', now := n' }) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok]
              simp only [hk8, ↓reduceIte]
              simp only [hk5, ↓reduceIte, hicmp_pos, hsettle, bind_ok]
            have hn_ge : s.host.now.val ≤ n'.val := by
              by_cases hd : ds = []
              · rw [hnnil hd]
              · rw [hncons hd]; exact Nat.le_max_right _ _
            have hn_le : n'.val ≤ max now.val s.host.now.val := by
              by_cases hd : ds = []
              · rw [hnnil hd]; exact Nat.le_max_right _ _
              · rw [hncons hd]
            have hq0 := hft.stateEq
            by_cases hpos1 : i'.len > 0#usize
            · refine ⟨.Done, { s.host with icmp := i', now := n' }, by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte], trivial, ds, q0, hft.runs, hq0,
                hncons, ⟨{ s.host with icmp := i', now := n' }, hinv0, rfl, (fun hd => by rw [hft.same hd, hnnil hd]), hncons⟩, Or.inr ⟨rfl, rfl, hp1v, ?_, hinv0, fun hd => by rw [hft.same hd, hnnil hd]⟩⟩
              rw [← hft.rest]; intro hnil
              have h1 := hinv0.owed.2.2.2.2.2.1
              rw [hnil] at h1
              have h2 : 0 < i'.len.val := hpos1
              simp only [List.length_nil] at h1; omega
            · obtain ⟨h', act, st', owed', hk, hans, hrer, hinv', hnow', hlim'⟩ :=
                hredir_from { s.host with icmp := i', now := n' } q0 hinv0 hn_ge hn_le
              refine ⟨.Done, h', by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte]; exact hk, trivial, ds, q0,
                hft.runs, hq0, fun _ => hnow',
                ⟨{ s.host with icmp := i', now := n' }, hinv0, rfl, (fun hd => by rw [hft.same hd, hnnil hd]), hncons⟩, Or.inl ?_⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], { q0 with paths := st', owed := owed' },
                ⟨hp1v, hacc, hri_none, st', owed', hans, hrer, by simp [hnolearn]⟩,
                rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, hinv', hlim', by rw [hq0], by rw [hq0]⟩
          · obtain ⟨h', act, st', owed', hk, hans, hrer, hinv', hnow', hlim'⟩ :=
              hredir_from s.host q hinv (le_refl _) (Nat.le_max_right _ _)
            have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, h') := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok]
              simp only [hk8, ↓reduceIte]
              simp only [hk5, ↓reduceIte, hicmp_pos]
              exact hk
            refine ⟨.Done, h', hdeliv_ok, trivial, [], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, Or.inl ?_⟩
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], { q with paths := st', owed := owed' },
              ⟨hp1v, hacc, hri_none, st', owed', hans, hrer, by simp [hnolearn]⟩,
              rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hnow'⟩, hinv', hlim', rfl, rfl⟩
        · by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
          · -- ICMPv4 error (types 3, 11, 12) → `v4.quoted`! NEVER bails out on `icmp.len > 0`!
            have htk : byteAt (payload4 (wire p.val)) 0 = 3 ∨
                byteAt (payload4 (wire p.val)) 0 = 11 ∨ byteAt (payload4 (wire p.val)) 0 = 12 := by
              rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
            have hcond_f : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = false := by
              rcases hkerr with rfl | rfl | rfl <;> decide
            have heq4_some : errorQuote4 (icmp4Message (payload4 (wire p.val))) = some ((payload4 (wire p.val)).drop 8) := by
              unfold icmp4Message errorQuote4
              rcases htk with h | h | h <;> simp [h]
            obtain ⟨act, hans⟩ := answer4_of_error_kind c e4 e6 g4 g6 t q.paths (wire p.val) (castOf link)
              d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk
            let packet := wire p.val
            let cfg := hostOf c e4 e6 g4 g6
            let received := q.pmtu4.observeIcmp cfg packet (castOf link)
            have dstBytes : destination4 packet = natBytes 4 h.destination.val := by
              exact address_bytes packet 16 h.destination (by exact hwf.1) hdst
            have localEq : cfg.local4 (destination4 packet) = true ↔ IsLocal4 e4 h.destination := by
              rw [dstBytes]
              exact local4_hostOf_iff c e4 e6 g4 g6 h.destination
            have linkEq : castOf link ≠ .broadcast ↔ link ≠ .Broadcast := by
              cases link <;> simp [castOf]
            have typeEq : icmpType (payload4 packet) = 3 ↔ kind = 3#u8 := by
              change byteAt (payload4 (wire p.val)) 0 = 3 ↔ _
              rw [hbt0]
              exact ⟨fun v => UScalar.eq_of_val_eq v, fun v => congrArg UScalar.val v⟩
            have codeEq : icmpCode (payload4 packet) = 4 ↔ code = 4#u8 := by
              change byteAt (payload4 (wire p.val)) 1 = 4 ↔ _
              rw [hbt1]
              exact ⟨fun v => UScalar.eq_of_val_eq v, fun v => congrArg UScalar.val v⟩
            have mtuFloor : 68 ≤ cfg.mtu4 := by
              change 68 ≤ c.mtu.val
              have bound := hinv.cfgOk.1
              split at bound <;> omega
            obtain ⟨slots, selected, learned, floor⟩ : ∃ slots : Std.Array PathMtu4 61#usize,
                (if kind = 3#u8 then
                   if code = 4#u8 then do
                     let (c4, local4) ← match cast with
                       | .Ours => ok (v4.Cast4.Ours, true)
                       | .Broadcast => ok (v4.Cast4.Broadcast, false)
                       | .Multicast => ok (v4.Cast4.Multicast, false)
                       | .Not => ok (v4.Cast4.Not, false)
                       | .Acquiring => ok (v4.Cast4.Acquiring, false)
                     let h2 ← if local4 then v4.fragmentation_needed mem host1 h.destination msg else ok host1
                     ok (h2, ({ cast := c4, link := link } : v4.Arrived))
                   else ok (host1, ({ cast := cast, link := link } : v4.Arrived))
                 else ok (host1, ({ cast := cast, link := link } : v4.Arrived))) =
                    ok ({ host1 with pmtu4 := slots }, ({ cast := cast, link := link } : v4.Arrived)) ∧
                IpLayerPmtu.ipv4CacheOf slots = received ∧
                ∀ row ∈ slots.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val := by
              by_cases enable : kind = 3#u8 ∧ code = 4#u8 ∧ cast = .Ours
              · obtain ⟨slots, native, cache, floor⟩ :=
                  fragmentation_needed_observed mem host1 h.destination msg h8m cfg.mtu4 mtuFloor
                    hinv.cfgOk.2.1 hinv1.pmax.1 hinv1.pmtu4.2
                refine ⟨slots, ?_, ?_, floor⟩
                · simp only [enable.1, enable.2.1, enable.2.2, ↓reduceIte, bind_ok, native]
                  change (do
                    let h2 ← if true = true then ok { host1 with pmtu4 := slots } else ok host1
                    ok (h2, ({ cast := .Ours, link := link } : v4.Arrived))) = _
                  simp
                have lc := localEq.mpr (hours.mp enable.2.2).2.1
                have lk := linkEq.mpr (hours.mp enable.2.2).2.2
                have good : Wire.onesSum (FictionetSpec.Ip.toWire (payload4 packet)) = 65535 := hcv
                have msgRead : wire msg.val = payload4 packet := hmsg_w
                rw [cache, msgRead, ← hinv1.pmtu4.1, ← dstBytes]
                simp [received, Pmtu4Cache.observeIcmp, lc, lk, good, typeEq.mpr enable.1,
                  codeEq.mpr enable.2.1]
              · refine ⟨host1.pmtu4, ?_, ?_, hinv1.pmtu4.2⟩
                · by_cases k : kind = 3#u8
                  · by_cases cc : code = 4#u8
                    · have nc : cast ≠ .Ours := fun eq => enable ⟨k, cc, eq⟩
                      cases cast <;> simp [k, cc] at nc ⊢
                    · simp [k, cc]
                  · simp [k]
                · unfold received Pmtu4Cache.observeIcmp
                  dsimp only
                  split
                  · rename_i qualifies
                    exact False.elim (enable ⟨typeEq.mp qualifies.2.2.2.1,
                      codeEq.mp qualifies.2.2.2.2.1,
                      hours.mpr ⟨haddr, localEq.mp qualifies.1, linkEq.mp qualifies.2.1⟩⟩)
                  · exact hinv1.pmtu4.1.symm
            let host2 := { host1 with pmtu4 := slots }
            let q2 := { q with pmtu4 := received }
            have hinv2 : IpInv mem c e4 e6 g4 g6 { s with host := host2 } q2 :=
              { hinv1 with pmtu4 := ⟨learned.symm, floor⟩ }
            obtain ⟨ou, hou, hq_out⟩ := ok_of_spec
              (quoted_spec mem c e4 e6 g4 g6 hinv.cfgOk host2 s4
                (by change mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host1.v4 = _; rw [hhost1_eq]; exact hs4)
                (by change host1.v4_len.val ≤ _; rw [hhost1_eq]; exact hs4le)
                (by rw [show host2.v4_len = host1.v4_len from rfl, hhost1_eq]; exact hs4eq) h
                { cast := cast, link := link } p packet rfl hwf hhl htl httl hsrc hdst
                h8 hcast_ne haddr hours hbc)
            cases ou with
            | none =>
              have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host2) := by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok, hcode_op, bind_ok]
                simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true, selected, bind_ok]
                change (do
                  let out ← v4.quoted mem host2 h { cast := cast, link := link } p
                  match out with
                  | none => ok (fictionet_core.layer.Arrival.Done, host2)
                  | some e => ok (fictionet_core.layer.Arrival.Up e, host2)) = _
                simp only [hou, bind_tc_ok]
              have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
                rintro ⟨_, q0, pr0, heq4, hqp0, hup0⟩
                rw [heq4_some, Option.some.injEq] at heq4; subst heq4
                have hpr1 : pr0 = 1 := hq_out pr0 hqp0
                simp [hostOf, RfcFormIpReading.ipHostOf, hpr1] at hup0
              refine ⟨.Done, host2, hdeliv_ok, trivial, [], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, Or.inl ?_⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], q2,
                ⟨hp1v, hacc, hri_none, q.paths, q.owed, hans, rerouted_refl _ _ _, by simp [q2, received, cfg, packet]⟩,
                rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hnow1_max⟩, hinv2, hlim1_eq, rfl, rfl⟩
            | some u =>
              obtain ⟨pr, spec_e, te, hqp, hpr_ne1, hsp_e, _, hrup⟩ := hq_out
              have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Up u, host2) := by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok, hcode_op, bind_ok]
                simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true, selected, bind_ok]
                change (do
                  let out ← v4.quoted mem host2 h { cast := cast, link := link } p
                  match out with
                  | none => ok (fictionet_core.layer.Arrival.Done, host2)
                  | some e => ok (fictionet_core.layer.Arrival.Up e, host2)) = _
                simp only [hou, bind_tc_ok]
              have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
                refine ⟨hacc, hp1v, fun _ => ⟨hcv, h8, Or.inl ⟨?_, ?_⟩⟩⟩
                · change icmpError4 (byteAt (payload4 (wire p.val)) 0) = true
                  rcases htk with e | e | e <;> simp [icmpError4, e]
                · change byteAt (payload4 (wire p.val)) 0 ≠ 4; omega
              have hri_err : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
                  (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) :=
                ⟨hia, by simp [hostOf, RfcFormIpReading.ipHostOf, hpr_ne1], (payload4 (wire p.val)).drop 8,
                  heq4_some, hqp, spec_e, hsp_e, rfl⟩
              refine ⟨.Up u, host2, hdeliv_ok, trivial, [], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, Or.inl ?_⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link)
                  (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) act [], q2,
                ⟨hp1v, hacc, hri_err, q.paths, q.owed, hans, rerouted_refl _ _ _, by simp [q2, received, cfg, packet]⟩,
                rfl, rfl, ⟨_, rfl, hrup, fun _ _ heq => by rw [heq] at hrup; exact False.elim hrup⟩, rfl, Or.inr ⟨rfl, hnow1_max⟩, hinv2, hlim1_eq, rfl, rfl⟩
          · -- All other ICMPv4 kinds (`∉ {8, 5, 3, 11, 12}`): quiet!
            have hne3 : kind ≠ 3#u8 := fun e => hkerr (Or.inl e)
            have hne11 : kind ≠ 11#u8 := fun e => hkerr (Or.inr (Or.inl e))
            have hne12 : kind ≠ 12#u8 := fun e => hkerr (Or.inr (Or.inr e))
            have hcond_t : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = true := by
              simp [hne3, hne11, hne12]
            have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok]
              simp only [hk8, ↓reduceIte, hk5, hcond_t]
            have hne3v : byteAt (payload4 (wire p.val)) 0 ≠ 3 := fun e => hne3 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne5v : byteAt (payload4 (wire p.val)) 0 ≠ 5 := fun e => hk5 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne8v : byteAt (payload4 (wire p.val)) 0 ≠ 8 := fun e => hk8 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne11v : byteAt (payload4 (wire p.val)) 0 ≠ 11 := fun e => hne11 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne12v : byteAt (payload4 (wire p.val)) 0 ≠ 12 := fun e => hne12 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
              rintro ⟨_, q0, pr0, heq4, _, _⟩
              rw [errorQuote4_icmp4Message_ne _ hne3v hne11v hne12v] at heq4; cases heq4
            have hans : ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire p.val) (castOf link) act [] q.paths := by
              by_cases hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
              · by_cases herr : ∃ e, Icmp4HasError d_m.payload e
                · exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun hne => False.elim (let ⟨e, he⟩ := herr; hne e he),
                    fun _ => ⟨rfl, rfl, rfl⟩⟩, fun h => absurd hia h⟩⟩
                · obtain ⟨_, _, hkind⟩ := hia.2.2 none
                  obtain ⟨x, hx⟩ := valid_icmp4_meaning (payload4 (wire p.val)) h8 hkind
                  rw [← hdm_pay] at hx
                  cases hx_case : x with
                  | echo _ _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne8v
                  | destinationUnreachable _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne3v
                  | timeExceeded _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne11v
                  | parameterProblem _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne12v
                  | redirect _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne5v
                  | echoReply c0 id0 sq0 data0 =>
                    rw [hx_case] at hx
                    exact ⟨.toIcmpUser (.echoReply c0 id0 sq0 data0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | sourceQuench c0 q0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | timestamp c0 id0 sq0 o0 r0 t0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, Or.inr ⟨rfl, Or.inl rfl⟩⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | timestampReply c0 id0 sq0 o0 r0 t0 =>
                    rw [hx_case] at hx
                    exact ⟨.toIcmpUser (.timestampReply c0 id0 sq0 o0 r0 t0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | informationRequest c0 id0 sq0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | informationReply c0 id0 sq0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | unknown t0 c0 rest0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
              · exact ⟨.discard, ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
            obtain ⟨act, hans⟩ := hans
            refine ⟨.Done, host1, hdeliv_ok, trivial, [], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, Or.inl ?_⟩
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], q,
              ⟨hp1v, hacc, hri_none, q.paths, q.owed, hans, rerouted_refl _ _ _, by rw [pmtu4_no_observe_of_type _ _ _ _ hne3v]; cases q; simp⟩,
              rfl, rfl, rfl, rfl, Or.inr ⟨rfl, hnow1_max⟩, hinv1, hlim1_eq, rfl, rfl⟩
  · -- Non-ICMPv4 transport delivery (`v4.datagram`): NEVER bails out on `icmp.len > 0`!
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
    obtain ⟨pkt, hpkt_op, hpkt_eq, _⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
          { «end» := h.total_len } ⦃ sl => sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hpkt_w : wire pkt.val = datagram4 (wire p.val) := by
      rw [hpkt_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
    obtain ⟨dg, hdg, hdg_pkt, _, spec_d, ifaces, hsp_d, hif_d, hrdg⟩ :=
      datagram_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq h cast link pkt
        (wire p.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst hcast_ne hcast_acq haddr hours hbc
    have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p =
        ok (.Up (.Upward (.Transport h.protocol dg)), s.host) := by
      unfold v4.deliver; simp only [hicmp_n, hp1, ↓reduceIte, hpkt_op, bind_ok, hdg]
    refine ⟨.Up (.Upward (.Transport h.protocol dg)), s.host, hdeliv_ok, trivial, [], q, .nil rfl, rfl, (fun h => absurd rfl h), ⟨s.host, hinv, rfl, (fun _ => rfl), (fun h => absurd rfl h)⟩, Or.inl ?_⟩
    refine ⟨.recv4 (wire p.val) (castOf link) (.transport (v4Protocol (wire p.val))
        (received4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) spec_d ifaces)), q,
      ⟨Or.inl ⟨hacc, rfl, hp1v, by simp [hostOf, RfcFormIpReading.ipHostOf, hp1v], spec_d, ifaces, hsp_d, hif_d, rfl⟩,
        fun h => hp1v h.1, fun h => absurd hwh h.2.2.2, rfl⟩,
      rfl, rfl, ⟨_, rfl, ⟨hpr, hrdg⟩, fun _ _ heq => by
        injection heq with heq; injection heq with _ heq; subst heq
        have htl20 : 20 ≤ v4TotalLength (wire p.val) := by have := hwf.2.2.1; have := hwf.2.2.2.1; omega
        have hlen_dg : dg.packet.length = v4TotalLength (wire p.val) := by
          rw [hdg_pkt]; omega
        have hv4_dg : byteAt (wire dg.packet.val) 0 / 16 = 4 := by
          rw [hdg_pkt, hpkt_w]; unfold datagram4 byteAt; rw [List.getElem?_take_of_lt (by omega)]
          exact hwf.2.1
        exact ⟨by omega, hv4_dg⟩⟩, rfl, Or.inl ⟨rfl, rfl⟩, hinv, rfl, rfl, rfl⟩


end IpLayerV4

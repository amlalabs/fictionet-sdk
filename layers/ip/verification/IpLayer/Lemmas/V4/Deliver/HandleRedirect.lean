import Ipv4Rejoin
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Inv.IpInv.FrameTactic

/-! # IP layer proofs: V4 Deliver

This file: `handle_redirect_spec`, `valid_icmp4_meaning`, `match_cast_not`, `be32_from_octets`, `be16_from_octets`, `address_bytes`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The answer of the whole host to a received ICMPv4 Redirect `w`: the action `act`, the
paths `st'` and owed frames `owed'` after it, and the host `h'` that implements it. -/
structure RedirectReply
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (t : Nat) (w : List UInt8)
    (link : StackBoundary.LinkCast) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (act : Icmp4Action)
    (st' : HostPaths) (owed' : List StackBoundary.Frame) : Prop where
  answer : Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act [] st'
  rerouted : Rerouted (hostOf c e4 e6 g4 g6) st' q.owed owed'
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' }
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now

/-- What `v4.handle_redirect` does with a received ICMPv4 Redirect `w`. -/
structure HandleRedirectPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (t : Nat) (w : List UInt8)
    (link : StackBoundary.LinkCast) (sender : U32) (msg : Slice U8)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : v4.handle_redirect mem s.host sender msg = ok h'
  reply : ∃ act st' owed', RedirectReply mem c e4 e6 g4 g6 s q t w link h' act st' owed'

theorem handle_redirect_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (sender : U32) (hsender : sender.val = v4Src w)
    (msg : Slice U8) (hmsg : wire msg.val = payload4 w)
    (h8 : 8 ≤ msg.length) (hcv : ChecksumVerifies (payload4 w))
    (ht5 : byteAt (payload4 w) 0 = 5) (t : Nat) :
    ∃ h', HandleRedirectPost mem c e4 e6 g4 g6 s q t w link sender msg h' := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
    specDest_choice c e4 e6 g4 g6 w hw.1 link haddr d_m hdm
  have hmlen : (payload4 w).length = msg.length := by rw [← hmsg, wire_length]
  have hbyte : ∀ i (hi : i < msg.length), byteAt (payload4 w) i = (msg.val[i]'(by simpa [Slice.length] using hi)).val := by
    intro i hi
    rw [← hmsg, byteAt_wire msg.val i (by simpa [Slice.length] using hi)]
  have hdm_src : d_m.header.src = addr4 (source4 w) := by
    obtain ⟨d', _, hm⟩ := meaning4_fields w hw hclean.1
    have : d' = d_m := Option.some.inj (hm.meaning.symm.trans hdm)
    rw [← this, hm.src_eq]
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
      ∃ act st' owed', RedirectReply mem c e4 e6 g4 g6 s q t w link s.host act st' owed' := by
    intro hok_noerr
    by_cases herr : ∃ e, Icmp4HasError d_m.payload e
    · refine ⟨.discard, q.paths, q.owed, {
        answer := ⟨fun _ => ⟨d_m, hdm, fun hno => False.elim (by obtain ⟨e, he⟩ := herr; exact hno e he),
          fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩,
        rerouted := rerouted_refl _ _ _, inv := hinv, limit_last := rfl, now_kept := rfl }⟩
    · push Not at herr
      obtain ⟨act, hans⟩ := hok_noerr (fun e => herr e)
      exact ⟨act, q.paths, q.owed, {
      answer := hans,
      rerouted := rerouted_refl _ _ _, inv := hinv, limit_last := rfl, now_kept := rfl }⟩
  -- Helper to produce `Icmp4HasError` witness directly:
  have herr_disc : (∃ e, Icmp4HasError (payload4 w) e) →
      ∃ act st' owed', RedirectReply mem c e4 e6 g4 g6 s q t w link s.host act st' owed' := by
    intro ⟨e, he⟩
    refine ⟨.discard, q.paths, q.owed, {
      answer := ⟨fun _ => ⟨d_m, hdm, fun hno => False.elim (hno e (by rw [hdm_pay]; exact he)),
      fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩,
      rerouted := rerouted_refl _ _ _, inv := hinv, limit_last := rfl, now_kept := rfl }⟩
  by_cases hlt28 : Slice.len msg < 28#usize
  · refine ⟨s.host, { run := by unfold v4.handle_redirect; simp [hlt28], reply := ?_ }⟩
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
  · refine ⟨s.host, { run := by unfold v4.handle_redirect; simp only [hlt28, hcode, hcode3, ↓reduceIte, bind_ok], reply := ?_ }⟩
    have hcgt3 : 3 < code.val := by scalar_tac
    have hmean5_gt : icmp4Meaning d_m.payload = some (.redirect code.bv (BitVec.ofNat 32 (be32 (payload4 w) 4)) ((payload4 w).drop 8)) := by
      rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
      rw [ht5, hcode_b]
      have hc_bv : BitVec.ofNat 8 code.val = code.bv :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt code)]; rfl)
      rw [hc_bv]
      simp [show ¬ (payload4 w).length < 8 by omega]
    exact hdisc (fun hnoerr => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
      Answer4ResponseFields.spec (now := t) {
          x := (.redirect code.bv (BitVec.ofNat 32 (be32 (payload4 w) 4)) ((payload4 w).drop 8)),
          dest_spec := spec_c, meaning := hmean5_gt,
          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
          received_clock := 0, transmitted_clock := 0,
          allowed := ⟨hown_c, hdst_c, hmean5_gt, Or.inr (Or.inr ⟨Or.inr (by simp; omega), rfl⟩)⟩,
          outcome := ⟨rfl, rfl⟩ },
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
           let i13a ← gw >>> 24#i32
           let i14a ← gw >>> 28#i32
           if (i13a = 0#u32) || (i14a = 14#u32) then ok s.host
           else
             let b2 ← v4.broadcast_hop4 mem s.host gw
             if b2 then ok s.host
             else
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
  · refine ⟨s.host, { run := by rw [hpre_eq]; simp only [hbadq, ↓reduceIte], reply := ?_ }⟩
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
        Answer4ResponseFields.spec (now := t) {
            x := _, dest_spec := spec_c, meaning := hmean5,
            spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
            received_clock := 0, transmitted_clock := 0,
            allowed := ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inr ⟨Or.inl hqp_none, rfl⟩)⟩,
            outcome := ⟨rfl, rfl⟩ },
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
    · -- `qihl < 5` -> `quotedProtocol = none`!
      have hlt5 : v4Ihl ((payload4 w).drop 8) < 5 := by
        have : (qb0 &&& 15#u8).val < 5 := by scalar_tac
        omega
      have hqp_none : quotedProtocol ((payload4 w).drop 8) = none := by
        unfold quotedProtocol; simp [show ¬ v4Ihl ((payload4 w).drop 8) ≥ 5 by omega]
      exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
        Answer4ResponseFields.spec (now := t) {
            x := _, dest_spec := spec_c, meaning := hmean5,
            spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
            received_clock := 0, transmitted_clock := 0,
            allowed := ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inr ⟨Or.inl hqp_none, rfl⟩)⟩,
            outcome := ⟨rfl, rfl⟩ },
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
    refine ⟨s.host, { run := by rw [hpre_eq, hbadq_f]; simp [hbon], reply := ?_ }⟩
    have hnot_arr := hbon_spec rfl
    exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
      Answer4ResponseFields.spec (now := t) {
          x := _, dest_spec := spec_c, meaning := hmean5,
          spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
          received_clock := 0, transmitted_clock := 0,
          allowed := ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inl (by
          dsimp only; rw [UScalar.bv_toNat]; exact hnot_arr), rfl⟩)⟩,
          outcome := ⟨rfl, rfl⟩ },
      fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
  | true =>
    obtain ⟨top, htop, htopv⟩ := ok_of_spec (show gw >>> 24#i32 ⦃ v => v.val = gw.val >>> 24 ⦄ by
      step as ⟨v, hv, _⟩; exact hv)
    obtain ⟨nib, hnib, hnibv⟩ := ok_of_spec (show gw >>> 28#i32 ⦃ v => v.val = gw.val >>> 28 ⦄ by
      step as ⟨v, hv, _⟩; exact hv)
    by_cases hlow : top = 0#u32 ∨ nib = 14#u32
    · -- RFC 1122 3.2.1.3: a gateway in 0.0.0.0/8 or a multicast one is dropped (`¬ RedirectAcceptable4`)
      refine ⟨s.host, { run := by rcases hlow with h | h <;> simp [hpre_eq, hbon, htop, hnib, h], reply := ?_ }⟩
      exact hdisc (fun hnoerr => ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv
          (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
        ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hmean5,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩,
              outcome := ⟨rfl, ⟨fun hacc => (by
              exfalso
              obtain ⟨_, _, _, _, _, h0, h14⟩ := hacc
              rw [UScalar.bv_toNat, natBytes4_head_toNat] at h0 h14
              rw [Nat.shiftRight_eq_div_pow] at htopv hnibv h0 h14
              rcases hlow with h | h <;> subst h
              · exact h0 (by rw [← htopv]; rfl)
              · rw [Nat.div_div_eq_div_mul] at h14; exact h14 (by have : (14#u32 : U32).val = 14 := rfl; omega)),
              fun _ => Or.inl rfl⟩⟩ },
          fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩,
          fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
            unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩⟩)
    simp only [not_or] at hlow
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
    obtain ⟨bb, hbb, hbb_eq⟩ := ok_of_spec (broadcast_hop4_spec mem s.host s4 hs4 hs4le gw)
    rw [hs4eq] at hbb_eq
    cases bb
    case true =>
      -- RFC 1122 3.3.6: a broadcast gateway is dropped (`¬ RedirectAcceptable4`)
      refine ⟨s.host, { run := by rw [hpre_eq, hbadq_f]; simp [hbon, htop, hnib, hbb], reply := ?_ }⟩
      exact hdisc (fun hnoerr => ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv
          (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
        ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hmean5,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩,
              outcome := ⟨rfl, ⟨fun hacc => (by
              exfalso
              obtain ⟨_, _, hrem, _, hleg, -⟩ := hacc
              dsimp only at hrem hleg
              rw [UScalar.bv_toNat] at hleg
              have hnb := bcastHop4_false_of_legal hleg rfl hrem
              rw [hnb] at hbb_eq; cases hbb_eq),
              fun _ => Or.inl rfl⟩⟩ },
          fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩,
          fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
            unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩⟩)
    have hgw_nb : bcastHop4 e4 gw = false := hbb_eq.symm
    clear hbb_eq
    obtain ⟨bdir, hbdir, hbdir_eq⟩ := ok_of_spec
      (is_direct4_spec mem s.host e6 g4 g6 s4 hs4 hs4le qsrc qdst (.of_off mem (hinv.cfgEq ▸ hinv.anyIpOff) _))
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
      simp only [Bool.false_eq_true, ↓reduceIte, hbon, htop, hnib, hlow, decide_false, Bool.or_false, hbb, hqtos, hs0, hs1, hs2, hs3,
        hd0, hd1, hd2, hd3, hbdir, lift, bind_ok, qsrc, qdst]
    cases bdir with
    | true =>
      -- Direct destination: `¬ RedirectAcceptable4`, so `.updateRoute` with `st' = q.paths` satisfies `Answer4`!
      refine ⟨s.host, { run := by rw [hstep_dir]; rfl, reply := ?_ }⟩
      exact hdisc (fun hnoerr => ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv
          (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
        ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hmean5,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩,
              outcome := ⟨rfl, ⟨fun hacc => (by
              exfalso
              have hdt := hacc.2.2.1
              dsimp only at hdt
              rw [hqsrc_w, hqdst_bv] at hdt
              change direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false at hdt
              rw [← hbdir_eq] at hdt; cases hdt),
              fun _ => Or.inl rfl⟩⟩ },
          fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩,
          fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
            unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩⟩)
    | false =>
      obtain ⟨ohop, hohop, hohop_eq⟩ := ok_of_spec
        (next_hop4_for_at_spec mem s.host s4 hs4 hs4le hinv.routes4Empty qsrc qdst qtos s.host.now
          (.of_off mem (hinv.cfgEq ▸ hinv.anyIpOff) _))
      rw [hinv.cfgEq, hs4eq] at hohop_eq
      cases ohop with
      | none =>
        refine ⟨s.host, { run := by rw [hstep_dir]; simp [hohop], reply := ?_ }⟩
        have hnofh : ¬ FirstHop (hostOf c e4 e6 g4 g6) q.paths kq (natBytes 4 sender.val) := by
          rw [firstHop4_iff_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths]
          rintro ⟨y, hy, _⟩; rw [← hohop_eq] at hy; cases hy
        exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hmean5,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inr (by
              dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, hdm_src, hsrc_nb, addr4_natBytes sender, UScalar.bv_toNat]
              exact hnofh), rfl⟩)⟩,
              outcome := ⟨rfl, rfl⟩ },
          fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
      | some hop =>
        by_cases hne : hop != sender
        · refine ⟨s.host, { run := by rw [hstep_dir]; simp only [hohop, bind_ok, hne, Bool.false_eq_true, ↓reduceIte], reply := ?_ }⟩
          have hhop_ne : hop ≠ sender := bne_iff_ne.mp hne
          have hnofh : ¬ FirstHop (hostOf c e4 e6 g4 g6) q.paths kq (natBytes 4 sender.val) := by
            rw [firstHop4_iff_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths]
            rintro ⟨y, hy, hnb⟩
            rw [← hohop_eq] at hy; injection hy with hy; subst hy
            exact hhop_ne (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hnb.symm))
          exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
                x := _, dest_spec := spec_c, meaning := hmean5,
                spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                received_clock := 0, transmitted_clock := 0,
                allowed := ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inr (by
                dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, hdm_src, hsrc_nb, addr4_natBytes sender, UScalar.bv_toNat]
                exact hnofh), rfl⟩)⟩,
                outcome := ⟨rfl, rfl⟩ },
            fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
        · -- Matching sender: update the Redirect cache!
          have hndir_f : direct4 (hostOf c e4 [] [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := by
            rw [← direct4_indep c e4 e6 g4 g6]; exact hbdir_eq.symm
          obtain ⟨i21, i22, back, hredirPost⟩ :=
            redirect_apply mem c e4 e6 g4 g6 s q hinv qsrc qdst qtos gw hndir_f hgw_nb
          have hrun1 := hredirPost.stage1_run; have hrun2 := hredirPost.reroute_run
          have hc22 := hredirPost.count_eq; have hsz22 := hredirPost.size_eq
          have howes22 := hredirPost.owes; have hok22 := hredirPost.owed_ok
          let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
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
              exact ⟨fun hc => (by cases hc), fun _ => Or.inl (RedirectRoute.spec {
                rs := qsrc, rd := qdst, rt := qtos, rg := gw
                redir_eq := by simp [redirOf, h']
                key_eq := rfl
                gateway_eq := rfl })⟩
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
            IpInvFrame.inv_frame hinv [.last4, .icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .last4Until, .redirect4Src,
                  .redirect4Dst, .redirect4Tos, .redirect4Set, .redirect4Gw] [.paths, .owed]
                (by ip_frame_same [hredirPost.count_eq, hredirPost.size_eq])
                (by ip_frame_same)
                (by
                  ip_frame_rest
                  case last4 => exact fun _ _ hc => by simp [h'] at hc
                  case last4Redir => exact fun _ => rfl
                  case redirGateway =>
                    exact fun _ => ⟨gw4_usable_of_hop4For_some c e4 (redirOf s.host) qsrc qdst qtos _
                      hndir_f hohop_eq.symm (fun rs rd rt rg h => (hinv.redir_usable rs rd rt rg h).1), hgw_nb⟩
                  case owed => exact howes22
                  case owedOk =>
                    exact fun f' hf' => by
                        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
                        rw [hredir_h']
                        exact hok22 f hf
                  case paths => exact hp'
                  case pmtu => exact hinv.pmtu)
          have hred_ok : Redirected q.paths (source4 w) kq (natBytes 4 gw.val) st' :=
            RedirectedFields.spec {
              route_set := by simp [HostPaths.route, st'],
              routes_from := fun e he => Or.inr (by simpa [st'] using he),
              failed_eq := rfl, paths_eq := rfl, positive_kept := Or.inl rfl }
          have hrerouted : Rerouted (hostOf c e4 e6 g4 g6) st' q.owed owed' := by
            refine rerouted_map _ _ _ _ (fun f hf => ?_)
            refine ⟨by rw [redirFrame_bytes], by rw [redirFrame_tos], Or.inr ?_⟩
            have hfh := ((hok22 f hf).2.2.2 st' (by rw [← hredir_h']; exact hp')).1
            simp only [redirFrame_bytes] at hfh
            unfold Whole.frameKey
            exact hfh
          refine ⟨h', { run := by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, hohop, hne, bind_ok]; rw [hrun1, bind_ok, hrun2, bind_ok], reply := ?_ }⟩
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
              (code.bv.toNat = 1 ∨ code.bv.toNat = 3), st', owed', {
            answer := ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (now := t) {
                  x := _, dest_spec := spec_c, meaning := hmean5,
                  spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                  received_clock := 0, transmitted_clock := 0,
                  allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩,
                  outcome := ⟨rfl, ⟨fun _ => by dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hred_ok,
                  fun _ => Or.inr (by dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hred_ok)⟩⟩ },
              fun ⟨e, he⟩ => False.elim (hno_err e he)⟩,
             fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
               unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩,
            rerouted := hrerouted, inv := hinv', limit_last := rfl, now_kept := rfl }⟩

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

theorem address_bytes (w : List UInt8) (i : Nat) (x : U32)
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

private theorem lower_path_unicast_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (dst : U32) (t : fictionet_interface_datagrams.TooBig)
    (total headerLen : U16)
    (huni : dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14)
    (hq : t.quoted = (total, headerLen)) :
    v4.lower_path mem h dst t =
      (if (decide (total ≤ 68#u16) || decide (total ≤ headerLen)) = true then ok h
       else do
         let announced ← lift (UScalar.cast .U16 t.mtu)
         if announced = 0#u16 then do
           let i ← Host.payload_max4 mem h dst
           let i1 ← lift (UScalar.cast .U32 v4.HEADER)
           let estimate ← i + i1
           let i2 ← lift (core.convert.num.FromU32U16.from total)
           let corrected ←
             if i2 ≥ estimate then ok (core.num.U16.saturating_sub total headerLen)
             else ok total
           v4.lower_path_loop mem h dst corrected
             (Array.make 9#usize [32000#u16, 17914#u16, 8166#u16, 4352#u16, 2002#u16, 1492#u16, 1006#u16, 508#u16, 296#u16])
             0#usize
         else if announced < total then do
           let i ← lift (core.cmp.impls.OrdU16.max announced 68#u16)
           Host.lower_pmtu4 mem h dst i
         else ok h) := by
  unfold v4.lower_path
  rw [unicast4_native dst, bind_ok, ite_eq_left (decide_eq_true huni), hq]
  rfl

/-- For a unicast IPv4 destination with a valid quoted packet and nonzero
announced MTU smaller than the quoted total length, `v4.lower_path` delegates
directly to `Host.lower_pmtu4` with the `68`-octet floor applied. -/
theorem lower_path_announced_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (dst : U32) (t : fictionet_interface_datagrams.TooBig)
    (total headerLen : U16)
    (huni : dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14)
    (hq : t.quoted = (total, headerLen))
    (hgt68 : 68 < total.val) (hgthdr : headerLen.val < total.val)
    (hnonzero : (UScalar.cast .U16 t.mtu : U16) ≠ 0#u16)
    (hless : (UScalar.cast .U16 t.mtu : U16) < total) :
    v4.lower_path mem h dst t =
      Host.lower_pmtu4 mem h dst
        (core.cmp.impls.OrdU16.max (UScalar.cast .U16 t.mtu) 68#u16) := by
  rw [lower_path_unicast_eq mem h dst t total headerLen huni hq]
  have h1 : ¬ (total ≤ 68#u16) := by
    change ¬ total.val ≤ 68
    omega
  have h2 : ¬ (total ≤ headerLen) := by
    change ¬ total.val ≤ headerLen.val
    omega
  have hcond : (decide (total ≤ 68#u16) || decide (total ≤ headerLen)) = false := by
    simp [h1, h2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hnonzero, hless]

/-- Lowering an IPv4 path estimate from a transport-validated `TooBig` report
changes only the IPv4 path MTU table, matches `Pmtu4Cache.learn` at `h.now` for
unicast destinations, preserves the `[68, link]` bounds and every other bucket,
and never raises an existing estimate. -/
theorem lower_path_observed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (dst : U32)
    (t : fictionet_interface_datagrams.TooBig) (link : Nat)
    (hlink : 68 ≤ link) (hwidth : link ≤ 65535)
    (hpayload : h.payload_max.1.val = link - 20)
    (hexp : 0 < h.config.path_mtu_expiry_ms.1.val)
    (entries : Slice PathMtu4) (view : IpLayerPmtu.Pmtu4View mem h entries)
    (bounds : ∀ row ∈ entries.val.take h.path_mtu_entries.1.val,
      row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val ∧ row.mtu.val ≤ link) :
    ∃ (p : P4) (learned : Bool) (updated : Slice PathMtu4),
      v4.lower_path mem h dst t = ok { h with pmtu4 := p, has_pmtu4 := learned } ∧
      IpLayerPmtu.Pmtu4View mem { h with pmtu4 := p, has_pmtu4 := learned } updated ∧
      IpLayerPmtu.ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 =
        (if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
         then (IpLayerPmtu.ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1).learn
           link dst.bv (t.mtu.val % 65536) t.quoted.1.val t.quoted.2.val
         else IpLayerPmtu.ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1) ∧
      (∀ row ∈ updated.val.take h.path_mtu_entries.1.val,
        row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val ∧ row.mtu.val ≤ link) ∧
      (∀ other : U32,
        other.val % h.path_mtu_entries.1.val ≠ dst.val % h.path_mtu_entries.1.val →
        IpLayerPmtu.pathSlot4 updated h.path_mtu_entries.1.val other =
          IpLayerPmtu.pathSlot4 entries h.path_mtu_entries.1.val other) ∧
      (600000 ≤ h.config.path_mtu_expiry_ms.1.val → ∀ c : Pmtu4Cache,
        IpLayerPmtu.estimates4 c =
          IpLayerPmtu.ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 →
        IpLayerPmtu.Times4 entries h.path_mtu_entries.1.val h.now.val h.config.path_mtu_expiry_ms.1 c →
        IpLayerPmtu.Times4 updated h.path_mtu_entries.1.val h.now.val h.config.path_mtu_expiry_ms.1
          (if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
           then c.learnAt link dst.bv (t.mtu.val % 65536) t.quoted.1.val t.quoted.2.val h.now.val
           else c)) ∧
      (∀ i, (h.path_mtu_entries.1.val ≤ i ∨ i ≠ dst.val % h.path_mtu_entries.1.val) →
        updated.val[i]? = entries.val[i]?) := by
  have floor : ∀ row ∈ entries.val.take h.path_mtu_entries.1.val,
      row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val :=
    fun row hmem hne => (bounds row hmem hne).1
  by_cases unicast : dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
  · rcases hq : t.quoted with ⟨total, headerLen⟩
    rw [lower_path_unicast_eq mem h dst t total headerLen unicast hq, ite_eq_left unicast]
    dsimp only
    unfold Pmtu4Cache.learn
    by_cases small : total.val ≤ 68 ∨ total.val ≤ headerLen.val
    · have hcond : (decide (total ≤ 68#u16) || decide (total ≤ headerLen)) = true := by
        rcases small with h1 | h2
        · have : total ≤ 68#u16 := h1
          simp [this]
        · have : total ≤ headerLen := h2
          simp [this]
      refine ⟨h.pmtu4, h.has_pmtu4, entries, by simp only [hcond, ↓reduceIte], view,
        by simp [small], bounds, fun _ _ => rfl, fun _ cc _ times => ?_, fun _ _ => rfl⟩
      rw [ite_eq_left unicast]
      have hnone : cc.named link dst.bv (t.mtu.val % 65536) total.val headerLen.val = none := by
        unfold Pmtu4Cache.named
        rw [ite_eq_left small]
      rw [IpLayerPmtu.Times4, IpLayerPmtu.learnAt_tooBigAt_of_none _ hnone]
      exact times
    · have hcond : (decide (total ≤ 68#u16) || decide (total ≤ headerLen)) = false := by
        have h1 : ¬ (total ≤ 68#u16) := fun v => small (Or.inl v)
        have h2 : ¬ (total ≤ headerLen) := fun v => small (Or.inr v)
        simp [h1, h2]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, ite_eq_right small, lift, bind_ok]
      let announced : U16 := UScalar.cast .U16 t.mtu
      have announceVal : announced.val = t.mtu.val % 65536 := by
        simp [announced, UScalar.cast_val_eq]
      rw [← announceVal]
      have floorSlot := IpLayerPmtu.pathSlot4_floor_take entries h.path_mtu_entries.1.val dst floor
      by_cases legacy : announced = 0#u16
      · have zero : announced.val = 0 := congrArg UScalar.val legacy
        have hleg : UScalar.cast .U16 t.mtu = 0#u16 := legacy
        simp only [hleg, ↓reduceIte, zero]
        obtain ⟨payload, readPayload, payloadVal⟩ := IpLayerPmtu.payload_max4_native mem h entries view dst
        let cache := IpLayerPmtu.ipv4CacheAt entries h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1
        have linkLimit : payload.val + 20 = cache.limit link dst.bv := by
          unfold cache
          rw [IpLayerPmtu.ipv4CacheAt_limit, payloadVal, hpayload]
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
        have comparison : core.convert.num.FromU32U16.from total >= estimate ↔
            cache.limit link dst.bv ≤ total.val := by
          change estimate.val ≤ (core.convert.num.FromU32U16.from total).val ↔ _
          rw [estimateVal, castTotal]
        simp only [readPayload, bind_ok, show UScalar.cast .U32 v4.HEADER = hdr from rfl, computed]
        let corrected := if core.convert.num.FromU32U16.from total >= estimate
          then core.num.U16.saturating_sub total headerLen
          else total
        have correction : corrected.val = if cache.limit link dst.bv ≤ total.val
            then total.val - headerLen.val else total.val := by
          dsimp only [corrected]
          by_cases large : cache.limit link dst.bv ≤ total.val
          · rw [ite_eq_left (comparison.mpr large), ite_eq_left large]
            change (max 0 (total.val - headerLen.val)) % 65536 = _
            rw [Nat.zero_max, Nat.mod_eq_of_lt (by have := u16_lt total; omega)]
          · rw [ite_eq_right (fun v => large (comparison.mp v)), ite_eq_right large]
        have correctRun :
            (if core.convert.num.FromU32U16.from total >= estimate then
              ok (core.num.U16.saturating_sub total headerLen)
            else ok total) = ok corrected := by
          unfold corrected
          split <;> rfl
        simp only [correctRun, bind_ok]
        obtain ⟨mtu, plateauRun, mtuVal, mtuFloor⟩ :=
          IpLayerPmtu.lower_path_plateau mem h dst corrected
        rw [plateauRun]
        obtain ⟨out, updated, post⟩ :=
          IpLayerPmtu.lower_pmtu4_observed mem laws h dst mtu link hlink hwidth hpayload mtuFloor hexp entries view bounds
        have sameCount : out.path_mtu_entries.1 = h.path_mtu_entries.1 :=
          congrArg (fun a => a.path_mtu_entries.1) post.frame
        have hcacheEq : IpLayerPmtu.ipv4CacheAt updated h.path_mtu_entries.1.val h.now h.config.path_mtu_expiry_ms.1 =
            cache.lower link dst.bv mtu.val := by
          rw [← sameCount, post.cache_eq]
        refine ⟨out.pmtu4, out.has_pmtu4, updated, post.run.trans (congrArg ok post.frame), ?_, ?_, ?_, post.other_slots, ?_, post.rows_other⟩
        · exact post.frame ▸ post.view
        · rw [← sameCount, post.cache_eq, sameCount, mtuVal, correction]
        · simpa only [sameCount] using post.bounds
        · intro hexp4 cc est times
          rw [ite_eq_left unicast]
          have climit : cc.limit link dst.bv = cache.limit link dst.bv := by
            rw [← IpLayerPmtu.limit_estimates4, est]
          have hnamed : cc.named link dst.bv 0 total.val headerLen.val = some mtu.val := by
            unfold Pmtu4Cache.named
            rw [ite_eq_right small]
            simp only [↓reduceIte]
            rw [climit, mtuVal, correction]
          refine IpLayerPmtu.times4_lower_pmtu4 post hexp4 est times ?_ ?_
          · rw [IpLayerPmtu.estimates4_learnAt, est, hcacheEq]
            unfold Pmtu4Cache.learn
            rw [ite_eq_right small]
            simp only [↓reduceIte]
            rw [mtuVal, correction]
          · intro i
            rw [IpLayerPmtu.learnAt_tooBigAt, hnamed]
            simp only [Option.any_some]
      · have nzero : announced.val ≠ 0 := fun v => legacy (UScalar.eq_of_val_eq v)
        have hleg : ¬ (UScalar.cast .U16 t.mtu = 0#u16) := legacy
        simp only [hleg, ↓reduceIte, nzero]
        by_cases lower : announced < total
        · have lowerVal : announced.val < total.val := lower
          have hlow : UScalar.cast .U16 t.mtu < total := lower
          simp only [hlow, ↓reduceIte, lowerVal]
          let mtu := core.cmp.impls.OrdU16.max announced 68#u16
          have mtuVal : mtu.val = max 68 announced.val := by
            unfold mtu core.cmp.impls.OrdU16.max
            change (if 68#u16 < announced then announced else 68#u16).val = _
            by_cases large : 68 < announced.val
            · rw [ite_eq_left (show 68#u16 < announced from large), max_eq_right (Nat.le_of_lt large)]
            · rw [ite_eq_right (show ¬ (68#u16 < announced) from large),
                max_eq_left (Nat.le_of_not_gt large)]
              rfl
          obtain ⟨out, updated, post⟩ := IpLayerPmtu.lower_pmtu4_observed mem laws h dst mtu link
            hlink hwidth hpayload (by rw [mtuVal]; exact le_max_left _ _) hexp entries view bounds
          have sameCount : out.path_mtu_entries.1 = h.path_mtu_entries.1 :=
            congrArg (fun a => a.path_mtu_entries.1) post.frame
          refine ⟨out.pmtu4, out.has_pmtu4, updated, post.run.trans (congrArg ok post.frame), ?_, ?_, ?_, post.other_slots, ?_, post.rows_other⟩
          · exact post.frame ▸ post.view
          · rw [← sameCount, post.cache_eq, sameCount, mtuVal]
          · simpa only [sameCount] using post.bounds
          · intro hexp4 cc est times
            rw [ite_eq_left unicast]
            have hcacheEq2 : IpLayerPmtu.ipv4CacheAt updated h.path_mtu_entries.1.val h.now
                h.config.path_mtu_expiry_ms.1 =
                (IpLayerPmtu.ipv4CacheAt entries h.path_mtu_entries.1.val h.now
                  h.config.path_mtu_expiry_ms.1).lower link dst.bv mtu.val := by
              rw [← sameCount, post.cache_eq, sameCount]
            have hnamed : cc.named link dst.bv announced.val total.val headerLen.val = some mtu.val := by
              unfold Pmtu4Cache.named
              rw [ite_eq_right small, ite_eq_right nzero, ite_eq_left lowerVal, mtuVal]
            refine IpLayerPmtu.times4_lower_pmtu4 post hexp4 est times ?_ ?_
            · rw [IpLayerPmtu.estimates4_learnAt, est, hcacheEq2]
              unfold Pmtu4Cache.learn
              rw [ite_eq_right small, ite_eq_right nzero, ite_eq_left lowerVal, mtuVal]
            · intro i
              rw [IpLayerPmtu.learnAt_tooBigAt, hnamed]
              simp only [Option.any_some]
        · have hlow : ¬ (UScalar.cast .U16 t.mtu < total) := lower
          refine ⟨h.pmtu4, h.has_pmtu4, entries, by simp only [hlow, ↓reduceIte], view,
            by rw [ite_eq_right (show ¬ announced.val < total.val from lower)], bounds, fun _ _ => rfl,
            fun _ cc _ times => ?_, fun _ _ => rfl⟩
          rw [ite_eq_left unicast]
          have hnone : cc.named link dst.bv announced.val total.val headerLen.val = none := by
            unfold Pmtu4Cache.named
            rw [ite_eq_right small, ite_eq_right nzero, ite_eq_right (show ¬ announced.val < total.val from lower)]
          rw [IpLayerPmtu.Times4, IpLayerPmtu.learnAt_tooBigAt_of_none _ hnone]
          exact times
  · have no : ¬ decide (dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14) = true :=
      fun h => unicast (of_decide_eq_true h)
    exact ⟨h.pmtu4, h.has_pmtu4, entries,
      by unfold v4.lower_path; rw [unicast4_native dst, bind_ok, ite_eq_right no],
      view, by rw [ite_eq_right unicast], bounds, fun _ _ => rfl,
      fun _ cc _ times => by rw [ite_eq_right unicast]; exact times, fun _ _ => rfl⟩

theorem pmtu4_no_observe_of_type (cache : Pmtu4Cache) (cfg : HostConfig) (now : Nat)
    (w : List UInt8) (link : StackBoundary.LinkCast) (h : icmpType (payload4 w) ≠ 3) :
    cache.observeIcmp cfg now w link = cache := by
  simp [Pmtu4Cache.observeIcmp, h]

/-- `v4::is_icmp_error`: whether no ICMP error goes about the ICMPv4 message `m`, as
`icmp4NoErrorAbout` (an empty message, or a type `linuxIcmpError4` holds of). -/
theorem v4_is_icmp_error_spec (m : Slice U8) :
    v4.is_icmp_error m = ok (icmp4NoErrorAbout (wire m.val)) := by
  unfold v4.is_icmp_error
  obtain ⟨emp, hemp, hemp_iff⟩ := ok_of_spec (show core.slice.Slice.is_empty m ⦃ b => b = true ↔ m.length = 0 ⦄ by
    unfold core.slice.Slice.is_empty; simp [Slice.length, WP.spec_ok])
  rw [hemp, bind_ok]
  cases emp with
  | true =>
    have h0 : m.length = 0 := hemp_iff.mp rfl
    have hw : (wire m.val).length = 0 := by rw [wire_length]; exact h0
    simp [icmp4NoErrorAbout, hw]
  | false =>
    have hpos : 0 < m.length := by
      have : m.length ≠ 0 := fun e => by have := hemp_iff.mpr e; cases this
      omega
    obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (show Slice.index_usize m 0#usize ⦃ b => b = m.val[0]'(by simpa [Slice.length] using hpos) ⦄ by
      step as ⟨b, hb⟩; exact hb)
    have hba0 : byteAt (wire m.val) 0 = b0.val := by
      rw [hb0v]; unfold byteAt wire
      simp [List.getElem?_eq_getElem (show 0 < m.val.length by simpa [Slice.length] using hpos)]
    have hne : (wire m.val).length ≠ 0 := by rw [wire_length]; simpa [Slice.length] using hpos.ne'
    have hkey : icmp4NoErrorAbout (wire m.val) =
        decide ((1 ≤ b0.val ∧ b0.val ≤ 7) ∨ (9 ≤ b0.val ∧ b0.val ≤ 12) ∨ 19 ≤ b0.val) := by
      unfold icmp4NoErrorAbout
      rw [decide_eq_false hne, Bool.false_or, hba0]
      unfold linuxIcmpError4 icmpError4
      apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor <;> intro h <;> omega
    rw [hkey]
    simp only [Bool.false_eq_true, ↓reduceIte, hb0, bind_ok]
    split_ifs <;> simp only [ok.injEq] <;> scalar_tac

end IpLayerV4

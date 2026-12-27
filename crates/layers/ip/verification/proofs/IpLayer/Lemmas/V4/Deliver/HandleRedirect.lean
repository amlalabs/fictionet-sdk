import IpLayer.Lemmas.Host.StaticRouteSelection
import Ipv4Rejoin
import IpLayer.Lemmas.Host.SendsFrom4
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.Host.RedirStands
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.V4.Deliver.RedirectMessage

/-! # IP layer proofs: V4 Deliver

This file: `handle_redirect_spec`. -/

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
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (t : Nat) (w : List UInt8)
    (link : StackBoundary.LinkCast) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (act : Icmp4Action)
    (st' : HostPaths) (owed' : List StackBoundary.Frame) : Prop where
  answer : Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act [] st'
  rerouted : Rerouted (hostOf c e4 e6 g4 g6) st' q.owed owed'
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' }
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now
  ident4_eq : h'.ident4 = s.host.ident4

/-- What `v4.handle_redirect` does with a received ICMPv4 Redirect `w`. -/
structure HandleRedirectPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (t : Nat) (w : List UInt8)
    (link : StackBoundary.LinkCast) (sender : U32) (msg : Slice U8)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : v4.handle_redirect mem s.host sender msg = ok h'
  reply : ∃ act st' owed', RedirectReply mem c e4 e6 g4 g6 s q t w link h' act st' owed'

/-- IP's invariant after `v4.handle_redirect` takes a Redirect for the path `(qsrc, qdst, qtos)`
naming `gw`: the cache holds it in the place of `router`, the last IPv4 route is forgotten, and the ring owes the
frames rerouted (`RedirectApplyPost`). The Redirect stands, and neither its gateway nor the default one is a
broadcast address. -/
theorem redirect_held_inv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (qsrc qdst : U32) (qtos : U8) (gw router : U32)
    (i21 i22 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (back : Option (PathKey × U32))
    (hredirPost : RedirectApplyPost mem c e4 e6 g4 g6 s q qsrc qdst qtos gw i21 i22 back)
    (hgw4 : bcastHop4 e4 c.gateway4 = false) (hgw_nb : bcastHop4 e4 gw = false)
    (stands : RedirStands c e4 e6 g4 g6 gw router qsrc qdst) (routes : List RouteEntry)
    (hp' : PathsInv c (some (qsrc, qdst, qtos, gw)) { q.paths with routes := routes }) :
    IpInv mem c e4 e6 g4 g6
      { s with host := { s.host with
          last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
          redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
          redirect4_set := true, redirect4_gw := gw, redirect4_router := router } }
      { q with
          paths := { q.paths with routes := routes }
          owed := q.owed.map (redirFrame back ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩
            (natBytes 4 gw.val)) } :=
  IpInvFrame.inv_frame hinv [.last4, .icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .last4Until, .redirect4Src,
        .redirect4Dst, .redirect4Tos, .redirect4Set, .redirect4Gw, .redirect4Router] [.paths, .owed]
      (by ip_frame_same [hredirPost.count_eq, hredirPost.size_eq])
      (by ip_frame_same)
      (by
        ip_frame_rest
        case last4 => exact fun _ _ hc => by simp at hc
        case last4Redir => exact fun _ => rfl
        case redirGateway => exact fun _ => ⟨hgw4, hgw_nb⟩
        case redirStands => exact fun _ => stands
        case owed => exact hredirPost.owes
        case owedOk =>
          exact fun f' hf' => by
              obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
              exact hredirPost.owed_ok f hf
        case paths => exact hp'
        case pmtu => exact hinv.pmtu)

theorem handle_redirect_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
        rerouted := rerouted_refl _ _ _, inv := hinv, limit_last := rfl, now_kept := rfl, ident4_eq := rfl }⟩
    · push Not at herr
      obtain ⟨act, hans⟩ := hok_noerr (fun e => herr e)
      exact ⟨act, q.paths, q.owed, {
      answer := hans,
      rerouted := rerouted_refl _ _ _, inv := hinv, limit_last := rfl, now_kept := rfl, ident4_eq := rfl }⟩
  -- Helper to produce `Icmp4HasError` witness directly:
  have herr_disc : (∃ e, Icmp4HasError (payload4 w) e) →
      ∃ act st' owed', RedirectReply mem c e4 e6 g4 g6 s q t w link s.host act st' owed' := by
    intro ⟨e, he⟩
    refine ⟨.discard, q.paths, q.owed, {
      answer := ⟨fun _ => ⟨d_m, hdm, fun hno => False.elim (hno e (by rw [hdm_pay]; exact he)),
      fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩,
      rerouted := rerouted_refl _ _ _, inv := hinv, limit_last := rfl, now_kept := rfl, ident4_eq := rfl }⟩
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
             else if gw = sender then ok s.host
             else
               let b3 ← Host.sends_from4 mem s.host gw
               if b3 then ok s.host
               else
               let q_tos ← Slice.index_usize qs 1#usize
               let i13 ← Slice.index_usize qs 12#usize
               let i14 ← Slice.index_usize qs 13#usize
               let i15 ← Slice.index_usize qs 14#usize
               let i16 ← Slice.index_usize qs 15#usize
               let q_src ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i13, i14, i15, i16]))
               let b4 ← Host.sends_from4 mem s.host q_src
               if b4 then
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
                     let o1 ← Host.route4_at mem s.host q_dst s.host.now
                     match o1 with
                     | none => ok s.host
                     | some router => do
                       let i21 ←
                         redirStage1 mem s.host q_src q_dst q_tos
                       let i22 ← icmp.Icmp.reroute4 mem i21 q_src q_dst q_tos gw
                       ok { s.host with
                         last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
                         redirect4_src := q_src, redirect4_dst := q_dst, redirect4_tos := q_tos,
                         redirect4_set := true, redirect4_gw := gw, redirect4_router := router }
               else ok s.host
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
  -- A Redirect that is not acceptable changes nothing.
  have hrefuse : v4.handle_redirect mem s.host sender msg = ok s.host →
      ¬ RedirectAcceptable4 (hostOf c e4 e6 g4 g6) q.paths (source4 w)
        ⟨false, source4 ((payload4 w).drop 8), natBytes 4 (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat,
          v4Tos ((payload4 w).drop 8)⟩ (natBytes 4 gw.bv.toNat) →
      ∃ h', HandleRedirectPost mem c e4 e6 g4 g6 s q t w link sender msg h' := fun run refuses =>
    ⟨s.host, { run := run, reply := hdisc (fun hnoerr => ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv
          (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
        ⟨fun _ => ⟨d_m, hdm, fun _ =>
          Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hmean5,
              spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
              received_clock := 0, transmitted_clock := 0,
              allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩,
              outcome := ⟨rfl, redirect_let_go refuses⟩ },
          fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩,
          fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
            unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩⟩) }⟩
  obtain ⟨bon, hbon, hbon_spec⟩ := ok_of_spec
    (on_arrival_net_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq gw)
  cases bon with
  | false =>
    refine ⟨s.host, { run := by rw [hpre_eq, hbadq_f]; simp [hbon], reply := ?_ }⟩
    have hnot_arr : ¬ (hostOf c e4 e6 g4 g6).onNet4 (natBytes 4 gw.val) = true := by rw [← hbon_spec]; decide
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
      refine hrefuse (by rcases hlow with h | h <;> simp [hpre_eq, hbon, htop, hnib, h]) ?_
      rintro ⟨_, _, _, _, _, h0, h14, _⟩
      rw [UScalar.bv_toNat, natBytes4_head_toNat] at h0 h14
      rw [Nat.shiftRight_eq_div_pow] at htopv hnibv h0 h14
      rcases hlow with h | h <;> subst h
      · exact h0 (by rw [← htopv]; rfl)
      · rw [Nat.div_div_eq_div_mul] at h14; exact h14 (by have : (14#u32 : U32).val = 14 := rfl; omega)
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
      refine hrefuse (by rw [hpre_eq, hbadq_f]; simp [hbon, htop, hnib, hbb]) ?_
      rintro ⟨_, _, hrem, _, hleg, -⟩
      dsimp only at hrem hleg
      rw [UScalar.bv_toNat] at hleg
      have hnb := bcastHop4_false_of_legal hleg rfl hrem
      rw [hnb] at hbb_eq; cases hbb_eq
    have hgw_nb : bcastHop4 e4 gw = false := hbb_eq.symm
    clear hbb_eq
    by_cases hself : gw = sender
    · -- One naming its sender changes no route.
      refine hrefuse (by
        rw [hpre_eq, hbadq_f]
        simp only [Bool.false_eq_true, ↓reduceIte, hbon, htop, hnib, hlow, decide_false, Bool.or_false, hbb, ite_eq_left hself,
          bind_ok]) fun hacc => ?_
      exact hacc.2.2.2.2.2.2.2.2.2 (by rw [UScalar.bv_toNat, hsrc_nb, hself])
    have hsends : ∀ a, Host.sends_from4 mem s.host a = ok ((hostOf c e4 e6 g4 g6).local4 (natBytes 4 a.val)) := fun a =>
      (IpLayerSendsFrom.sends_from4_untaken mem s.host hs4 hs4le a (hinv.none_taken4 a)).trans
        (IpLayerRoutes.holds4_local mem s.host hs4 hs4le hs4eq c e6 g4 g6 a)
    cases hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 gw.val) with
    | true =>
      -- One naming an address of the host itself is dropped.
      refine hrefuse (by rw [hpre_eq, hbadq_f]; simp [hbon, htop, hnib, hbb, hself, hsends, hown]) fun hacc => ?_
      have := hacc.2.2.2.2.2.2.2.2.1
      rw [UScalar.bv_toNat, hown] at this; cases this
    | false =>
    cases hours : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 qsrc.val) with
    | false =>
      -- One quoting a datagram from an address that is not the host's own is dropped.
      refine hrefuse (by
        rw [hpre_eq, hbadq_f]
        simp only [Bool.false_eq_true, ↓reduceIte, hbon, htop, hnib, hlow, decide_false, Bool.or_false, hbb, hself, hsends, hown,
          hqtos, hs0, hs1, hs2, hs3, lift, bind_ok]
        rw [hours]; rfl) fun hacc => ?_
      have := hacc.2.2.2.2.2.2.2.1
      rw [hqsrc_w, hours] at this; cases this
    | true =>
    obtain ⟨bdir, hbdir, hbdir_eq⟩ := ok_of_spec
      (is_direct4_spec mem s.host e6 g4 g6 s4 hs4 hs4le qsrc qdst (hinv.own_source4 _))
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
               let o1 ← Host.route4_at mem s.host qdst s.host.now
               match o1 with
               | none => ok s.host
               | some router => do
                 let i21 ←
                   redirStage1 mem s.host qsrc qdst qtos
                 let i22 ← icmp.Icmp.reroute4 mem i21 qsrc qdst qtos gw
                 ok { s.host with
                   last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
                   redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
                   redirect4_set := true, redirect4_gw := gw, redirect4_router := router }) := by
      rw [hpre_eq, hbadq_f]
      simp only [Bool.false_eq_true, ↓reduceIte, hbon, htop, hnib, hlow, decide_false, Bool.or_false, hbb, hself, hsends, hown, hqtos, hs0, hs1, hs2, hs3,
        hd0, hd1, hd2, hd3, lift, bind_ok]
      rw [hours]
      simp only [↓reduceIte, hbdir, bind_ok, qsrc, qdst]
    cases bdir with
    | true =>
      refine hrefuse (by rw [hstep_dir]; rfl) fun hacc => ?_
      have hdt := hacc.2.2.1
      dsimp only at hdt
      rw [hqsrc_w, hqdst_bv] at hdt
      change direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false at hdt
      rw [← hbdir_eq] at hdt; cases hdt
    | false =>
      obtain ⟨ohop, hohop, hohop_eq⟩ := ok_of_spec
        (next_hop4_for_at_spec mem s.host s4 hs4 hs4le hinv.routes4Empty
          (by rw [hinv.cfgEq, hs4eq]; exact hinv.redirect_routed) qsrc qdst qtos s.host.now (hinv.own_source4 _))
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
          have hndir_f : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := by
            rw [← direct4_indep c e4 e6 g4 g6]; exact hbdir_eq.symm
          have gives : staticOrDefault4 c e4 none = some c.gateway4 := by
            cases set : s.host.redirect4_set with
            | true => exact (hinv.redirStands set).router ▸ hinv.redirect_routed set
            | false =>
              rw [show redirOf s.host = none by simp [redirOf, set]] at hohop_eq
              have routed := (hop4WithStatic_remote (staticGateway := none) (tos := qtos) hndir_f).symm.trans hohop_eq.symm
              exact (staticOrDefault4_none_eq_some.mp routed).2.2 ▸ routed
          obtain ⟨hgw4_ne0, hgw4_nb, -⟩ := staticOrDefault4_none_eq_some.mp gives
          have hroute := route4_at_default mem s.host hs4 hs4le hinv.routes4Empty qdst s.host.now
          rw [hinv.cfgEq, hs4eq, gives] at hroute
          obtain ⟨i21, i22, back, hredirPost⟩ :=
            redirect_apply mem c e4 e6 g4 g6 s q hinv qsrc qdst qtos gw hndir_f hgw_nb
          have hrun1 := hredirPost.stage1_run; have hrun2 := hredirPost.reroute_run
          have hc22 := hredirPost.count_eq; have hsz22 := hredirPost.size_eq
          have howes22 := hredirPost.owes; have hok22 := hredirPost.owed_ok
          let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
            { s.host with
              last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
              redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
              redirect4_set := true, redirect4_gw := gw, redirect4_router := c.gateway4 }
          let st' : HostPaths := { q.paths with routes := [⟨kq, natBytes 4 gw.val, some (natBytes 4 c.gateway4.val)⟩] }
          let owed' : List StackBoundary.Frame := q.owed.map
            (redirFrame back ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ (natBytes 4 gw.val))
          have hp' : PathsInv c (redirOf h') st' := by
            refine ⟨hinv.paths.1, hinv.paths.2.1, ?_, ?_⟩
            · intro e he
              simp only [st', List.mem_singleton] at he; subst he
              exact ⟨fun hc => (by cases hc), fun _ => Or.inl ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl, rfl⟩⟩
            · intro rs rd rt rg hro
              simp only [redirOf, h', ↓reduceIte, Option.some.injEq] at hro
              have hrs : qsrc = rs := congrArg Prod.fst hro
              have hrd : qdst = rd := congrArg (fun x => x.2.1) hro
              have hrt : qtos = rt := congrArg (fun x => x.2.2.1) hro
              have hrg : gw = rg := congrArg (fun x => x.2.2.2) hro
              subst hrs; subst hrd; subst hrt; subst hrg
              exact ⟨hgw4_ne0, by simp [HostPaths.route, st', kq]⟩
          have hredir_h' : redirOf h' = some (qsrc, qdst, qtos, gw) := by simp [redirOf, h']
          have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' } :=
            redirect_held_inv mem c e4 e6 g4 g6 s q hinv qsrc qdst qtos gw c.gateway4 i21 i22 back hredirPost
              hgw4_nb hgw_nb ⟨hbon_spec.symm, hown, hours, hndir_f, rfl⟩ _ (by rw [← hredir_h']; exact hp')
          have hfirst : FirstHop (hostOf c e4 e6 g4 g6) q.paths kq (natBytes 4 sender.val) := by
            rw [firstHop4_iff_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths]
            exact ⟨hop, hohop_eq.symm, by rw [Classical.not_not.mp (mt bne_iff_ne.mpr hne)]⟩
          have marked : MarkedFor (hostOf c e4 e6 g4 g6) q.paths (source4 w) kq (natBytes 4 c.gateway4.val) := by
            rw [hsrc_nb]
            refine .of_firstHop hbdir_eq.symm (by simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, hgw4_ne0, kq])
              (fun e found plain => ?_) hfirst
            have key : e.key = kq := by simpa using List.find?_some found
            rcases (hinv.paths.2.2.1 e (List.mem_of_find?_eq_some found)).2 (by rw [key]) with
              ⟨_, _, _, _, _, _, _, instead⟩ | ⟨_, names, _⟩
            · rw [plain] at instead; cases instead
            · exact names
          have hred_ok : Redirected (hostOf c e4 e6 g4 g6) q.paths (source4 w) kq (natBytes 4 gw.val) st' :=
            RedirectedFields.spec {
              marked,
              route_set := by simp [HostPaths.route, st'],
              routes_from := fun e he => Or.inr (by simpa [st'] using he),
              failed_eq := rfl, paths_eq := rfl, positive_kept := Or.inl rfl }
          have hacc : RedirectAcceptable4 (hostOf c e4 e6 g4 g6) q.paths (source4 w)
              ⟨false, source4 ((payload4 w).drop 8), natBytes 4 (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat,
                v4Tos ((payload4 w).drop 8)⟩ (natBytes 4 gw.bv.toNat) := by
            rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat, hsrc_nb]
            refine ⟨rfl, hbon_spec.symm, hbdir_eq.symm, ?_,
              legal_of_not_bcastHop4 c e4 e6 g4 g6 _ rfl gw hgw_nb, ?_, ?_, hours, hown, fun same => hself ?_⟩
            · exact hfirst
            · rw [natBytes4_head_toNat]
              exact fun zero => hlow.1 (UScalar.eq_of_val_eq (htopv.trans zero))
            · rw [natBytes4_head_toNat]
              refine fun multi => hlow.2 (UScalar.eq_of_val_eq (hnibv.trans ?_))
              rw [Nat.shiftRight_eq_div_pow] at multi ⊢
              rw [Nat.div_div_eq_div_mul] at multi; exact multi
            · exact UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) same)
          have hrerouted : Rerouted (hostOf c e4 e6 g4 g6) st' q.owed owed' := by
            refine rerouted_map _ _ _ _ (fun f hf => ?_)
            refine ⟨by rw [redirFrame_bytes], by rw [redirFrame_tos], Or.inr ?_⟩
            have hfh := ((hok22 f hf).2.2.2 st' (by rw [← hredir_h']; exact hp')).1
            simp only [redirFrame_bytes] at hfh
            unfold Whole.frameKey
            exact hfh
          refine ⟨h', { run := by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, hohop, hne, hroute, bind_ok]; rw [hrun1, bind_ok, hrun2, bind_ok], reply := ?_ }⟩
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
                  outcome := ⟨rfl, redirect_followed hacc
                    (by dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hred_ok)
                    fun e inside _ => by
                      cases List.mem_singleton.mp inside
                      dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w]; simp [HostPaths.route, st', kq]⟩ },
              fun ⟨e, he⟩ => False.elim (hno_err e he)⟩,
             fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
               unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩,
            rerouted := hrerouted, inv := hinv', limit_last := rfl, now_kept := rfl, ident4_eq := rfl }⟩

end IpLayerV4

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v4_handle_redirect_moves {sender : U32} {message : Slice U8}
    (ran : v4.handle_redirect mem h sender message = ok h') :
    HostMoves now h h' (IpLayerTop.QuotedBy (wire message.val) h') := by
  walk ran h'
  unfold v4.handle_redirect
  answer_steps
  all_goals first
    | exact .same rfl rfl ⟨rfl, rfl⟩
    | (refine ⟨rfl, Nat.le_refl _, Nat.le_max_left _ _, .inl ⟨rfl, rfl⟩, rfl,
         .inr ?quoted, .inr ?quoted⟩
       refine fun redirect learned => ?_
       simp only [IpLayerHost.redirOf, ↓reduceIte, Option.some.injEq] at learned
       subst learned
       exact IpLayerTop.quoted_destination ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)

end IpLayerMoves

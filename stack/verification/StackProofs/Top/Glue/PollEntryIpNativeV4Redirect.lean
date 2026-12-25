import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Echo
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules
import StackProofs.Top.Glue.RedirectLowGateway
import IpLayer.Top.Routed.StaticHop4

/-! Native IPv4 Redirect handling (`native_v4_handle_redirect`) directly on
`IpNativeEvolvedInv` with arbitrary live static routes `r4`/`r6`, preserving retained
legacy IPv4 owed frames and reassemblies while emitting `Answer4` and `Rerouted`
at `hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV4Red (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section NativeV4Redirect

variable {R MB : Usize}

private theorem frameKey_of_onPath4 {f : StackBoundary.Frame} {k : PathKey}
    (h : OnPath4 f k) : Whole.frameKey f = k := by
  unfold Whole.frameKey
  have hne6 : byteAt f.bytes 0 / 16 ≠ 6 := by rw [h.2.1]; decide
  simp [hne6, h.2.2]

/-- Outcome of `v4.handle_redirect` on `IpNativeEvolvedInv` with live `r4`/`r6`. -/
structure V4RedirectNativePost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (t : Nat) (w : List UInt8)
    (link : StackBoundary.LinkCast) (sender : U32) (msg : Slice U8)
    (h' : IpHostV4Red R MB) (act : Icmp4Action) (st' : HostPaths)
    (owed' : List StackBoundary.Frame) (sg4 : Option U32) : Prop where
  run : v4.handle_redirect (StackEffect.Tx.ipMem R MB) s.host sender msg = ok h'
  route_ok : ∀ gw, sg4 = some gw → ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv)
  answer : Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices t q.paths w link act [] st'
  rerouted : Rerouted (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) st' q.owed owed'
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' }
  no_stale : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf h') st'
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now

private theorem next_hop4_for_redirect {c e4 e6 r4 r6 g4 g6 s q}
    (inv : IpNativeEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ sg : Option U32,
      LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (sg.map UScalar.bv) ∧
      Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) s.host src dst tos now =
        ok (hop4WithStatic c e4 (redirOf s.host) sg src dst tos) := by
  obtain ⟨addrs, read, len, same⟩ := inv.addr4
  obtain ⟨sg, selected, spec⟩ := next_hop4_for_at_static_spec (StackEffect.Tx.ipMem R MB) s.host
    addrs s.host.routes4.to_slice read len rfl src dst tos now
    (own_source4_none_taken inv.cfgEq inv.routes4Take plain4 inv.addr4 inv.addr6 _)
  obtain ⟨hop, run, exactHop⟩ := ok_of_spec spec
  rw [inv.cfgEq, same] at exactHop
  have routes : s.host.routes4.to_slice.val.take s.host.routes4_len.val = r4 := by
    simpa only [Array.val_to_slice, liveRoutes4] using inv.routes4Take
  rw [routes] at selected
  exact ⟨sg, selected, run.trans (congrArg Result.ok exactHop)⟩

/-- Native `v4.handle_redirect` on `IpNativeEvolvedInv` with live static routes
`r4`/`r6`, with or without a default router. Completely unconditional when
`r4 = []`; when `r4 ≠ []`, requires `NoStaleRoute4` and `q.owed = [] ∨ s.host.redirect4_set = false` (automatically satisfied in
`v4.deliver` where `q.owed = []`). -/
theorem native_v4_handle_redirect
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (hstage1 : r4 = [] ∨ q.owed = [] ∨ s.host.redirect4_set = false)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (sender : U32) (hsender : sender.val = v4Src w)
    (msg : Slice U8) (hmsg : wire msg.val = payload4 w)
    (h8 : 8 ≤ msg.length) (hcv : ChecksumVerifies (payload4 w))
    (ht5 : byteAt (payload4 w) 0 = 5) (t : Nat)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ h' act st' owed' sg4, V4RedirectNativePost c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act st' owed' sg4 := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
    specDest_choice c e4 e6 g4 g6 w hw.1 link haddr d_m hdm
  have hmlen : (payload4 w).length = msg.length := by rw [← hmsg, wire_length]
  have hbyte : ∀ i (hi : i < msg.length), byteAt (payload4 w) i = (msg.val[i]'(by simpa [Slice.length] using hi)).val := by
    intro i hi; rw [← hmsg, byteAt_wire msg.val i (by simpa [Slice.length] using hi)]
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
  have hkeep_sg : ∀ (sg4 : Option U32) (hrok : ∀ gw, sg4 = some gw → ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv)),
      v4.handle_redirect mem s.host sender msg = ok s.host →
      ((∀ e, ¬ Icmp4HasError d_m.payload e) →
        ∃ act, Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices t q.paths w link act [] q.paths) →
      ∃ h' act st' owed' sg4', V4RedirectNativePost c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act st' owed' sg4' := by
    intro sg4 hrok hrun hok_noerr
    by_cases herr : ∃ e, Icmp4HasError d_m.payload e
    · exact ⟨s.host, .discard, q.paths, q.owed, sg4,
        { run := hrun, route_ok := hrok
          answer := ⟨fun _ => ⟨d_m, hdm, fun hno => False.elim (by obtain ⟨e, he⟩ := herr; exact hno e he),
            fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
          rerouted := rerouted_refl _ _ _, inv := hinv, no_stale := id, limit_last := rfl, now_kept := rfl }⟩
    · push Not at herr
      obtain ⟨act, hans⟩ := hok_noerr (fun e => herr e)
      exact ⟨s.host, act, q.paths, q.owed, sg4,
        { run := hrun, route_ok := hrok, answer := hans
          rerouted := rerouted_refl _ _ _, inv := hinv, no_stale := id, limit_last := rfl, now_kept := rfl }⟩
  have hkeep0 := fun hrun hok => hkeep_sg none (fun _ h => by cases h) hrun hok
  have herr_disc : v4.handle_redirect mem s.host sender msg = ok s.host →
      (∃ e, Icmp4HasError (payload4 w) e) →
      ∃ h' act st' owed' sg4', V4RedirectNativePost c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act st' owed' sg4' := by
    intro hrun ⟨e, he⟩
    exact ⟨s.host, .discard, q.paths, q.owed, none,
      { run := hrun, route_ok := fun _ h => by cases h
        answer := ⟨fun _ => ⟨d_m, hdm, fun hno => False.elim (hno e (by rw [hdm_pay]; exact he)),
          fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
        rerouted := rerouted_refl _ _ _, inv := hinv, no_stale := id, limit_last := rfl, now_kept := rfl }⟩
  by_cases hlt28 : Slice.len msg < 28#usize
  · refine herr_disc (by unfold v4.handle_redirect; simp [hlt28]) ⟨.shortQuote, ?_⟩
    unfold Icmp4HasError icmpType; dsimp only
    have hlt28_m : msg.length < 28 := by scalar_tac
    have hq_len : ((payload4 w).drop 8).length = msg.length - 8 := by rw [List.length_drop, hmlen]
    rw [ht5]
    refine ⟨by decide, by omega, ?_⟩
    simp only [show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte]
    rw [hq_len]; exact lt_of_lt_of_le (by omega) (le_max_left 20 _)
  have hge28 : 28 ≤ msg.length := by scalar_tac
  obtain ⟨code, hcode, hcodev⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
  have hcode_b : byteAt (payload4 w) 1 = code.val := by rw [hbyte 1 (by omega), hcodev]
  by_cases hcode3 : code > 3#u8
  · have hcgt3 : 3 < code.val := by scalar_tac
    have hmean5_gt : icmp4Meaning d_m.payload = some (.redirect code.bv (BitVec.ofNat 32 (be32 (payload4 w) 4)) ((payload4 w).drop 8)) := by
      rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
      rw [ht5, hcode_b]
      have hc_bv : BitVec.ofNat 8 code.val = code.bv :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt code)]; rfl)
      rw [hc_bv]; simp [show ¬ (payload4 w).length < 8 by omega]
    exact hkeep0 (by unfold v4.handle_redirect; simp only [hlt28, hcode, hcode3, ↓reduceIte, bind_ok])
      (fun hnoerr => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
        Answer4ResponseFields.spec (now := t) {
          x := .redirect code.bv (BitVec.ofNat 32 (be32 (payload4 w) 4)) ((payload4 w).drop 8)
          dest_spec := spec_c, meaning := hmean5_gt, spec_dest := hspec_c, frag_reply := false
          received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
          allowed := ⟨hown_c, hdst_c, hmean5_gt, Or.inr (Or.inr ⟨Or.inr (by simp; omega), rfl⟩)⟩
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
    change gw.val = _ at h1; rw [h1, Array.make_val]; unfold be32 beNat
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
    rw [hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega), hg0v, hg1v, hg2v, hg3v]
    simp [byteAt, wire]
  obtain ⟨qs, hqs, hqs_eq, hqs_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) msg { start := 8#usize } ⦃ sl =>
        sl.val = msg.val.drop 8 ∧ sl.length = msg.length - 8 ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hqs_w : wire qs.val = (payload4 w).drop 8 := by rw [hqs_eq, ← hmsg, wire_drop]
  have hqs_20 : 20 ≤ qs.length := by omega
  have hqs_byte : ∀ i (hi : i < qs.length), byteAt ((payload4 w).drop 8) i =
      (qs.val[i]'(by simpa [Slice.length] using hi)).val := by
    intro i hi; rw [← hqs_w, byteAt_wire qs.val i (by simpa [Slice.length] using hi)]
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
  have hqhl_w : qhl.val = v4HeaderLen ((payload4 w).drop 8) := by rw [hqhlv, U8.cast_Usize_val_eq, hqihl_w]; rfl
  have hq_len_w : ((payload4 w).drop 8).length = qs.length := by rw [← hqs_w, wire_length]
  have hmean5 : icmp4Meaning d_m.payload = some (.redirect code.bv gw.bv ((payload4 w).drop 8)) := by
    rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
    rw [ht5, hcode_b, ← hgw_val]
    have hc_bv : BitVec.ofNat 8 code.val = code.bv :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt code)]; rfl)
    have hgw_bv : BitVec.ofNat 32 gw.val = gw.bv :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt gw)]; rfl)
    rw [hc_bv, hgw_bv]; simp [show ¬ (payload4 w).length < 8 by omega]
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
             else do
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
                         let i21 ← redirStage1 mem s.host q_src q_dst q_tos
                         let i22 ← icmp.Icmp.reroute4 mem i21 q_src q_dst q_tos gw
                         ok { s.host with
                           last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
                           redirect4_src := q_src, redirect4_dst := q_dst, redirect4_tos := q_tos,
                           redirect4_set := true, redirect4_gw := gw }
                 else ok s.host
         else ok s.host) := by
    unfold v4.handle_redirect
    simp only [hlt28, hcode, hcode3, hg0, hg1, hg2, hg3, hqs, hqb0, hqver, hqhl, lift, bind_ok, ↓reduceIte, gw]
    rfl
  by_cases hbadq : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = true
  · have hrun0 : v4.handle_redirect mem s.host sender msg = ok s.host := by rw [hpre_eq]; simp only [hbadq, ↓reduceIte]
    simp only [Bool.or_eq_true] at hbadq
    rcases hbadq with ((h1 | h2) | h3) | h4
    · exfalso; have : qs.length < 20 := by scalar_tac
      omega
    · have hne4 : v4Version ((payload4 w).drop 8) ≠ 4 := fun h => by
        have : qver = 4#u8 := UScalar.eq_of_val_eq (by rw [hqver_w, h]; rfl); simp [this] at h2
      have hqp_none : quotedProtocol ((payload4 w).drop 8) = none := by unfold quotedProtocol; simp [hne4]
      exact hkeep0 hrun0 (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
        Answer4ResponseFields.spec (now := t) {
          x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
          allowed := ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inr ⟨Or.inl hqp_none, rfl⟩)⟩, outcome := ⟨rfl, rfl⟩ },
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
    · have hlt5 : v4Ihl ((payload4 w).drop 8) < 5 := by
        have : (qb0 &&& 15#u8).val < 5 := by scalar_tac
        omega
      have hqp_none : quotedProtocol ((payload4 w).drop 8) = none := by unfold quotedProtocol; simp [show ¬ v4Ihl ((payload4 w).drop 8) ≥ 5 by omega]
      exact hkeep0 hrun0 (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
        Answer4ResponseFields.spec (now := t) {
          x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
          allowed := ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inr ⟨Or.inl hqp_none, rfl⟩)⟩, outcome := ⟨rfl, rfl⟩ },
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
    · refine herr_disc hrun0 ⟨.shortQuote, ?_⟩
      unfold Icmp4HasError icmpType; dsimp only
      have hlt_hl : ((payload4 w).drop 8).length < v4HeaderLen ((payload4 w).drop 8) := by
        have : qs.length < qhl.val := by scalar_tac
        omega
      rw [ht5]; refine ⟨by decide, by omega, ?_⟩
      simp only [show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte]
      exact lt_of_lt_of_le hlt_hl (le_max_right 20 _)
  have hbadq_f : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = false :=
    Bool.eq_false_iff.mpr hbadq
  simp only [Bool.or_eq_true, not_or] at hbadq
  have hv4_q : v4Version ((payload4 w).drop 8) = 4 := by
    have : qver = 4#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hbadq.1.1.2); rw [← hqver_w, this]; rfl
  have hihl5_q : 5 ≤ v4Ihl ((payload4 w).drop 8) := by have : ¬ (qb0 &&& 15#u8).val < 5 := fun h => hbadq.1.2 (by scalar_tac); omega
  have hqp_some : quotedProtocol ((payload4 w).drop 8) ≠ none := by
    unfold quotedProtocol; have hc1 : ((payload4 w).drop 8).length ≥ 20 := by omega
    simp only [hc1, hv4_q, hihl5_q, and_self, ↓reduceIte]; intro h; cases h
  obtain ⟨bon, hbon, hbon_spec⟩ := ok_of_spec (on_arrival_net_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq gw)
  cases bon with
  | false =>
    exact hkeep0 (by rw [hpre_eq, hbadq_f]; simp [hbon]) (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
      Answer4ResponseFields.spec (now := t) {
        x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
        allowed := ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inl (by
          dsimp only; rw [UScalar.bv_toNat]; change ¬ (hostOf c e4 e6 g4 g6).onNet4 _ = true; rw [← hbon_spec]; exact Bool.false_ne_true), rfl⟩)⟩, outcome := ⟨rfl, rfl⟩ },
      fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
  | true =>
    obtain ⟨top, htop, htopv⟩ := ok_of_spec (show gw >>> 24#i32 ⦃ v => v.val = gw.val >>> 24 ⦄ by
      step as ⟨v, hv, _⟩; exact hv)
    obtain ⟨nib, hnib, hnibv⟩ := ok_of_spec (show gw >>> 28#i32 ⦃ v => v.val = gw.val >>> 28 ⦄ by
      step as ⟨v, hv, _⟩; exact hv)
    by_cases hlow : top = 0#u32 ∨ nib = 14#u32
    · have low : gw.val / 2 ^ 24 = 0 ∨ gw.val / 2 ^ 28 = 14 := by
        rw [Nat.shiftRight_eq_div_pow] at htopv hnibv
        rcases hlow with h | h <;> subst h
        · exact .inl (by rw [← htopv]; rfl)
        · exact .inr (by rw [← hnibv]; rfl)
      exact hkeep0 (by rcases hlow with h | h <;> simp [hpre_eq, hbon, htop, hnib, h]) (fun hnoerr =>
        ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
          ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false
              received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
              allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩
              outcome := ⟨rfl, ⟨(fun hacc => by
                exfalso; rw [UScalar.bv_toNat] at hacc
                exact StackGlue.Redirect.low_gateway_unacceptable (u32_lt gw) low hacc),
                fun _ => rfl⟩⟩ },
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
    have hqtos_w : v4Tos ((payload4 w).drop 8) = qtos.val := by unfold v4Tos; rw [hqs_byte 1 (by omega), hqtosv]
    have hqsrc_w : source4 ((payload4 w).drop 8) = natBytes 4 qsrc.val := by
      have hqsv : qsrc.val = be32 ((payload4 w).drop 8) 12 := by
        have h1 := u32_from_be_bytes_val (Array.make 4#usize [s0, s1, s2, s3])
        change qsrc.val = _ at h1; rw [h1, Array.make_val]; unfold be32 beNat
        rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
        rw [hqs_byte 12 (by omega), hqs_byte 13 (by omega), hqs_byte 14 (by omega), hqs_byte 15 (by omega), hs0v, hs1v, hs2v, hs3v]
        simp [byteAt, wire]
      have h4 : (source4 ((payload4 w).drop 8)).length = 4 := by simp [source4, slice]; omega
      rw [← natBytes_addr4 _ h4]; refine congrArg (natBytes 4) ?_; simp only [addr4, BitVec.toNat_ofNat]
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
        rw [hqs_byte 16 (by omega), hqs_byte 17 (by omega), hqs_byte 18 (by omega), hqs_byte 19 (by omega), hd0v, hd1v, hd2v, hd3v]
        simp [byteAt, wire]
      exact hqdv.symm
    have hqdst_bv : (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat = qdst.val := by
      rw [hqdst_v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt qdst)]
    let kq : PathKey := ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩
    obtain ⟨bb, hbb, hbb_eq⟩ := ok_of_spec (broadcast_hop4_spec mem s.host s4 hs4 hs4le gw)
    rw [hs4eq] at hbb_eq
    cases bb
    case true =>
      exact hkeep0 (by rw [hpre_eq, hbadq_f]; simp [hbon, htop, hnib, hbb]) (fun hnoerr =>
        ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
          ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false
              received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
              allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩
              outcome := ⟨rfl, ⟨(fun hacc => by
                exfalso; obtain ⟨_, _, hrem, _, hleg, -⟩ := hacc; dsimp only at hrem hleg; rw [UScalar.bv_toNat] at hleg
                have hnb := bcastHop4_false_of_legal hleg rfl hrem; rw [hnb] at hbb_eq; cases hbb_eq),
                fun _ => rfl⟩⟩ },
            fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩,
           fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
             unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩⟩)
    have hgw_nb : bcastHop4 e4 gw = false := hbb_eq.symm
    have hrefuse : v4.handle_redirect mem s.host sender msg = ok s.host →
        ¬ RedirectAcceptable4 (hostOf c e4 e6 g4 g6) q.paths (source4 w) kq (natBytes 4 gw.val) →
        ∃ h' act st' owed' sg4', V4RedirectNativePost c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act st' owed' sg4' :=
      fun hrun hnot => hkeep0 hrun (fun hnoerr =>
        ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
          ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false
              received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
              allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩
              outcome := ⟨rfl, ⟨(fun hacc => by
                dsimp only at hacc; rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat] at hacc
                exact absurd hacc hnot), fun _ => rfl⟩⟩ },
            fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩,
           fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
             unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩⟩)
    have hsends : ∀ a : U32, Host.sends_from4 mem s.host a = ok ((hostOf c e4 e6 g4 g6).local4 (natBytes 4 a.val)) :=
      sends_from4_none_taken hinv.cfgEq hinv.routes4Take plain4 hinv.addr4 hinv.addr6
    by_cases hself : gw = sender
    · exact hrefuse (by subst hself; rw [hpre_eq, hbadq_f]; simp [hbon, htop, hnib, hbb])
        fun hacc => hacc.2.2.2.2.2.2.2.2.2 (by rw [hself, hsrc_nb])
    have hours := hsends gw
    cases hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 gw.val)
    case true =>
      rw [hown] at hours
      exact hrefuse (by rw [hpre_eq, hbadq_f]; simp [hbon, htop, hnib, hbb, hours])
        fun hacc => absurd (hown.symm.trans hacc.2.2.2.2.2.2.2.2.1) (by decide)
    rw [hown] at hours
    have hsent := hsends qsrc
    cases hfrom : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 qsrc.val)
    case false =>
      rw [hfrom] at hsent
      refine hrefuse ?_ fun hacc => absurd (hfrom.symm.trans hacc.2.2.2.2.2.2.2.1) (by decide)
      rw [hpre_eq, hbadq_f]
      simp only [Bool.false_eq_true, ↓reduceIte, hbon, htop, hnib, hlow, decide_false, Bool.or_false, hbb, hself, hours,
        hqtos, hs0, hs1, hs2, hs3, hsent, lift, bind_ok, qsrc]
    rw [hfrom] at hsent
    obtain ⟨bdir, hbdir, hbdir_eq⟩ := ok_of_spec (is_direct4_spec mem s.host e6 g4 g6 s4 hs4 hs4le qsrc qdst
      (own_source4_none_taken hinv.cfgEq hinv.routes4Take plain4 hinv.addr4 hinv.addr6 _))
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
               let i21 ← redirStage1 mem s.host qsrc qdst qtos
               let i22 ← icmp.Icmp.reroute4 mem i21 qsrc qdst qtos gw
               ok { s.host with
                 last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
                 redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
                 redirect4_set := true, redirect4_gw := gw }) := by
      rw [hpre_eq, hbadq_f]
      simp only [Bool.false_eq_true, ↓reduceIte, hbon, htop, hnib, hlow, decide_false, Bool.or_false, hbb, hself, hours, hqtos, hs0, hs1, hs2, hs3, hsent,
        hd0, hd1, hd2, hd3, hbdir, lift, bind_ok, qsrc, qdst]
    cases bdir with
    | true =>
      exact hkeep0 (by rw [hstep_dir]; rfl) (fun hnoerr =>
        ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
          ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false
              received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
              allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩
              outcome := ⟨rfl, ⟨(fun hacc => by
                exfalso; have hdt := hacc.2.2.1; dsimp only at hdt; rw [hqsrc_w, hqdst_bv] at hdt
                change direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false at hdt
                rw [← hbdir_eq] at hdt; cases hdt),
                fun _ => rfl⟩⟩ },
            fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩,
           fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
             unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩⟩)
    | false =>
      have hndir : direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := hbdir_eq.symm
      have hndir0 : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := by
        rw [← direct4_indep c e4 e6 g4 g6]; exact hndir
      obtain ⟨sg4, hsg4, hnh_at⟩ := next_hop4_for_redirect (plain4 := plain4) hinv qsrc qdst qtos s.host.now
      have hrok_sg : ∀ g, sg4 = some g → ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some g.bv) :=
        fun g hg => by subst hg; exact ⟨qdst.bv, hsg4⟩
      have hns_sg : sg4 = none ∨ NoStaleRoute4 (redirOf s.host) q.paths := by
        rcases hns with rfl | hns_ok
        · cases sg4 with
          | none => exact Or.inl rfl
          | some g => simp only [List.map_nil, LongestPrefixRoute4] at hsg4; obtain ⟨_, hm, _⟩ := hsg4; cases hm
        · exact Or.inr hns_ok
      change Host.next_hop4_for_at mem s.host qsrc qdst qtos s.host.now = _ at hnh_at
      cases hhop : hop4WithStatic c e4 (redirOf s.host) sg4 qsrc qdst qtos with
      | none =>
        have hnofh : ¬ FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) q.paths kq (natBytes 4 sender.val) := by
          intro found
          obtain ⟨y, hy, _⟩ := hop4WithStatic_of_firstHop_hostConfigWithStatic
            hinv.paths sg4 hns_sg qsrc qdst qtos _ found
          rw [hhop] at hy
          cases hy
        exact hkeep_sg sg4 hrok_sg (by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, hnh_at, hhop, bind_ok])
          (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
              x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false
              received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
              allowed := ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inr (by
                dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, hdm_src, hsrc_nb, addr4_natBytes sender, UScalar.bv_toNat]
                exact hnofh), rfl⟩)⟩, outcome := ⟨rfl, rfl⟩ },
            fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
      | some hop =>
        by_cases hne : hop != sender
        · have hhop_ne : hop ≠ sender := bne_iff_ne.mp hne
          have hnofh : ¬ FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) q.paths kq (natBytes 4 sender.val) := by
            intro found
            obtain ⟨y, hy, hnb⟩ := hop4WithStatic_of_firstHop_hostConfigWithStatic
              hinv.paths sg4 hns_sg qsrc qdst qtos _ found
            rw [hhop, Option.some.injEq] at hy
            subst hy
            exact hhop_ne (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hnb.symm))
          exact hkeep_sg sg4 hrok_sg (by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, hnh_at, hhop, hne, bind_ok])
            (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (now := t) {
                x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false
                received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
                allowed := ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inr (by
                  dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, hdm_src, hsrc_nb, addr4_natBytes sender, UScalar.bv_toNat]
                  exact hnofh), rfl⟩)⟩, outcome := ⟨rfl, rfl⟩ },
              fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
        · have hhop_eq : hop = sender := by
            by_contra h; exact hne (bne_iff_ne.mpr h)
          subst hhop_eq
          let kold : PathKey := ⟨false, natBytes 4 s.host.redirect4_src.val, natBytes 4 s.host.redirect4_dst.val, s.host.redirect4_tos.val⟩
          let hNoRedir : IpHostV4Red R MB := { s.host with redirect4_set := false }
          let repCond : Bool := s.host.redirect4_set &&
            (((s.host.redirect4_src != qsrc) || (s.host.redirect4_dst != qdst)) || (s.host.redirect4_tos != qtos))
          obtain ⟨i21, owed1, backOpt, hi21, hc21, hsz21, howes21, hwire21, hoved1_eq, hback_ok⟩ :
              ∃ (i21 : _) (owed1 : _) (backOpt : Option U32),
                redirStage1 mem s.host qsrc qdst qtos = ok i21 ∧
                i21.count = s.host.icmp.count ∧ i21.size = s.host.icmp.size ∧
                Owes mem i21 owed1 ∧
                (∀ f ∈ owed1, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
                  (byteAt f.bytes 0 / 16 = 4 → IpLayerSend.OwedHeader4 f.bytes)) ∧
                (owed1 = match backOpt with | none => q.owed | some back => q.owed.map (rerouteFrame kold (natBytes 4 back.val))) ∧
                (∀ back, backOpt = some back → repCond = true ∧
                  (r4 = [] → hop4For c e4 none s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos = some back)) := by
            by_cases hrep : repCond = true
            · have hinvNoR : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hNoRedir } { q with paths := { q.paths with routes := [] } } := by
                exact { hinv with
                  pmax := hinv.pmax.frame rfl rfl rfl
                  last4 := fun _ _ hl => by have h0 := hinv.last4Redir ((Bool.and_eq_true _ _).mp hrep).1; rw [h0] at hl; cases hl
                  last4Redir := fun h => by cases h
                  redirGateway := fun h => by cases h
                  routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
                  paths := hinv.paths.configured (after := none) rfl }
              obtain ⟨sg4_1, hsg4_1, hnh_1⟩ := next_hop4_for_redirect (plain4 := plain4) hinvNoR
                s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos s.host.now
              change Host.next_hop4_for_at mem hNoRedir s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos s.host.now = _ at hnh_1
              cases ho1 : hop4WithStatic c e4 (redirOf hNoRedir) sg4_1
                  s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos with
              | none =>
                refine ⟨s.host.icmp, q.owed, none, ?_, rfl, rfl, hinv.owed, hinv.owedWire, rfl, fun _ h => by cases h⟩
                unfold redirStage1; simp only [show (s.host.redirect4_set && (((s.host.redirect4_src != qsrc) || (s.host.redirect4_dst != qdst)) ||
                  (s.host.redirect4_tos != qtos))) = true from hrep, ↓reduceIte]; rw [hnh_1, ho1, bind_ok]
              | some back =>
                obtain ⟨i21, hr1⟩ := reroute4_spec mem hinv.memLaws s.host.icmp q.owed
                  s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos back hinv.owed hinv.icmpCountHalf
                refine ⟨i21, q.owed.map (rerouteFrame kold (natBytes 4 back.val)), some back, ?_,
                  hr1.count_eq, hr1.size_eq, hr1.owes, ?_, rfl, ?_⟩
                · unfold redirStage1; simp only [show (s.host.redirect4_set && (((s.host.redirect4_src != qsrc) || (s.host.redirect4_dst != qdst)) ||
                    (s.host.redirect4_tos != qtos))) = true from hrep, ↓reduceIte]; rw [hnh_1, ho1, bind_ok]; exact hr1.run
                · intro f' hf'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
                  exact ⟨by rw [rerouteFrame_bytes]; exact (hinv.owedWire f hf).1,
                    by rw [rerouteFrame_tos]; exact (hinv.owedWire f hf).2.1,
                    by rw [rerouteFrame_bytes]; exact (hinv.owedWire f hf).2.2⟩
                · intro b hb; injection hb with hb; subst hb
                  refine ⟨hrep, fun hr4 => ?_⟩
                  subst hr4
                  have hsg1_n : sg4_1 = none := by
                    cases sg4_1 with | none => rfl | some g => simp only [List.map_nil, LongestPrefixRoute4] at hsg4_1; obtain ⟨_, hm, _⟩ := hsg4_1; cases hm
                  subst hsg1_n
                  have hredir0 : redirOf hNoRedir = none := rfl
                  rw [hredir0] at ho1; exact ho1
            · exact ⟨s.host.icmp, q.owed, none, by unfold redirStage1; simp [show (s.host.redirect4_set &&
                (((s.host.redirect4_src != qsrc) || (s.host.redirect4_dst != qdst)) || (s.host.redirect4_tos != qtos))) = false from Bool.eq_false_iff.mpr hrep],
                rfl, rfl, hinv.owed, hinv.owedWire, rfl, fun _ h => by cases h⟩
          obtain ⟨i22, hr2⟩ := reroute4_spec mem hinv.memLaws i21 owed1 qsrc qdst qtos gw howes21 (by rw [hc21]; exact hinv.icmpCountHalf)
          let h' : IpHostV4Red R MB :=
            { s.host with
              last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
              redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
              redirect4_set := true, redirect4_gw := gw }
          let st' : HostPaths := { q.paths with routes := [⟨kq, natBytes 4 gw.val⟩] }
          let owed' : List StackBoundary.Frame := owed1.map (rerouteFrame kq (natBytes 4 gw.val))
          have hp' : RoutedPaths c (redirOf h') st' := hinv.paths.configured rfl
          have hwire' : ∀ f ∈ owed', f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
            (byteAt f.bytes 0 / 16 = 4 → IpLayerSend.OwedHeader4 f.bytes) := by
            intro f' hf'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
            exact ⟨by rw [rerouteFrame_bytes]; exact (hwire21 f hf).1,
              by rw [rerouteFrame_tos, rerouteFrame_bytes]; exact (hwire21 f hf).2⟩
          have hinv' : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' } :=
            { hinv with
              pmax := hinv.pmax.frame rfl rfl rfl
              last4 := fun _ _ hl => by simp [h'] at hl
              last4Redir := fun _ => rfl, redirGateway := fun _ => hgw_nb
              routeCache := ⟨fun _ => rfl, hinv.routeCache.last6_valid⟩
              owed := hr2.owes
              icmpCountHalf := by show i22.count.val + i22.count.val ≤ _; rw [hr2.count_eq, hc21]; exact hinv.icmpCountHalf
              icmpSizeMtu := by show c.mtu.val ≤ i22.size.val; rw [hr2.size_eq, hsz21]; exact hinv.icmpSizeMtu
              icmpSizeMax := by show i22.size.val ≤ 65535; rw [hr2.size_eq, hsz21]; exact hinv.icmpSizeMax
              owedWire := hwire', paths := hp'
              ringFrozen := by show q.ring = i22.count.val; rw [hr2.count_eq, hc21]; exact hinv.ringFrozen }
          have hfh_kq : FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) st' kq (natBytes 4 gw.val) := by
            have hrem' : direct (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) false (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := by
              unfold direct hostConfigWithStatic; simp only [Bool.false_eq_true, ↓reduceIte]
              change direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false
              rw [direct4_indep]; exact hndir0
            have hnot_rep' : ¬ Replaceable (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) st' false (natBytes 4 gw.val) := by
              intro hr; unfold Replaceable at hr; rw [hp'.failed] at hr; simp at hr
            exact .cached ⟨kq, natBytes 4 gw.val⟩ hrem' (by simp [HostPaths.route, st', kq]) hnot_rep'
              (legal_of_not_bcastHop4 c e4 e6 g4 g6 kq rfl gw hgw_nb)
          have hrerouted : Rerouted (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) st' q.owed owed' := by
            cases hbo : backOpt with
            | none =>
              have how : owed' = q.owed.map (rerouteFrame kq (natBytes 4 gw.val)) := by rw [hbo] at hoved1_eq; simp [owed', hoved1_eq]
              rw [how]
              refine rerouted_map _ _ _ _ (fun f _ => ?_)
              refine ⟨rerouteFrame_bytes _ _ _, rerouteFrame_tos _ _ _, ?_⟩
              by_cases hon : OnPath4 f kq
              · right; rw [rerouteFrame_of _ _ _ hon, frameKey_of_onPath4 hon]; exact hfh_kq
              · left; rw [rerouteFrame_of_not _ _ _ hon]
            | some back =>
              obtain ⟨hrep_t, hback_nil⟩ := hback_ok back hbo
              rcases hstage1 with rfl | hqnil | hset_f
              · have hsg_n : sg4 = none := by
                  cases sg4 with
                  | none => rfl
                  | some g => simp only [List.map_nil, LongestPrefixRoute4] at hsg4; obtain ⟨_, hm, _⟩ := hsg4; cases hm
                subst hsg_n
                have how : owed' = q.owed.map (fun f => rerouteFrame kq (natBytes 4 gw.val) (rerouteFrame kold (natBytes 4 back.val) f)) := by
                  rw [hbo] at hoved1_eq; simp [owed', hoved1_eq, List.map_map]
                rw [how]
                refine rerouted_map _ _ _ _ (fun f _ => ?_)
                refine ⟨by rw [rerouteFrame_bytes, rerouteFrame_bytes], by rw [rerouteFrame_tos, rerouteFrame_tos], ?_⟩
                by_cases hon2 : OnPath4 (rerouteFrame kold (natBytes 4 back.val) f) kq
                · right
                  have hon2f : OnPath4 f kq := by unfold OnPath4 at hon2 ⊢; rw [rerouteFrame_bytes] at hon2; exact hon2
                  rw [rerouteFrame_of _ _ _ hon2, frameKey_of_onPath4 hon2f]; exact hfh_kq
                · rw [rerouteFrame_of_not _ _ _ hon2]
                  by_cases hon1 : OnPath4 f kold
                  · right
                    rw [rerouteFrame_of _ _ _ hon1, frameKey_of_onPath4 hon1]
                    have hcfg0 : hostConfigWithStatic (hostOf c e4 e6 g4 g6) none none = hostOf c e4 e6 g4 g6 := rfl
                    rw [hcfg0, RoutedPaths.firstHop4_iff c e4 e6 g4 g6 _ _ hp']
                    refine ⟨back, ?_, rfl⟩
                    have hne_old : ¬ (qsrc = s.host.redirect4_src ∧ qdst = s.host.redirect4_dst ∧ qtos = s.host.redirect4_tos) := by
                      simp only [repCond, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hrep_t
                      rintro ⟨h1, h2, h3⟩; rcases hrep_t.2 with (h | h) | h <;> [exact h h1.symm; exact h h2.symm; exact h h3.symm]
                    have hhop_old := hback_nil rfl
                    unfold hop4For at hhop_old ⊢
                    simp only [redirOf, h', ↓reduceIte, hne_old]
                    exact hhop_old
                  · left; rw [rerouteFrame_of_not _ _ _ hon1]
              · rw [hbo] at hoved1_eq; simp [owed', hoved1_eq, hqnil, Rerouted]
              · simp [repCond, hset_f] at hrep_t
          have hred_ok : Redirected q.paths (source4 w) kq (natBytes 4 gw.val) st' :=
            RedirectedFields.spec {
              route_set := by simp [HostPaths.route, st'],
              routes_from := fun e he => Or.inr (by simpa [st'] using he),
              failed_eq := rfl, paths_eq := rfl, positive_kept := Or.inl rfl }
          have hacc : RedirectAcceptable4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) q.paths (source4 w) kq
              (natBytes 4 gw.val) := by
            have hhead := StackGlue.Redirect.natBytes4_head gw.val (u32_lt gw)
            have h24 : gw.val / 2 ^ 24 ≠ 0 := fun h => hlow.1 (UScalar.eq_of_val_eq (by
              rw [htopv, Nat.shiftRight_eq_div_pow]; exact h))
            have h28 : gw.val / 2 ^ 28 ≠ 14 := fun h => hlow.2 (UScalar.eq_of_val_eq (by
              rw [hnibv, Nat.shiftRight_eq_div_pow]; exact h))
            refine ⟨rfl, hbon_spec.symm, hndir, ?_, legal_of_not_bcastHop4 c e4 e6 g4 g6 kq rfl gw hgw_nb,
              by rw [hhead]; exact h24, by rw [hhead, Nat.div_div_eq_div_mul]; exact h28, hfrom, hown, ?_⟩
            · rw [hsrc_nb]; exact (firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed hinv.paths (redirUnicast_of_host hinv.redirGateway) hns sg4
                (fun empty => by rcases sg4 with _ | g; · rfl
                                 · subst empty; obtain ⟨_, hm, _⟩ := hsg4; cases hm) qsrc qdst qtos _).mpr ⟨hop, hhop, rfl⟩
            · rw [hsrc_nb]; exact fun h => hself (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h))
          have hno_err : ∀ e, ¬ Icmp4HasError d_m.payload e := by
            intro e he; rw [hdm_pay] at he
            have hhl_le_q : v4HeaderLen ((payload4 w).drop 8) ≤ ((payload4 w).drop 8).length := by
              have : ¬ qs.length < qhl.val := fun h => hbadq.2 (decide_eq_true (by simpa [Slice.len_val] using h))
              omega
            cases e with
            | truncated => unfold Icmp4HasError icmpType at he; rw [ht5, hmlen, show icmp4MinLength 5 = 8 by decide] at he; omega
            | badChecksum => exact he.2 hcv
            | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [ht5] at he; simp at he
            | undefinedCode => unfold Icmp4HasError icmp4CodeZeroTypes icmpType at he; rw [ht5] at he; simp at he
            | shortQuote =>
              unfold Icmp4HasError icmpType at he
              simp only [ht5, show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte] at he
              omega
          refine ⟨h', .updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
            st', owed', sg4, {
              run := by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, hnh_at, hhop, hne, bind_ok]; rw [hi21, bind_ok, hr2.run, bind_ok]
              route_ok := hrok_sg
              answer := ⟨fun _ => ⟨d_m, hdm, fun _ =>
                Answer4ResponseFields.spec (now := t) {
                  x := _, dest_spec := spec_c, meaning := hmean5, spec_dest := hspec_c, frag_reply := false
                  received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
                  allowed := ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩
                  outcome := ⟨rfl, ⟨fun _ => by dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hred_ok,
                    fun hno => (hno (by dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hacc)).elim⟩⟩ },
                fun ⟨e, he⟩ => False.elim (hno_err e he)⟩,
               fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
                 unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩
              rerouted := hrerouted, inv := hinv'
              no_stale := fun _ => Or.inr fun e he _ => by
                simp only [st', List.mem_singleton] at he; subst he
                exact ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl⟩
              limit_last := rfl, now_kept := rfl }⟩

end NativeV4Redirect

#print axioms native_v4_handle_redirect

end StackGlue.Poll

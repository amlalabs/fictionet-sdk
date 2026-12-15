import StackProofs.Top.Glue.PollEntryIpConfiguredIngressV4
import IpLayer.Lemmas.Redirect

/-! Configured IPv4 redirect handling, whole-datagram delivery, and non-fragment
arrival specs directly on `IpConfiguredInv` with live static routes (`r4`, `r6`),
retained legacy IPv4 owed frames, and retained legacy IPv4 reassemblies:
- `v4_handle_redirect_configured` (native `v4.handle_redirect` with live `r4`
  and `reroute4`, preserving all retained owed frames and `owedOk6`),
- `v4_deliver_configured` (native `v4.deliver` for arbitrary `now : U64`,
  handling transport datagrams, ICMPv4 Echo/Redirect with control-only
  `LeftOwed` bailout and `settle_owed`, and ICMPv4 quoted errors),
- `v4_arrive_nonfrag_configured` (native `v4.arrive` for malformed, unaddressed,
  acquiring, and whole IPv4 datagrams). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V4RedirectConfigured

variable {R MB : Usize}

private abbrev IpHostA4 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- Rerouting an owed frame along an IPv4 path preserves its wire bounds, `tos`,
and every IPv6 frame's `OwedFrameOk` under any redirect cache. -/
private theorem rerouteFrame_preserves_wire_and_v6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {redir redir' : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) (k : PathKey) (gw : U32) (f : StackBoundary.Frame)
    (hwire : f.bytes.length ≤ c.mtu.val ∧ f.tos = 0)
    (hv6 : f.nextHop.length ≠ 4 → OwedFrameOk c e4 e6 g4 g6 redir f) :
    let f' := rerouteFrame k (natBytes 4 gw.val) f
    (f'.bytes.length ≤ c.mtu.val ∧ f'.tos = 0) ∧
    (f'.nextHop.length ≠ 4 → OwedFrameOk c e4 e6 g4 g6 redir' f') := by
  intro f'
  refine ⟨⟨by rw [rerouteFrame_bytes]; exact hwire.1, by rw [rerouteFrame_tos]; exact hwire.2⟩, fun hne => ?_⟩
  by_cases hon : OnPath4 f k
  · exfalso; apply hne
    have : f'.nextHop = natBytes 4 gw.val := by simp [f', rerouteFrame_of _ _ _ hon]
    rw [this, length_natBytes]
  · have heq : f' = f := rerouteFrame_of_not _ _ _ hon
    rw [heq] at hne ⊢
    have hok := hv6 hne
    by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
    · exact ok6_keep c e4 e6 g4 g6 redir redir' st hp f hok his6
    · exfalso
      have hnot6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
        Bool.eq_false_iff.mpr his6
      obtain ⟨⟨dg, hdg, _⟩, _⟩ := hok.2.2.1 hnot6
      have hlen20 : 20 ≤ f.bytes.length := ipv4Meaning_len hdg
      obtain ⟨s, d, t, hk⟩ := key4_form f.bytes hlen20
      have hfh : FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 s.val, natBytes 4 d.val, t.val⟩ f.nextHop := by
        have h4 := (hok.2.2.2 st hp).1
        simp only [hnot6, Bool.false_eq_true, ↓reduceIte, hk] at h4
        exact h4
      obtain ⟨y, _, hnh⟩ := owedHop4 c e4 e6 g4 g6 redir st hp s d t f.nextHop hfh
      apply hne; rw [hnh, length_natBytes]

/-- Outcome of `v4.handle_redirect` on `IpConfiguredInv` with live `r4`. -/
structure V4RedirectConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (sender : U32) (msg : Slice U8) (h' : IpHostA4 R MB) (owed' : List StackBoundary.Frame) : Prop where
  run : v4.handle_redirect (StackEffect.Tx.ipMem R MB) s.host sender msg = ok h'
  now_kept : h'.now = s.host.now
  limit_last : h'.limit.last = s.host.limit.last
  owes : Owes (StackEffect.Tx.ipMem R MB) h'.icmp owed'
  owedWire : ∀ f ∈ owed', f.bytes.length ≤ c.mtu.val ∧ f.tos = 0
  owedOk6 : ∀ f ∈ owed', f.nextHop.length ≠ 4 → OwedFrameOk c e4 e6 g4 g6 (redirOf h') f
  outcome :
    (h' = s.host ∧ owed' = q.owed ∧ IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q) ∨
    (∃ (qsrc qdst : U32) (qtos : U8) (gw : U32),
      direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false ∧
      bcastHop4 e4 gw = false ∧
      FirstHop4Static c e4 r4 (redirOf s.host) s.host.now qsrc qdst qtos sender ∧
      h' = { s.host with
        last4 := (0#u32, none), icmp := h'.icmp, last4_until := core.num.U64.MAX,
        redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
        redirect4_set := true, redirect4_gw := gw } ∧
      h'.icmp.count = s.host.icmp.count ∧ h'.icmp.size = s.host.icmp.size ∧
      ((r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false)) →
        IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' }
          { q with
            paths := { q.paths with routes := [⟨⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩, natBytes 4 gw.val⟩] },
            owed := owed' }))

/-- Native `v4.handle_redirect` on `IpConfiguredInv` with live `r4`, preserving
all retained legacy IPv4 owed frames, `owedWire`, and `owedOk6`. -/
theorem v4_handle_redirect_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (sender : U32) (msg : Slice U8) :
    ∃ h' owed', V4RedirectConfiguredPost c e4 e6 r4 r6 g4 g6 s q sender msg h' owed' := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hkeep : v4.handle_redirect mem s.host sender msg = ok s.host →
      ∃ h' owed', V4RedirectConfiguredPost c e4 e6 r4 r6 g4 g6 s q sender msg h' owed' :=
    fun hrun => ⟨s.host, q.owed, hrun, rfl, rfl, hinv.owed, hinv.owedWire, hinv.owedOk6,
      Or.inl ⟨rfl, rfl, hinv⟩⟩
  by_cases hlt28 : Slice.len msg < 28#usize
  · exact hkeep (by unfold v4.handle_redirect; simp [hlt28])
  have hge28 : 28 ≤ msg.length := by scalar_tac
  obtain ⟨code, hcode, _⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
  by_cases hcode3 : code > 3#u8
  · exact hkeep (by unfold v4.handle_redirect; simp only [hlt28, hcode, hcode3, ↓reduceIte, bind_ok])
  obtain ⟨g0, hg0, _⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
  obtain ⟨g1, hg1, _⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
  obtain ⟨g2, hg2, _⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
  obtain ⟨g3, hg3, _⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
  let gw : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [g0, g1, g2, g3])
  obtain ⟨qs, hqs, _, hqs_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) msg { start := 8#usize } ⦃ sl =>
        sl.val = msg.val.drop 8 ∧ sl.length = msg.length - 8 ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hqs_20 : 20 ≤ qs.length := by omega
  obtain ⟨qb0, hqb0, _⟩ := slice_idx_ok qs 0#usize 0 rfl (by omega)
  obtain ⟨qver, hqver, _⟩ := ok_of_spec (show qb0 >>> 4#i32 ⦃ v => v.val = qb0.val >>> 4 ⦄ by
    step as ⟨v, hv, _⟩; exact hv)
  have hqihl_lt16 : (UScalar.cast .Usize (qb0 &&& 15#u8) : Usize).val < 16 := by
    rw [U8.cast_Usize_val_eq, UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨qhl, hqhl, _⟩ := ok_of_spec (Usize.mul_spec (x := UScalar.cast .Usize (qb0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  have hpre : v4.handle_redirect mem s.host sender msg =
      (if (((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)
       then ok s.host
       else do
         let b ← v4.on_arrival_net mem s.host gw
         if b then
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
                   let i21 ← redirStage1 mem s.host q_src q_dst q_tos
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
  · exact hkeep (by rw [hpre, hbadq]; rfl)
  have hbadq_f : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = false :=
    Bool.eq_false_iff.mpr hbadq
  obtain ⟨bon, hbon, _⟩ := ok_of_spec (on_arrival_net_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq gw)
  cases bon with
  | false => exact hkeep (by rw [hpre, hbadq_f]; simp [hbon])
  | true =>
    obtain ⟨bb, hbb, hbb_eq⟩ := ok_of_spec (broadcast_hop4_spec mem s.host s4 hs4 hs4le gw)
    rw [hs4eq] at hbb_eq
    cases bb with
    | true => exact hkeep (by rw [hpre, hbadq_f]; simp [hbon, hbb])
    | false =>
      have hgw_nb : bcastHop4 e4 gw = false := hbb_eq.symm
      obtain ⟨qtos, hqtos, _⟩ := slice_idx_ok qs 1#usize 1 rfl (by omega)
      obtain ⟨s0, hs0, _⟩ := slice_idx_ok qs 12#usize 12 rfl (by omega)
      obtain ⟨s1, hs1, _⟩ := slice_idx_ok qs 13#usize 13 rfl (by omega)
      obtain ⟨s2, hs2, _⟩ := slice_idx_ok qs 14#usize 14 rfl (by omega)
      obtain ⟨s3, hs3, _⟩ := slice_idx_ok qs 15#usize 15 rfl (by omega)
      let qsrc : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [s0, s1, s2, s3])
      obtain ⟨d0, hd0, _⟩ := slice_idx_ok qs 16#usize 16 rfl (by omega)
      obtain ⟨d1, hd1, _⟩ := slice_idx_ok qs 17#usize 17 rfl (by omega)
      obtain ⟨d2, hd2, _⟩ := slice_idx_ok qs 18#usize 18 rfl (by omega)
      obtain ⟨d3, hd3, _⟩ := slice_idx_ok qs 19#usize 19 rfl (by omega)
      let qdst : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [d0, d1, d2, d3])
      obtain ⟨bdir, hbdir, hbdir_eq⟩ := ok_of_spec (is_direct4_spec mem s.host e6 g4 g6 s4 hs4 hs4le qsrc qdst)
      rw [hinv.cfgEq, hs4eq] at hbdir_eq
      have hdir_step : v4.handle_redirect mem s.host sender msg =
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
        rw [hpre, hbadq_f]
        simp only [Bool.false_eq_true, ↓reduceIte, hbon, hbb, hqtos, hs0, hs1, hs2, hs3,
          hd0, hd1, hd2, hd3, hbdir, lift, bind_ok, qsrc, qdst]
      cases bdir with
      | true => exact hkeep (by rw [hdir_step]; rfl)
      | false =>
        have hndir : direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := hbdir_eq.symm
        obtain ⟨sg4, hsg4, hnh_at⟩ := ipConfiguredInv_next_hop4_for_at hinv qsrc qdst qtos s.host.now
        change Host.next_hop4_for_at mem s.host qsrc qdst qtos s.host.now = _ at hnh_at
        cases hhop : hop4WithStatic c e4 (redirOf s.host) sg4 qsrc qdst qtos with
        | none => exact hkeep (by rw [hdir_step]; simp only [Bool.false_eq_true, ↓reduceIte, hnh_at, hhop, bind_ok])
        | some hop =>
          by_cases hne_s : (hop != sender) = true
          · exact hkeep (by rw [hdir_step]; simp only [Bool.false_eq_true, ↓reduceIte, hnh_at, hhop, bind_ok, hne_s])
          · have hhop_eq : hop = sender := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne_s)
            subst hhop_eq
            have hfh_sender : FirstHop4Static c e4 r4 (redirOf s.host) s.host.now qsrc qdst qtos hop :=
              ⟨sg4, hsg4, hhop⟩
            -- Stage 1: optionally reroute the replaced redirect path back to its non-redirected first hop.
            let hNoRedir : IpHostA4 R MB := { s.host with redirect4_set := false }
            obtain ⟨i21, owed1, hi21, hc21, hsz21, howes21, hwire21, hv6_21⟩ :
                ∃ i21 owed1,
                  redirStage1 mem s.host qsrc qdst qtos = ok i21 ∧
                  i21.count = s.host.icmp.count ∧ i21.size = s.host.icmp.size ∧
                  Owes mem i21 owed1 ∧
                  (∀ f ∈ owed1, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0) ∧
                  (∀ f ∈ owed1, f.nextHop.length ≠ 4 → OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f) := by
              by_cases hrep : (s.host.redirect4_set && (((s.host.redirect4_src != qsrc) || (s.host.redirect4_dst != qdst)) ||
                  (s.host.redirect4_tos != qtos))) = true
              · have hinvNoR : IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := hNoRedir } { q with paths := { q.paths with routes := [] } } := by
                  have hp0 : PathsInv c none { q.paths with routes := [] } :=
                    ⟨hinv.paths.1, hinv.paths.2.1, (fun _ hm => by cases hm), (fun _ _ _ _ hr => by cases hr)⟩
                  refine {
                    memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk
                    pmax := hinv.pmax.frame rfl rfl rfl
                    addr4 := hinv.addr4, addr6 := hinv.addr6, groups4Len := hinv.groups4Len, groups4Take := hinv.groups4Take
                    groups6Len := hinv.groups6Len, groups6Take := hinv.groups6Take
                    last4 := fun d nh hl => by
                      have hset : s.host.redirect4_set = true := ((Bool.and_eq_true _ _).mp hrep).1
                      have h0 := hinv.last4Redir hset; rw [h0] at hl; cases hl
                    last4Redir := fun h => by cases h
                    redirGateway := fun h => by cases h
                    last6 := hinv.last6
                    reasm := hinv.reasm, owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf
                    icmpSizeMtu := hinv.icmpSizeMtu, icmpSizeMax := hinv.icmpSizeMax, owedWire := hinv.owedWire
                    owedOk6 := fun f hf hne => by
                      have hok := hinv.owedOk6 f hf hne
                      by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
                      · exact ok6_keep c e4 e6 g4 g6 (redirOf s.host) none q.paths hinv.paths f hok his6
                      · exfalso
                        have hnot6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := Bool.eq_false_iff.mpr his6
                        obtain ⟨⟨dg, hdg, _⟩, _⟩ := hok.2.2.1 hnot6
                        obtain ⟨s0, d0, t0, hk0⟩ := key4_form f.bytes (ipv4Meaning_len hdg)
                        have h4 := (hok.2.2.2 q.paths hinv.paths).1
                        simp only [hnot6, Bool.false_eq_true, ↓reduceIte, hk0] at h4
                        obtain ⟨y, _, hnh⟩ := owedHop4 c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths s0 d0 t0 f.nextHop h4
                        exact hne (by rw [hnh, length_natBytes])
                    limit := hinv.limit, limit4 := hinv.limit4, limitLeNow := hinv.limitLeNow, nowBelowMax := hinv.nowBelowMax
                    paths := by simpa [redirOf, hNoRedir] using hp0
                    ident4Valid := hinv.ident4Valid, ident4Clock := hinv.ident4Clock, ident4Deadline := hinv.ident4Deadline
                    sent4Ids := hinv.sent4Ids, heldNone := hinv.heldNone, anyIpOff := hinv.anyIpOff
                    routes4Len := hinv.routes4Len, routes4Take := hinv.routes4Take
                    routes6Len := hinv.routes6Len, routes6Take := hinv.routes6Take
                    expiry6Min := hinv.expiry6Min, expiry4Min := hinv.expiry4Min, agedLe := hinv.agedLe
                    slotsFrozen := hinv.slotsFrozen, ringFrozen := hinv.ringFrozen, dataRoom := hinv.dataRoom
                    reassemblyData4 := hinv.reassemblyData4, sound := hinv.sound, v4Live := hinv.v4Live
                    pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4
                    sixLen := hinv.sixLen, six := hinv.six, sixValid := hinv.sixValid, holdNone := hinv.holdNone }
                obtain ⟨sg4_1, _, hnh_1⟩ := ipConfiguredInv_next_hop4_for_at hinvNoR
                  s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos s.host.now
                change Host.next_hop4_for_at mem hNoRedir s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos s.host.now = _ at hnh_1
                cases ho1 : hop4WithStatic c e4 (redirOf hNoRedir) sg4_1
                    s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos with
                | none =>
                  refine ⟨s.host.icmp, q.owed, ?_, rfl, rfl, hinv.owed, hinv.owedWire, hinv.owedOk6⟩
                  unfold redirStage1; simp only [hrep, ↓reduceIte, hNoRedir] at *; rw [hnh_1, ho1, bind_ok]
                | some back =>
                  obtain ⟨i21, hr1⟩ := reroute4_spec mem hinv.memLaws s.host.icmp q.owed
                    s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos back hinv.owed hinv.icmpCountHalf
                  refine ⟨i21, q.owed.map (rerouteFrame ⟨false, natBytes 4 s.host.redirect4_src.val,
                    natBytes 4 s.host.redirect4_dst.val, s.host.redirect4_tos.val⟩ (natBytes 4 back.val)),
                    ?_, hr1.count_eq, hr1.size_eq, hr1.owes, ?_, ?_⟩
                  · unfold redirStage1; simp only [hrep, ↓reduceIte]; rw [hnh_1, ho1, bind_ok]; exact hr1.run
                  · intro f' hf'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
                    exact (rerouteFrame_preserves_wire_and_v6 (redir' := redirOf s.host) hinv.paths _ back f (hinv.owedWire f hf) (hinv.owedOk6 f hf)).1
                  · intro f' hf' hne; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
                    exact (rerouteFrame_preserves_wire_and_v6 (redir' := redirOf s.host) hinv.paths _ back f (hinv.owedWire f hf) (hinv.owedOk6 f hf)).2 hne
              · exact ⟨s.host.icmp, q.owed, by unfold redirStage1; simp [hrep],
                  rfl, rfl, hinv.owed, hinv.owedWire, hinv.owedOk6⟩
            -- Stage 2: reroute the redirected path to `gw`.
            obtain ⟨i22, hr2⟩ := reroute4_spec mem hinv.memLaws i21 owed1 qsrc qdst qtos gw howes21 (by rw [hc21]; exact hinv.icmpCountHalf)
            let h' : IpHostA4 R MB :=
              { s.host with
                last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
                redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
                redirect4_set := true, redirect4_gw := gw }
            let owed' : List StackBoundary.Frame :=
              owed1.map (rerouteFrame ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ (natBytes 4 gw.val))
            have hrun : v4.handle_redirect mem s.host hop msg = ok h' := by
              rw [hdir_step]; simp only [Bool.false_eq_true, ↓reduceIte, hnh_at, hhop, hne_s, bind_ok]
              rw [hi21, bind_ok, hr2.run, bind_ok]
            have hwire' : ∀ f ∈ owed', f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 := by
              intro f' hf'; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
              exact (rerouteFrame_preserves_wire_and_v6 (redir' := redirOf h') hinv.paths _ gw f (hwire21 f hf) (hv6_21 f hf)).1
            have hv6' : ∀ f ∈ owed', f.nextHop.length ≠ 4 → OwedFrameOk c e4 e6 g4 g6 (redirOf h') f := by
              intro f' hf' hne; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
              exact (rerouteFrame_preserves_wire_and_v6 (redir' := redirOf h') hinv.paths _ gw f (hwire21 f hf) (hv6_21 f hf)).2 hne
            refine ⟨h', owed', hrun, rfl, rfl, hr2.owes, hwire', hv6',
              Or.inr ⟨qsrc, qdst, qtos, gw, hndir, hgw_nb, hfh_sender, rfl,
                hr2.count_eq.trans hc21, hr2.size_eq.trans hsz21, fun hgw_cond => ?_⟩⟩
            have hgw_ok : c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false := by
              rcases hgw_cond with hr4nil | hok
              · subst hr4nil
                have hhop4 := firstHop4Static_nil_iff.mp hfh_sender
                have hndir0 : direct4 (hostOf c e4 [] [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := by
                  rw [← direct4_indep c e4 e6 g4 g6]; exact hndir
                unfold hop4For at hhop4; rw [hndir0] at hhop4
                cases hro : redirOf s.host with
                | none =>
                  rw [hro] at hhop4; simp only [Bool.false_eq_true, ↓reduceIte] at hhop4
                  unfold gatewayHop4 at hhop4
                  split_ifs at hhop4 with h1 h2
                  exact ⟨h1, by simpa using h2⟩
                | some q0 =>
                  rcases q0 with ⟨rs, rd, rt, rg⟩
                  have hset : s.host.redirect4_set = true := by
                    unfold redirOf at hro; split_ifs at hro with hs; exact hs
                  exact ⟨(hinv.paths.2.2.2 rs rd rt rg hro).1, (hinv.redirGateway hset).1⟩
              · exact hok
            let kq : PathKey := ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩
            let st' : HostPaths := { q.paths with routes := [⟨kq, natBytes 4 gw.val⟩] }
            have hp' : PathsInv c (redirOf h') st' := by
              refine ⟨hinv.paths.1, hinv.paths.2.1, ?_, ?_⟩
              · intro e he; simp only [st', List.mem_singleton] at he; subst he
                exact ⟨(fun hc => by cases hc), fun _ => Or.inl ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl⟩⟩
              · intro rs rd rt rg hro
                simp only [redirOf, h', ↓reduceIte, Option.some.injEq] at hro
                obtain ⟨rfl, rfl, rfl, rfl⟩ : qsrc = rs ∧ qdst = rd ∧ qtos = rt ∧ gw = rg :=
                  ⟨congrArg Prod.fst hro, congrArg (fun x => x.2.1) hro,
                    congrArg (fun x => x.2.2.1) hro, congrArg (fun x => x.2.2.2) hro⟩
                exact ⟨hgw_ok.1, by simp [HostPaths.route, st', kq]⟩
            exact {
              memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk
              pmax := hinv.pmax.frame rfl rfl rfl
              addr4 := hinv.addr4, addr6 := hinv.addr6
              groups4Len := hinv.groups4Len, groups4Take := hinv.groups4Take
              groups6Len := hinv.groups6Len, groups6Take := hinv.groups6Take
              last4 := fun _ _ hl => by simp [h'] at hl
              last4Redir := fun _ => rfl, redirGateway := fun _ => ⟨hgw_ok.2, hgw_nb⟩
              last6 := hinv.last6, reasm := hinv.reasm, owed := hr2.owes
              icmpCountHalf := by show i22.count.val + i22.count.val ≤ _; rw [hr2.count_eq, hc21]; exact hinv.icmpCountHalf
              icmpSizeMtu := by show c.mtu.val ≤ i22.size.val; rw [hr2.size_eq, hsz21]; exact hinv.icmpSizeMtu
              icmpSizeMax := by show i22.size.val ≤ 65535; rw [hr2.size_eq, hsz21]; exact hinv.icmpSizeMax
              owedWire := hwire', owedOk6 := hv6'
              limit := hinv.limit, limit4 := hinv.limit4, limitLeNow := hinv.limitLeNow, nowBelowMax := hinv.nowBelowMax
              paths := hp', ident4Valid := hinv.ident4Valid, ident4Clock := hinv.ident4Clock
              ident4Deadline := hinv.ident4Deadline, sent4Ids := hinv.sent4Ids, heldNone := hinv.heldNone
              anyIpOff := hinv.anyIpOff, routes4Len := hinv.routes4Len, routes4Take := hinv.routes4Take
              routes6Len := hinv.routes6Len, routes6Take := hinv.routes6Take
              expiry6Min := hinv.expiry6Min, expiry4Min := hinv.expiry4Min, agedLe := hinv.agedLe
              slotsFrozen := hinv.slotsFrozen
              ringFrozen := by show q.ring = i22.count.val; rw [hr2.count_eq, hc21]; exact hinv.ringFrozen
              dataRoom := hinv.dataRoom, reassemblyData4 := hinv.reassemblyData4
              sound := hinv.sound, v4Live := hinv.v4Live, pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4,
              acquiring4 := hinv.acquiring4, sixLen := hinv.sixLen, six := hinv.six,
              sixValid := hinv.sixValid, holdNone := hinv.holdNone }

end V4RedirectConfigured

#print axioms v4_handle_redirect_configured

end StackGlue.Poll

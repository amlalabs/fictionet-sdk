import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRedirectEvict

/-! Lifted IPv4 `Ip.wrap`, lookup, clock, `Later`, and static-route send-replay
theorems on `IpNativeRoutedInv`:
1. `IpNativeRoutedInv` lookup, `payload_max6_at`, `set_now_monotone`, and
   `Sending.Later` helpers;
2. `ipNativeRoutedInv_wrap4_exact` and `ipNativeRoutedInv_wrap4_core` over
   arbitrary live static routes `r4`/`r6` and arbitrary `c.gateway4` (including
   `0#u32` and broadcast defaults);
3. `staticRouteSendReplay_send4_of_redirect_branch_routed`,
   `ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch`, and
   `ipNativeRoutedInv_wrap4_static_replay_rebuild`, preserving
   `IpNativeRoutedInv` and `IpNativeStaticRoutes6Clean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftWrap4

variable {R MB : Usize}

/-! ## Section 1: Exact IPv4 `Ip.wrap` on `IpNativeRoutedInv` -/

/-- Exact native IPv4 `Ip.wrap` writeback on `IpNativeRoutedInv` across the
full `68..65535` link MTU range with arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeRoutedInv_wrap4_exact
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {now : U64} {out out' : Slice U8}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View (ipMem R MB) s.host entries)
    (floorHeld : Bool)
    (hfloor : floorHeld = IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
      (core.num.U32.from_be_bytes da) (if callNow now > s.host.now then callNow now else s.host.now)
      s.host.config.path_mtu_expiry_ms.1)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (hsrc_ok : ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes sa).val = 0 ∧
        (core.num.U32.from_be_bytes da).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes sa) = true))
    (id : U16) (after : id4.Identifications)
    (hAllocation :
      let eff := if callNow now > s.host.now then callNow now else s.host.now
      let tuple : id4.Tuple := ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
      if (sendOf rq []).df4 floorHeld then id = 0#u16 ∧ after = s.host.ident4
      else ∃ (lifetime : U64) (issued : Nat),
        Host.identification_lifetime (ipMem R MB) s.host = ok lifetime ∧
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        id4.Identifications.take s.host.ident4 tuple eff lifetime = ok (some id, after) ∧
        IpLayerId4.Issue s.host.ident4 after tuple eff lifetime id issued)
    (hw : fictionet_proto_ip.ipv4.write out
        { tos := rq.tos, identification := id,
          dont_fragment := (sendOf rq []).df4 floorHeld, ttl := rq.hop_limit.getD c.hop_limit,
          protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
          destination := core.num.U32.from_be_bytes da } = ok (true, out')) :
    ∃ host_new,
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      host_new.config = s.host.config ∧ host_new.v4 = s.host.v4 ∧ host_new.v4_len = s.host.v4_len ∧
      host_new.v6 = s.host.v6 ∧ host_new.v6_len = s.host.v6_len ∧
      host_new.routes4 = s.host.routes4 ∧ host_new.routes4_len = s.host.routes4_len ∧
      host_new.routes6 = s.host.routes6 ∧ host_new.routes6_len = s.host.routes6_len ∧
      host_new.groups4 = s.host.groups4 ∧ host_new.groups4_len = s.host.groups4_len ∧
      host_new.groups6 = s.host.groups6 ∧ host_new.groups6_len = s.host.groups6_len ∧
      host_new.last6 = s.host.last6 ∧ host_new.last6_until = s.host.last6_until ∧
      host_new.icmp = s.host.icmp ∧ host_new.payload_max = s.host.payload_max ∧
      host_new.limit = s.host.limit ∧ host_new.limit4 = s.host.limit4 ∧
      host_new.pmtu6 = s.host.pmtu6 ∧ host_new.path_mtu_entries = s.host.path_mtu_entries ∧
      host_new.has_pmtu4 = s.host.has_pmtu4 ∧ host_new.has_pmtu6 = s.host.has_pmtu6 ∧
      host_new.link_mtu6 = s.host.link_mtu6 ∧ host_new.pmtu4 = s.host.pmtu4 ∧
      host_new.ident4_wake = s.host.ident4_wake ∧ host_new.six = s.host.six ∧
      host_new.acquiring4 = s.host.acquiring4 ∧
      ((sendOf rq []).df4 floorHeld = true ∧ host_new.ident4 = s.host.ident4 ∨
        ∃ (lifetime : U64) (issued : Nat),
          lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
          IpLayerId4.Issue s.host.ident4 host_new.ident4
            ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
            host_new.now lifetime id issued) ∧
      (∀ d nh, host_new.last4 = (d, some nh) →
        host_new.redirect4_set = false ∧
        ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
          hop4For c e4 none src d tos = some nh) ∧
      IpConfiguredRouteCache c e6 r4 r6 { s with host := host_new } ∧
      (host_new.redirect4_set = true → host_new.last4 = (0#u32, none)) ∧
      (redirOf host_new = redirOf s.host ∨
        (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf host_new = none ∧ q.owed = [] ∧
          ¬ (rs = core.num.U32.from_be_bytes sa ∧ rd = core.num.U32.from_be_bytes da ∧ rt = rq.tos))) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hcfg := hinv.cfgEq
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_val : eff.val = max (Machines.callTime now) s.host.now.val := by
    simpa [eff, Machines.callTime] using ipEff_val now s.host.now
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  let hBase := { s.host with config := s.host.config, now := eff }
  let df := (sendOf rq []).df4 floorHeld
  let tuple : id4.Tuple := ⟨src32, dst32, rq.protocol⟩
  let write4 (host : _) (flag : Bool) (identification : U16) := do
    let (_, bytes) ← fictionet_proto_ip.ipv4.write out
      { tos := rq.tos, identification, dont_fragment := flag,
        ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
        source := src32, destination := dst32 }
    ok ({ s with host }, bytes)
  let finish (host : _) := do
    let selected ← Host.send_df4 (ipMem R MB) host rq.df_mode dst32
    match selected with
    | .Set => write4 host true 0#u16
    | .Clear =>
      let lifetime ← Host.identification_lifetime (ipMem R MB) host
      let (got, ids) ← id4.Identifications.take host.ident4 tuple host.now lifetime
      match got with
      | none =>
        let empty ← core.slice.Slice.is_empty out
        if empty then ok ({ s with host := { host with ident4 := ids } }, out)
        else
          let bytes ← Slice.update out 0#usize 0#u8
          ok ({ s with host := { host with ident4 := ids } }, bytes)
      | some identification => write4 { host with ident4 := ids } false identification
  let sentHost (host : StackHost R MB) := { host with ident4 := after }
  have finish_eq (host : StackHost R MB) (view : IpLayerPmtu.Pmtu4View (ipMem R MB) host entries)
      (hhostFloor : floorHeld = IpLayerPmtu.floorHeld4 entries host.path_mtu_entries.1.val
        dst32 host.now host.config.path_mtu_expiry_ms.1)
      (hConfig : host.config = s.host.config) (hNow : host.now = eff) (hTable : host.ident4 = s.host.ident4) :
      finish host = ok ({ s with host := sentHost host }, out') := by
    have select := select_df4 (ipMem R MB) host rq entries view dst32
    rw [← hhostFloor] at select; unfold finish; rw [select, bind_tc_ok]
    by_cases atomic : df = true
    · have mode : (sendOf rq []).df4 floorHeld = true := atomic
      have allocation := hAllocation; simp only [mode, ↓reduceIte] at allocation
      obtain ⟨idZero, unchanged⟩ := allocation
      simp only [mode, ↓reduceIte, write4]
      have write := hw; rw [mode, idZero] at write; rw [write, bind_tc_ok]
      simp only [sentHost, unchanged, ← hTable]
    · have mode : (sendOf rq []).df4 floorHeld = false := Bool.eq_false_iff.mpr atomic
      have allocation := hAllocation; simp only [mode, Bool.false_eq_true, ↓reduceIte] at allocation
      obtain ⟨lifetime, _, lifetimeCall, _, take, _⟩ := allocation
      have lifeSame : Host.identification_lifetime (ipMem R MB) host = ok lifetime := by
        unfold Host.identification_lifetime at lifetimeCall ⊢; rwa [hConfig]
      have takeThis : id4.Identifications.take host.ident4 tuple host.now lifetime =
          ok (some id, after) := by rwa [hTable, hNow]
      simp only [mode, Bool.false_eq_true, ↓reduceIte, lifeSame, bind_tc_ok, takeThis]
      change write4 (sentHost host) false id = _; unfold write4
      have write := hw; rw [mode] at write; rw [write, bind_tc_ok]
  have identification (host : StackHost R MB) (hNow : host.now = eff) :
      (df = true ∧ (sentHost host).ident4 = s.host.ident4) ∨
      ∃ (lifetime : U64) (issued : Nat),
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        IpLayerId4.Issue s.host.ident4 (sentHost host).ident4 tuple host.now lifetime id issued := by
    by_cases atomic : df = true
    · have allocation := hAllocation; simp only [df] at atomic; simp only [atomic, ↓reduceIte] at allocation
      exact .inl ⟨atomic, allocation.2⟩
    · have mode : (sendOf rq []).df4 floorHeld = false := Bool.eq_false_iff.mpr atomic
      have allocation := hAllocation; simp only [mode, Bool.false_eq_true, ↓reduceIte] at allocation
      obtain ⟨lifetime, count, _, lifeVal, _, issue⟩ := allocation
      exact .inr ⟨lifetime, count, lifeVal, by rwa [hNow]⟩
  have hlast6_keep (host : StackHost R MB) (hNow : host.now = eff) (hL6 : host.last6 = s.host.last6)
      (hU6 : host.last6_until = s.host.last6_until) :
      ∀ src dst nh, host.last6 = (src, dst, some nh) →
        e6.any (fun e => decide (e.address = src)) = true ∧
        ∃ t₀ : U64, t₀.val ≤ host.now.val ∧
          hop6Of ((selectRoute6 r6 dst t₀).getD c.gateway6) e6 dst = some nh ∧
          (r6 ≠ [] → t₀.val < host.last6_until.val ∧
            ∀ r ∈ r6, t₀.val < r.expires_at.val → host.last6_until.val ≤ r.expires_at.val) := by
    intro src dst nh heq; rw [hL6] at heq
    obtain ⟨hHeld, t₀, ht₀, hhop, hlim⟩ := hinv.routeCache.last6_valid src dst nh heq
    exact ⟨hHeld, t₀, by rw [hNow]; exact ht₀.trans heff_ge, hhop, fun hne => by rw [hU6]; exact hlim hne⟩
  have hstep0 : (ipLayer R MB).wrap s now rq out = (do
      let host ← if (s.host.last4.1 != dst32) = true then
          Host.cache_hop4 (ipMem R MB) hBase src32 dst32 rq.tos else ok hBase
      finish host) := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      (ipMem R MB) s now rq out = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    rw [call_time_eq, bind_ok, heff_ok, bind_ok]
    cases hhl : rq.hop_limit with
    | none =>
      simp only [bind_ok, hsrc_eq, hdst_eq, lift, hBase, src32, dst32, finish, write4, hhl, Option.getD_none]
      rw [show s.host.config.hop_limit = c.hop_limit by rw [hcfg]]; rcases s.host.last4 with ⟨a, b⟩; rfl
    | some h =>
      simp only [bind_ok, hsrc_eq, hdst_eq, lift, hBase, src32, dst32, finish, write4, hhl, Option.getD_some]
      rcases s.host.last4 with ⟨a, b⟩; rfl
  by_cases hne_l : (s.host.last4.1 != dst32) = true
  · let bNew : Bool :=
      if s.host.redirect4_set then
        if s.host.icmp.len = 0#usize then
          if ((s.host.redirect4_src = src32) && (s.host.redirect4_dst = dst32)) &&
              (s.host.redirect4_tos = rq.tos) then true else false
        else true
      else false
    have hbNew_step :
        (if hBase.redirect4_set then do
          let b1 ← if hBase.icmp.len = 0#usize then
              if ((hBase.redirect4_src = src32) && (hBase.redirect4_dst = dst32)) &&
                  (hBase.redirect4_tos = rq.tos)
              then ok hBase.redirect4_set else ok false
            else ok hBase.redirect4_set
          ok (hBase.icmp, b1)
         else ok (hBase.icmp, hBase.redirect4_set)) = ok (s.host.icmp, bNew) := by
      dsimp only [bNew, hBase]
      cases hset : s.host.redirect4_set with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        by_cases hlen0 : s.host.icmp.len = 0#usize
        · simp only [hlen0, ↓reduceIte]; split_ifs <;> simp
        · simp [hlen0]
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨s16, hs16, _⟩ := ok_of_spec (show src32 >>> 16#i32 ⦃ r => r.val = src32.val / 2 ^ 16 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hredir_rel :
        (bNew = s.host.redirect4_set) ∨
        (s.host.redirect4_set = true ∧ bNew = false ∧ q.owed = [] ∧
          ¬ (s.host.redirect4_src = src32 ∧ s.host.redirect4_dst = dst32 ∧ s.host.redirect4_tos = rq.tos)) := by
      dsimp only [bNew]
      cases hset : s.host.redirect4_set with
      | false => exact Or.inl rfl
      | true =>
        simp only [↓reduceIte]
        by_cases hlen0 : s.host.icmp.len = 0#usize
        · simp only [hlen0, ↓reduceIte]
          by_cases hm : (((s.host.redirect4_src = src32) && (s.host.redirect4_dst = dst32)) &&
              (s.host.redirect4_tos = rq.tos)) = true
          · simp [hm]
          · right
            have hqz : q.owed = [] := List.eq_nil_of_length_eq_zero (by
              have := hinv.owed.frames_len; rw [hlen0] at this; exact this)
            exact ⟨trivial, by simp [hm], hqz, fun ⟨h1, h2, h3⟩ => hm (by simp [h1, h2, h3])⟩
        · simp [hlen0]
    let cond : Bool :=
      ((((s.host.v4_len = 1#usize) && (¬ bNew)) && (s.host.routes4_len = 0#usize)) &&
        (s24 != 0#u32)) && (s16 != 43518#u32)
    by_cases hcond : cond = true
    · have hcond' := hcond
      simp only [cond, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond'
      obtain ⟨⟨⟨⟨hv4_1, hbNew_f⟩, hr4_0⟩, hs24_ne⟩, _⟩ := hcond'
      have hbNew_eq : bNew = false := Bool.eq_false_iff.mpr (by simpa using hbNew_f)
      have hr4_empty : r4 = [] := hinv.routes4_empty_iff.mp hr4_0
      let hMid := { hBase with icmp := s.host.icmp, redirect4_set := bNew }
      obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop4_for_at_spec (ipMem R MB) hMid s4 hs4 hs4le hr4_0 src32 dst32 rq.tos eff)
      have hredir_mid : redirOf hMid = none := by simp [redirOf, hMid, hbNew_eq]
      rw [hredir_mid, show hMid.config = c from hcfg, show s4.val.take hMid.v4_len.val = e4 from hs4eq] at ho1v
      let host_new :=
        { hBase with last4 := (dst32, o1), icmp := s.host.icmp,
                     last4_until := core.num.U64.MAX, redirect4_set := bNew }
      have hcache_ok : Host.cache_hop4 (ipMem R MB) hBase src32 dst32 rq.tos = ok host_new := by
        unfold Host.cache_hop4; rw [hbNew_step, bind_ok]
        change (src32 >>> 24#i32 >>= fun i1 => src32 >>> 16#i32 >>= fun i2 =>
          if (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (i1 != 0#u32)) && (i2 != 43518#u32)) = true then
            Host.next_hop4_for_at (ipMem R MB) hMid src32 dst32 rq.tos hBase.now >>= fun o =>
              ok { hBase with last4 := (dst32, o), icmp := s.host.icmp,
                              last4_until := core.num.U64.MAX, redirect4_set := bNew }
          else
            ok { hBase with last4 := (0#u32, none), icmp := s.host.icmp,
                            last4_until := core.num.U64.MAX, redirect4_set := bNew }) = ok host_new
        rw [hs24, bind_tc_ok, hs16, bind_tc_ok]
        have hcond_eq : (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (s24 != 0#u32)) && (s16 != 43518#u32)) = true := by
          simpa [cond, hBase, Bool.not_eq_true'] using hcond
        rw [hcond_eq]; simp only [↓reduceIte]; rw [ho1, bind_tc_ok]
      have he4_len : e4.length = 1 := by
        rw [← hs4eq, List.length_take, hv4_1]
        have h1 : (1#usize : Usize).val = 1 := rfl
        have : 1 ≤ s4.val.length := by have := hs4le; rw [hv4_1, h1] at this; exact this
        rw [h1]; omega
      have hsrc_nz : src32.val / 2 ^ 24 ≠ 0 := fun e => hs24_ne (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
      have hsrc_held : e4.any (fun e => e.address == src32) = true := hsrc_ok.elim (fun h => absurd h.1 hsrc_nz) (·.2)
      refine ⟨sentHost host_new, ?_, heff_val,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        identification _ rfl, ?_, ⟨fun hne => absurd hr4_empty hne, hlast6_keep _ rfl rfl rfl⟩,
        (fun ht => by have : (sentHost host_new).redirect4_set = false := hbNew_eq; rw [this] at ht; cases ht), ?_⟩
      · rw [hstep0, hne_l]; simp only [↓reduceIte]; rw [hcache_ok, bind_ok]
        exact finish_eq host_new cache hfloor rfl rfl rfl
      · intro d' nh' heq'; injection heq' with hd' hnh'; subst hd'; rw [ho1v] at hnh'
        refine ⟨hbNew_eq, fun src' tos' _ hheld' => ?_⟩
        cases he4 : e4 with
        | nil => rw [he4] at he4_len; simp at he4_len
        | cons e0 rest =>
          have hrest : rest = [] := by rw [he4] at he4_len; simpa using he4_len
          subst hrest; rw [he4] at hsrc_held hheld' hnh'
          simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq, decide_eq_true_eq] at hsrc_held hheld'
          have hseq : src' = src32 := hheld'.symm.trans hsrc_held; subst hseq; simpa [hop4For] using hnh'
      · rcases hredir_rel with hsame | ⟨hset, hbf, hqz, hnm⟩
        · exact Or.inl (by simp [redirOf, sentHost, host_new, hBase, hsame])
        · exact Or.inr ⟨s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos, s.host.redirect4_gw,
            by simp [redirOf, hset], by simp [redirOf, sentHost, host_new, hbf], hqz, hnm⟩
    · let host_new :=
        { hBase with last4 := (0#u32, none), icmp := s.host.icmp,
                     last4_until := core.num.U64.MAX, redirect4_set := bNew }
      have hcache_ok : Host.cache_hop4 (ipMem R MB) hBase src32 dst32 rq.tos = ok host_new := by
        unfold Host.cache_hop4; rw [hbNew_step, bind_ok]
        change (src32 >>> 24#i32 >>= fun i1 => src32 >>> 16#i32 >>= fun i2 =>
          if (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (i1 != 0#u32)) && (i2 != 43518#u32)) = true then _ else ok host_new) = ok host_new
        rw [hs24, bind_tc_ok, hs16, bind_tc_ok]
        have hcond_f : (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (s24 != 0#u32)) && (s16 != 43518#u32)) = false := by
          have : cond = false := Bool.eq_false_iff.mpr hcond; simpa [cond, hBase, Bool.not_eq_true'] using this
        rw [hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨sentHost host_new, ?_, heff_val,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        identification _ rfl, (fun _ _ h => by cases h),
        ⟨fun _ => rfl, hlast6_keep _ rfl rfl rfl⟩, fun _ => rfl, ?_⟩
      · rw [hstep0, hne_l]; simp only [↓reduceIte]; rw [hcache_ok, bind_ok]
        exact finish_eq host_new cache hfloor rfl rfl rfl
      · rcases hredir_rel with hsame | ⟨hset, hbf, hqz, hnm⟩
        · exact Or.inl (by simp [redirOf, sentHost, host_new, hBase, hsame])
        · exact Or.inr ⟨s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos, s.host.redirect4_gw,
            by simp [redirOf, hset], by simp [redirOf, sentHost, host_new, hbf], hqz, hnm⟩
  · refine ⟨sentHost hBase, ?_, heff_val,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      identification _ rfl, hinv.last4,
      ⟨hinv.routeCache.last4_empty, hlast6_keep _ rfl rfl rfl⟩,
      hinv.last4Redir, Or.inl rfl⟩
    rw [hstep0, ite_eq_right_iff.mpr (fun h => absurd h hne_l), bind_ok]
    exact finish_eq hBase cache hfloor rfl rfl rfl

/-- Core IPv4 `Ip.wrap` step on `IpNativeRoutedInv` across `68..65535`, returning
the wrapped host, datagram, identification uniqueness, redirect status, and
parametric `IpNativeRoutedInv` rebuild for any `RoutedPathsInv` post-state. -/
theorem ipNativeRoutedInv_wrap4_core
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {entries : Slice PathMtu4}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (pmtuView : IpLayerPmtu.Pmtu4View (ipMem R MB) s.host entries)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (httl_nz : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes sa).val = 0 ∧
        (core.num.U32.from_be_bytes da).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes sa) = true))
    (hdst0 : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127)
    (hle_pay : rq.payload.val ≤ c.mtu.val - 20)
    (ready : IpEffect.Ready4 (ipMem R MB) s.host rq
      (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (now : U64) (out : Slice U8) (hout_val : out.length = 20 + rq.payload.val) :
    let src32 := core.num.U32.from_be_bytes sa
    let dst32 := core.num.U32.from_be_bytes da
    let eff := if callNow now > s.host.now then callNow now else s.host.now
    let floorHeld := IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
      dst32 eff s.host.config.path_mtu_expiry_ms.1
    ∃ host_new out' dg,
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      out'.length = out.length ∧ out'.val.drop 20 = out.val.drop 20 ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      host_new.now.val = eff.val ∧ host_new.icmp = s.host.icmp ∧
      Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq (wire (out.val.drop 20))) dg (floorHeld := floorHeld) ∧
      Ipv4Encodes dg (wire out'.val) ∧ dg.header.totalLength.toNat = out'.length ∧
      dg.header.tos.toNat = rq.tos.val ∧
      Ipv4IdentificationUnique (hostOf c e4 e6 g4 g6).mdl (q.sent4 ++ [(host_new.now.val, dg)]) ∧
      (redirOf host_new = redirOf s.host ∨
        (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf host_new = none ∧ q.owed = [] ∧
          ¬ (rs = src32 ∧ rd = dst32 ∧ rt = rq.tos))) ∧
      (∀ paths_fin, RoutedPathsInv c r4 (redirOf host_new) paths_fin → paths_fin.paths = q.paths.paths →
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new }
          { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] }) := by
  dsimp only
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  have hcfg := hinv.cfgEq
  obtain ⟨_, hmtu_hi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  obtain ⟨life, duration, bounded⟩ := identification_lifetime_spec (ipMem R MB) s.host
  let eff := if callNow now > s.host.now then callNow now else s.host.now
  let floorHeld := IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
    dst32 eff s.host.config.path_mtu_expiry_ms.1
  have heff_val : eff.val = max (Machines.callTime now) s.host.now.val := by
    simpa [eff, Machines.callTime] using ipEff_val now s.host.now
  have hlater : s.host.now.val ≤ eff.val := by omega
  have hsafe : eff.val < U64.max := by
    have := hinv.nowBelowMax; rw [heff_val]; unfold Machines.callTime; omega
  obtain ⟨identification, after, allocation⟩ := native_allocation4 s rq src32 dst32
    ready hinv.ident4Valid hinv.nowBelowMax eff hsafe hlater
    (select_df4 (ipMem R MB) { s.host with now := eff } rq entries pmtuView dst32)
    duration bounded (by rw [bounded, hcfg]; exact hinv.ident4Clock)
  rw [show s.host.config.reassembly_timeout_ms = c.reassembly_timeout_ms by rw [hcfg]] at allocation
  obtain ⟨out', dg, hwb⟩ := ipv4_built_of_write_ge_68 c e4 e6 g4 g6 hinv.cfgOk rq sa da out 0
    hsrc_eq hdst_eq (by omega) (by omega) httl_nz hsrc_ok hdst0 hdst_nlb floorHeld identification
  obtain ⟨host_new, hwrap, hnow_new, hcfg_n, hv4_n, hv4l_n, hv6_n, hv6l_n,
      hr4_n, hr4l_n, hr6_n, hr6l_n, hg4_n, hg4l_n, hg6_n, hg6l_n, _, _,
      hicmp_n, hpmax_n, hlim_n, hlim4_n, hpm6_n, hpme_n, hhp4_n, hhp6_n, hlm6_n, hpm4_n,
      hidw_n, hsix_n, hacq_n, hid_sel, hl4_n, hcache_n, hl4r_n, hredir_n⟩ :=
    ipNativeRoutedInv_wrap4_exact hinv entries pmtuView floorHeld rfl hsrc_eq hdst_eq
      hsrc_ok identification after allocation hwb.write_eq
  have hnow_eff : host_new.now.val = eff.val := by rw [hnow_new, heff_val]
  obtain ⟨hvalid', hsaved'⟩ := native_wrapped4_history
    (tuple := ⟨src32, dst32, rq.protocol⟩) (df := (sendOf rq []).df4 floorHeld) (id := identification)
    hinv.ident4Valid hinv.sent4Ids rfl (by omega) hwb.atomic hwb.key_eq hwb.identification_eq hid_sel
  refine ⟨host_new, out', dg, hwrap, hwb.length_eq, hwb.drop_eq, hnow_new, hnow_eff,
    hicmp_n, hwb.built, hwb.encodes, by rw [hwb.total_length, hwb.length_eq],
    hwb.tos_eq, hsaved'.unique, hredir_n, fun paths_fin hpaths_fin hpmtu_paths_eq => ?_⟩
  exact {
    memLaws := hinv.memLaws, cfgEq := hcfg_n.trans hcfg, cfgOk := hinv.cfgOk
    pmax := {
      payload4 := by show host_new.payload_max.1.val = _; rw [hpmax_n]; exact hinv.pmax.payload4
      payload6 := by show host_new.payload_max.2.val = _; rw [hpmax_n]; exact hinv.pmax.payload6
      mtu6_eq := by
        show (({ q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] } : Whole.State).cfg6
          (hostOf c e4 e6 g4 g6)).mtu6 = IpLayerPmtu.hostMtu6 host_new
        simp only [IpLayerPmtu.hostMtu6, hlm6_n, hcfg_n]; exact hinv.pmax.mtu6_eq
      mtu6_floor := hinv.pmax.mtu6_floor, mtu6_le := hinv.pmax.mtu6_le }
    addr4 := by rw [hv4_n, hv4l_n]; exact hinv.addr4
    addr6 := by rw [hv6_n, hv6l_n]; exact hinv.addr6
    groups4Len := by show host_new.groups4_len.val ≤ 8; rw [hg4l_n]; exact hinv.groups4Len
    groups4Take := by show host_new.groups4.val.take host_new.groups4_len.val = g4; rw [hg4_n, hg4l_n]; exact hinv.groups4Take
    groups6Len := by show host_new.groups6_len.val ≤ 8; rw [hg6l_n]; exact hinv.groups6Len
    groups6Take := by show host_new.groups6.val.take host_new.groups6_len.val = g6; rw [hg6_n, hg6l_n]; exact hinv.groups6Take
    last4 := hl4_n, last4Redir := hl4r_n
    redirRouter := fun hset => by
      have hset' : host_new.redirect4_set = true := hset
      have hR : redirOf host_new = some (host_new.redirect4_src, host_new.redirect4_dst,
          host_new.redirect4_tos, host_new.redirect4_gw) := by simp [redirOf, hset']
      rcases hredir_n with hsame | ⟨_, _, _, _, _, hnone, _, _⟩
      · rw [hsame] at hR
        have hset0 : s.host.redirect4_set = true := by cases h1 : s.host.redirect4_set <;> simp [redirOf, h1] at hR ⊢
        have hgw_eq : host_new.redirect4_gw = s.host.redirect4_gw := by
          simp only [redirOf, hset0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hR; exact hR.2.2.2.symm
        rw [hgw_eq]; exact hinv.redirRouter hset0
      · rw [hnone] at hR; cases hR
    routeCache := hcache_n, reasm := hinv.reasm
    owed := by show Owes (ipMem R MB) host_new.icmp q.owed; rw [hicmp_n]; exact hinv.owed
    icmpCountHalf := by show host_new.icmp.count.val + host_new.icmp.count.val ≤ Usize.max; rw [hicmp_n]; exact hinv.icmpCountHalf
    icmpSizeMtu := by show c.mtu.val ≤ host_new.icmp.size.val; rw [hicmp_n]; exact hinv.icmpSizeMtu
    icmpSizeMax := by show host_new.icmp.size.val ≤ 65535; rw [hicmp_n]; exact hinv.icmpSizeMax
    owedWire := hinv.owedWire
    limit := by show LimitInv host_new.limit q.errors6; rw [hlim_n]; exact hinv.limit
    limit4 := by show host_new.limit4.tokens.val ≤ 10; rw [hlim4_n]; exact hinv.limit4
    limitLeNow := by show host_new.limit.last.val ≤ host_new.now.val; rw [hlim_n, hnow_eff]; exact hinv.limitLeNow.trans hlater
    nowBelowMax := by show host_new.now.val < U64.max; rw [hnow_eff]; exact hsafe
    paths := hpaths_fin, ident4Valid := hvalid'
    ident4Clock := by
      have htimed := hinv.ident4Clock.advance (by show s.host.now.val ≤ host_new.now.val; rw [hnow_eff]; exact hlater)
      rcases hid_sel with ⟨_, hsame⟩ | ⟨life', _, hmdl, hissue⟩
      · rw [hsame]; exact htimed
      · change life'.val = (hostOf c e4 e6 g4 g6).mdl at hmdl; rw [← hmdl] at htimed ⊢; exact hissue.tableAt htimed
    ident4Deadline := by
      show host_new.ident4_wake.val ≤ host_new.now.val + (hostOf c e4 e6 g4 g6).mdl
      rw [hidw_n, hnow_eff]; exact hinv.ident4Deadline.trans (Nat.add_le_add_right hlater _)
    sent4Ids := hsaved', heldNone := hinv.heldNone, anyIpOff := hinv.anyIpOff
    routes4Len := by show host_new.routes4_len.val ≤ 8; rw [hr4l_n]; exact hinv.routes4Len
    routes4Take := by show liveRoutes4 { s with host := host_new } = r4; simp only [liveRoutes4, hr4_n, hr4l_n]; exact hinv.routes4Take
    routes6Len := by show host_new.routes6_len.val ≤ 8; rw [hr6l_n]; exact hinv.routes6Len
    routes6Take := by show liveRoutes6 { s with host := host_new } = r6; simp only [liveRoutes6, hr6_n, hr6l_n]; exact hinv.routes6Take
    expiry6Min := hinv.expiry6Min, expiry4Min := hinv.expiry4Min
    agedLe := by show q.aged ≤ host_new.now.val; rw [hnow_eff]; exact hinv.agedLe.trans hlater
    slotsFrozen := hinv.slotsFrozen
    ringFrozen := by show q.ring = host_new.icmp.count.val; rw [hicmp_n]; exact hinv.ringFrozen
    dataRoom := hinv.dataRoom, reassemblyData4 := hinv.reassemblyData4
    sound := hinv.sound, v4Live := hinv.v4Live
    pmtu := by
      show Pmtu6Related (ipMem R MB) host_new q.pmtu6Slots c.mtu.val q.aged paths_fin.paths
      rw [hpmtu_paths_eq]
      simpa only [Pmtu6Related, IpLayerPmtu.Pmtu6View, hpm6_n, hpme_n, hhp6_n, hcfg_n] using hinv.pmtu
    pmtu4 := by
      show Pmtu4Related (ipMem R MB) host_new q.aged q.pmtu4
      simpa only [Pmtu4Related, IpLayerPmtu.Pmtu4View, hpm4_n, hpme_n, hhp4_n, hcfg_n] using hinv.pmtu4
    acquiring4 := by show q.acquiring4 = _; rw [hacq_n]; exact hinv.acquiring4
    sixLen := by show host_new.six.len.val ≤ 8; rw [hsix_n]; exact hinv.sixLen
    six := by show SixRel host_new.six e6 c.gateway6 q.six; rw [hsix_n]; exact hinv.six
    sixValid := by rw [hsix_n]; exact hinv.sixValid, holdNone := hinv.holdNone }

/-! ## Section 3: Routed IPv4 static-route send replay & `IpNativeStaticRoutes6Clean` -/

/-- `persistentPathsAfterWrap4` preserves `IpNativeStaticRoutes6Clean`. -/
theorem persistentPathsAfterWrap4_clean6 {r6 : List routes.Route6} {st : HostPaths}
    {redirBefore redirAfter : Option (U32 × U32 × U8 × U32)}
    (hClean : IpNativeStaticRoutes6Clean r6 st) :
    IpNativeStaticRoutes6Clean r6 (persistentPathsAfterWrap4 st redirBefore redirAfter) := by
  cases redirBefore <;> cases redirAfter
  · exact hClean
  · exact hClean
  · exact hClean.of_subset_routes fun e hm => Or.inl (List.mem_filter.mp hm).1
  · exact hClean

/-- Unified provisional IPv4 send replay on `RoutedPathsInv` across both the
unchanged-Redirect and cleared-Redirect branches. -/
theorem staticRouteSendReplay_send4_of_redirect_branch_routed
    {c : Config} {r4 : List routes.Route4} {cfg : HostConfig}
    {q : Whole.State} {redirBefore redirAfter : Option (U32 × U32 × U8 × U32)}
    {now clock : Nat} {req : Send} {hop : List UInt8} {datagram : Ipv4Datagram}
    {wire : List Ipv4Datagram} {frames : List StackBoundary.Frame} {keep : Nat → Bool}
    (valid : RoutedPathsInv c r4 redirBefore q.paths)
    (branch : redirAfter = redirBefore ∨
      ∃ rs rd rt rg, redirBefore = some (rs, rd, rt, rg) ∧ redirAfter = none)
    (mayForget : ∀ i, keep i = false → (q.pmtu4.entry i).isSome = true →
      Ipv4PmtuIncreaseAllowed now (q.pmtu4.tooBigAt i) none)
    (built : Ipv4Built cfg clock req datagram
      (floorHeld := (q.pmtu4.keep keep).floorHeld (addr4 req.destination)))
    (receiverFits : cfg.discover4 = true → datagram.header.totalLength.toNat ≤ req.receiverLimit.getD 576)
    (wireFacts : let mtu := Whole.sendLimit4 cfg q.paths q.pmtu4 req
      (datagram.header.totalLength.toNat ≤ mtu ∧ wire = [datagram]) ∨
      (cfg.discover4 = true ∧ datagram.header.df = true ∧ mtu < datagram.header.totalLength.toNat ∧
        datagram.header.totalLength.toNat ≤ cfg.mtu4 ∧ IncreaseAllowed cfg q.paths now (sendKey req) ∧
        wire = [datagram]) ∨
      (mtu < datagram.header.totalLength.toNat ∧ Ipv4Fragmentation mtu datagram wire))
    (first : FirstHop cfg (staticRoutePathView q.paths redirBefore false) (sendKey req) hop)
    (hands : HandsLink4 cfg (.sent hop wire) frames)
    (unique : Ipv4IdentificationUnique cfg.mdl (q.sent4 ++ wire.head?.toList.map (now, ·))) :
    let ev := Whole.Ev.send4 now clock req (.sent hop wire) frames .sent
    let after := { q with
      paths := persistentPathsAfterWrap4 q.paths redirBefore redirAfter
      sent4 := q.sent4 ++ wire.head?.toList.map (now, ·) }
    RoutedPathsInv c r4 redirAfter after.paths ∧
      ((redirAfter = redirBefore ∧ after.paths = q.paths ∧
          StaticRouteSendReplay cfg q redirBefore false ev after) ∨
        (∃ rs rd rt rg, redirBefore = some (rs, rd, rt, rg) ∧ redirAfter = none ∧
          after.paths = redirectEvictedPaths q.paths rs rd rt ∧
          StaticRouteSendReplayEvict cfg q rs rd rt rg ev after)) := by
  dsimp only
  let view := staticRoutePathView q.paths redirBefore false
  let key := sendKey req
  let transientPaths : HostPaths := { view with routes := ⟨key, hop⟩ :: view.routes }
  let transient : Whole.State := { q with paths := transientPaths, sent4 := q.sent4 ++ wire.head?.toList.map (now, ·) }
  have cache : CacheAfterSend cfg view key hop transientPaths :=
    ⟨rfl, rfl, rfl, fun _ m => (List.mem_cons.mp m).symm, fun _ => by simp [transientPaths, HostPaths.route]⟩
  have replay : Whole.Step cfg ipChoices { q with paths := view }
      (.send4 now clock req (.sent hop wire) frames .sent) transient :=
    Whole.StepSend4Facts.step (paths := transientPaths)
      ⟨(by intro impossible; cases impossible),
       ⟨keep, mayForget, datagram, ⟨built, first, cache, receiverFits⟩, wireFacts⟩,
       hands, rfl, (by cases wire <;> exact unique), (by cases wire <;> rfl)⟩
  rcases branch with rfl | ⟨rs, rd, rt, rg, rfl, rfl⟩
  · have hsame := persistentPathsAfterWrap4_same q.paths redirAfter
    refine ⟨hsame.symm ▸ valid, Or.inl ⟨rfl, hsame, transient, replay, ?_⟩⟩
    simp [transient, transientPaths, view, staticRoutePathView, hsame]
  · refine ⟨redirectEvictedPaths_routedPathsInv valid,
      Or.inr ⟨rs, rd, rt, rg, rfl, rfl, rfl, transient, replay, ?_⟩⟩
    simp [transient, transientPaths, view, staticRoutePathView, persistentPathsAfterWrap4, redirectEvictedPaths]

/-- Direct parametric `IpNativeRoutedInv` rebuild across both the
unchanged-Redirect and cleared-Redirect outcomes of `ipNativeRoutedInv_wrap4_core`. -/
theorem ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {host_new : StackHost R MB}
    {dg : Ipv4Datagram} {src32 dst32 : U32} {tos : U8}
    (hPaths : RoutedPathsInv c r4 (redirOf s.host) q.paths)
    (hredir : redirOf host_new = redirOf s.host ∨
      ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
        redirOf host_new = none ∧ q.owed = [] ∧ ¬ (rs = src32 ∧ rd = dst32 ∧ rt = tos))
    (hmkInv : ∀ paths_fin, RoutedPathsInv c r4 (redirOf host_new) paths_fin →
      paths_fin.paths = q.paths.paths →
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new }
        { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] }) :
    let paths_fin := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new)
    RoutedPathsInv c r4 (redirOf host_new) paths_fin ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host_new }
        { q with paths := paths_fin, sent4 := q.sent4 ++ [(host_new.now.val, dg)] } ∧
      ((redirOf host_new = redirOf s.host ∧ paths_fin = q.paths) ∨
        (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
          redirOf host_new = none ∧ q.owed = [] ∧ ¬ (rs = src32 ∧ rd = dst32 ∧ rt = tos) ∧
          paths_fin = redirectEvictedPaths q.paths rs rd rt ∧
          paths_fin.route (redirectPathKey rs rd rt) = none ∧
          paths_fin.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, tos.val⟩ =
            q.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, tos.val⟩)) := by
  dsimp only
  set paths_fin := persistentPathsAfterWrap4 q.paths (redirOf s.host) (redirOf host_new)
  have hpmtu : paths_fin.paths = q.paths.paths := persistentPathsAfterWrap4_paths _ _ _
  rcases hredir with hsame | ⟨rs, rd, rt, rg, hwas, hnow, howed, hne⟩
  · have hpf : paths_fin = q.paths := by simp only [paths_fin, hsame, persistentPathsAfterWrap4_same]
    have hinvP : RoutedPathsInv c r4 (redirOf host_new) paths_fin := by rw [hsame, hpf]; exact hPaths
    exact ⟨hinvP, hmkInv paths_fin hinvP hpmtu, Or.inl ⟨hsame, hpf⟩⟩
  · have hpf : paths_fin = redirectEvictedPaths q.paths rs rd rt := by
      simp only [paths_fin, hwas, hnow, persistentPathsAfterWrap4_cleared]
    have hinvP : RoutedPathsInv c r4 (redirOf host_new) paths_fin := by
      rw [hnow, hpf]; exact redirectEvictedPaths_routedPathsInv (hwas ▸ hPaths)
    exact ⟨hinvP, hmkInv paths_fin hinvP hpmtu,
      Or.inr ⟨rs, rd, rt, rg, hwas, hnow, howed, hne, hpf,
        by rw [hpf]; exact redirectEvictedPaths_lookup_evicted q.paths rs rd rt,
        by rw [hpf]; exact redirectEvictedPaths_lookup_distinct_v4 hne⟩⟩

end RoutedLiftWrap4

#print axioms ipNativeRoutedInv_wrap4_exact
#print axioms ipNativeRoutedInv_wrap4_core
#print axioms persistentPathsAfterWrap4_clean6
#print axioms staticRouteSendReplay_send4_of_redirect_branch_routed
#print axioms ipNativeRoutedInv_wrap4_rebuild_of_redirect_branch

end StackGlue.Poll

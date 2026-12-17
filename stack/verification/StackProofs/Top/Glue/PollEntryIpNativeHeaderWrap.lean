import StackProofs.Top.Glue.PollEntryIpNativeHeaderPost

/-! Exact native IPv4 and IPv6 `Ip.wrap` writebacks on `IpNativeEvolvedInv`
across the entire `68..65535` device MTU range with arbitrary live static routes
`r4`/`r6`, preserving `IpConfiguredRouteCache` and refreshing `last6`/`last6_until`
with `Last6Fresh r6` via `Host.set_now` at `callNow now`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderWraps

variable {R MB : Usize}

/-- Exact native IPv4 `Ip.wrap` writeback on `IpNativeEvolvedInv` across the
full `68..65535` link MTU range with arbitrary live static routes `r4`/`r6`
and arbitrary call time `now : U64`. -/
theorem ipNativeEvolvedInv_wrap4_exact {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {now : U64} {out out' : Slice U8}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View (ipMem R MB) s.host entries)
    (floorHeld : Bool)
    (hfloor : floorHeld = IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
      (core.num.U32.from_be_bytes da) (if callNow now > s.host.now then callNow now else s.host.now)
      s.host.config.path_mtu_expiry_ms.1)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (hsrc_ok : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (id : U16) (after : id4.Identifications)
    (hAllocation :
      let eff := if callNow now > s.host.now then callNow now else s.host.now
      let tuple : id4.Tuple := ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
      if (sendOf rq []).df4 floorHeld then id = 0#u16 ∧ after = s.host.ident4
      else ∃ (lifetime held : U64) (issued : Nat),
        Host.identification_lifetime (ipMem R MB) s.host = ok lifetime ∧
        held.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        id4.Identifications.take s.host.ident4 tuple eff lifetime = ok (some id, after) ∧
        IpLayerId4.Issue s.host.ident4 after tuple eff held id issued times.longestHold)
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
      host_new.acquiring4 = s.host.acquiring4 ∧ host_new.address_limits = s.host.address_limits ∧
      ((sendOf rq []).df4 floorHeld = true ∧ host_new.ident4 = s.host.ident4 ∨
        ∃ (held : U64) (issued : Nat),
          held.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
          IpLayerId4.Issue s.host.ident4 host_new.ident4
            ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
            host_new.now held id issued times.longestHold) ∧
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
  have hcfg := hinv.stored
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
  let sentHost (host : Host (IpArena R MB) (Std.Array Cidr4 4#usize)
      (Std.Array Cidr6 4#usize) (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)) :=
    { host with ident4 := after }
  have finish_eq (host : _) (view : IpLayerPmtu.Pmtu4View (ipMem R MB) host entries)
      (hhostFloor : floorHeld = IpLayerPmtu.floorHeld4 entries host.path_mtu_entries.1.val
        dst32 host.now host.config.path_mtu_expiry_ms.1)
      (hConfig : host.config = s.host.config) (hNow : host.now = eff)
      (hTable : host.ident4 = s.host.ident4) :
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
      obtain ⟨lifetime, _, _, lifetimeCall, _, take, _⟩ := allocation
      have lifeSame : Host.identification_lifetime (ipMem R MB) host = ok lifetime := by
        unfold Host.identification_lifetime at lifetimeCall ⊢; rwa [hConfig]
      have takeThis : id4.Identifications.take host.ident4 tuple host.now lifetime =
          ok (some id, after) := by rwa [hTable, hNow]
      simp only [mode, Bool.false_eq_true, ↓reduceIte, lifeSame, bind_tc_ok, takeThis]
      change write4 (sentHost host) false id = _; unfold write4
      have write := hw; rw [mode] at write; rw [write, bind_tc_ok]
  have identification (host : _) (hNow : host.now = eff) :
      (df = true ∧ (sentHost host).ident4 = s.host.ident4) ∨
      ∃ (held : U64) (issued : Nat),
        held.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        IpLayerId4.Issue s.host.ident4 (sentHost host).ident4 tuple host.now held id issued times.longestHold := by
    by_cases atomic : df = true
    · have allocation := hAllocation; simp only [df] at atomic; simp only [atomic, ↓reduceIte] at allocation
      exact .inl ⟨atomic, allocation.2⟩
    · have mode : (sendOf rq []).df4 floorHeld = false := Bool.eq_false_iff.mpr atomic
      have allocation := hAllocation; simp only [mode, Bool.false_eq_true, ↓reduceIte] at allocation
      obtain ⟨_, held, count, _, heldVal, _, issue⟩ := allocation
      exact .inr ⟨held, count, heldVal, by rwa [hNow]⟩
  have hlast6_keep (host : Host (IpArena R MB) (Std.Array Cidr4 4#usize)
      (Std.Array Cidr6 4#usize) (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
      (hNow : host.now = eff) (hL6 : host.last6 = s.host.last6)
      (hU6 : host.last6_until = s.host.last6_until) :
      ∀ src dst nh, host.last6 = (src, dst, some nh) →
        e6.any (fun e => decide (e.address = src)) = true ∧
        ∃ t₀ : U64, t₀.val ≤ host.now.val ∧
          hop6Of ((selectRoute6 r6 dst t₀).getD c.gateway6) e6 dst = some nh ∧
          (r6 ≠ [] → t₀.val < host.last6_until.val ∧
            ∀ r ∈ r6, t₀.val < r.expires_at.val → host.last6_until.val ≤ r.expires_at.val) := by
    intro src dst nh heq; rw [hL6] at heq
    obtain ⟨hHeld, t₀, ht₀, hhop, hlim⟩ := hinv.routeCache.last6_valid src dst nh heq
    exact ⟨hHeld, t₀, by rw [hNow]; exact ht₀.trans heff_ge, hhop, fun hne => by
      rw [hU6]; exact hlim hne⟩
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
      have hsrc_nz : src32.val / 2 ^ 24 ≠ 0 := fun e => hs24_ne (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
      have hsrc_held : e4.any (fun e => e.address == src32) = true :=
        hsrc_ok.elim (fun h => absurd h.1 hsrc_nz)
          fun h => h.2.resolve_right (by rw [hr4_empty, takenSender4_nil]; simp)
      obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop4_for_at_spec (ipMem R MB) hMid s4 hs4 hs4le hr4_0 src32 dst32 rq.tos eff
          (own_source4_of_any (host := hMid) ⟨s4, hs4, hs4le, hs4eq⟩ hsrc_held))
      have hredir_mid : redirOf hMid = none := by simp [redirOf, hMid, hbNew_eq]
      rw [hredir_mid, show hMid.config = { c with reassembly_timeout_ms := times.stored } from hcfg,
        show s4.val.take hMid.v4_len.val = e4 from hs4eq] at ho1v
      change o1 = hop4For c e4 none src32 dst32 rq.tos at ho1v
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
      refine ⟨sentHost host_new, ?_, heff_val,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        identification _ rfl, ?_, ⟨fun hne => absurd hr4_empty hne, hlast6_keep _ rfl rfl rfl⟩,
        (fun ht => by
          have : (sentHost host_new).redirect4_set = false := hbNew_eq
          rw [this] at ht; cases ht), ?_⟩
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
          have hseq : src' = src32 := hheld'.symm.trans hsrc_held; subst hseq
          simpa [hop4For] using hnh'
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
          have : cond = false := Bool.eq_false_iff.mpr hcond
          simpa [cond, hBase, Bool.not_eq_true'] using this
        rw [hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨sentHost host_new, ?_, heff_val,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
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
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      identification _ rfl, hinv.last4,
      ⟨hinv.routeCache.last4_empty, hlast6_keep _ rfl rfl rfl⟩,
      hinv.last4Redir, Or.inl rfl⟩
    rw [hstep0, ite_eq_right_iff.mpr (fun h => absurd h hne_l), bind_ok]
    exact finish_eq hBase cache hfloor rfl rfl rfl

/-- Exact native IPv6 `Ip.wrap` writeback on `IpNativeEvolvedInv` across the
full `68..65535` link MTU range with arbitrary live static routes `r4`/`r6`,
under `r6 ≠ [] → s.host.now.val ≤ callTime now`. Preserves `IpNativeEvolvedInv`
and refreshes `last6`/`last6_until` with `Last6Fresh r6`, retaining the IPv4 Redirect. -/
theorem ipNativeEvolvedInv_wrap6_exact_with_redirect {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 16#usize} {now : U64} {out out' : Slice U8}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hMono6 : r6 ≠ [] → s.host.now.val ≤ Machines.callTime now)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da)
    (hw : fictionet_proto_ip.ipv6.write out
        { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
          hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
          destination := core.num.U128.from_be_bytes da } = ok (true, out')) :
    ∃ host_new,
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      host_new.icmp = s.host.icmp ∧
      redirOf host_new = redirOf s.host ∧
      Last6Fresh r6 { s with host := host_new } ∧
      IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_new } q := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hcfg := hinv.stored
  set src128 := core.num.U128.from_be_bytes sa
  set dst128 := core.num.U128.from_be_bytes da
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_val : eff.val = max (Machines.callTime now) s.host.now.val := by
    simpa [eff, Machines.callTime] using ipEff_val now s.host.now
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_lt : eff.val < U64.max := by
    have := hinv.nowBelowMax; rw [heff_val]; unfold Machines.callTime; omega
  let hBase := { s.host with config := s.host.config, now := eff }
  have hinvBase : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := hBase } q :=
    hinv.with_now heff_ge heff_lt
  have hwrap_step : (ipLayer R MB).wrap s now rq out = (do
      let host1 ← if (s.host.routes6_len != 0#usize) = true then
          Host.set_now (ipMem R MB) hBase (callNow now) else ok hBase
      let (host2, out1) ← wrap6 (ipMem R MB) host1 rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out
      ok ({ s with host := host2 }, out1)) := by
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      (ipMem R MB) s now rq out = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    rw [call_time_eq, bind_ok, heff_ok, bind_ok]
    cases hhl : rq.hop_limit with
    | none =>
      simp only [bind_ok, hsrc_eq, hdst_eq, Option.getD_none, hBase]
      rw [show s.host.config.hop_limit = c.hop_limit by rw [hcfg]]; rfl
    | some h =>
      simp only [bind_ok, hsrc_eq, hdst_eq, Option.getD_some, hBase]; rfl
  by_cases hr6 : r6 = []
  · subst hr6
    have hr6z : s.host.routes6_len = 0#usize := hinv.routes6_empty_iff.mpr rfl
    have hne6 : (s.host.routes6_len != 0#usize) = false := by rw [hr6z]; rfl
    have hr6_0 : ¬ (s.host.routes6_len > 0#usize) := by rw [hr6z]; scalar_tac
    obtain ⟨last6_new, hlast6_step, hlast6_inv⟩ :
        ∃ l6 : U128 × U128 × Option U128,
          (if ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true then
            Host.next_hop6_v6 (ipMem R MB) hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
           else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) =
            ok (l6.1, l6.2.1, l6.2.2, hBase.last6_until) ∧
          ∀ src' dst' nh', l6 = (src', dst', some nh') →
            e6.any (fun e => decide (e.address = src')) = true ∧ hop6Of c.gateway6 e6 dst' = some nh' := by
      by_cases hne_l : ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true
      · obtain ⟨o1, ho1, ho1v⟩ :=
          ok_of_spec (next_hop6_v6_spec (ipMem R MB) hBase s6 hs6 hs6le hr6z src128 dst128)
        rw [show hBase.config.gateway6 = c.gateway6 from by have set := congrArg (fun x => x.gateway6) hcfg; exact set, show s6.val.take hBase.v6_len.val = e6 from hs6eq] at ho1v
        refine ⟨(src128, dst128, o1), by simp [hne_l, ho1], fun src' dst' nh' heq' => ?_⟩
        injection heq' with hs' hrest'; injection hrest' with hd' hnh'
        subst hs'; subst hd'; rw [ho1v] at hnh'
        by_cases hheld' : e6.any (fun e => decide (e.address = src128)) = true
        · rw [hheld'] at hnh'; exact ⟨hheld', by simpa using hnh'⟩
        · have hhf : e6.any (fun e => decide (e.address = src128)) = false := Bool.eq_false_iff.mpr hheld'
          rw [hhf] at hnh'; simp at hnh'
      · refine ⟨hBase.last6, by simp [hne_l], fun src' dst' nh' heq' => ?_⟩
        obtain ⟨hHeld, t₀, _, hhop, _⟩ := hinv.routeCache.last6_valid src' dst' nh' heq'
        rw [selectRoute6_nil] at hhop
        exact ⟨hHeld, hhop⟩
    have hwrap6 : wrap6 (ipMem R MB) hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
        ok ({ hBase with last6 := last6_new }, out') := by
      have hw6_step : wrap6 (ipMem R MB) hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
          ((if ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true then
              Host.next_hop6_v6 (ipMem R MB) hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
            else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) >>=
            fun (i2, i3, o1, i4) =>
              fictionet_proto_ip.ipv6.write out
                { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
                  hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
              fun (_, out1) => ok ({ hBase with last6 := (i2, i3, o1), last6_until := i4 }, out1)) := by
        unfold wrap6
        have hr6_0' : ¬ (hBase.routes6_len > 0#usize) := hr6_0
        have hne6' : (hBase.routes6_len != 0#usize) = false := hne6
        simp only [lift, bind_ok, hr6_0', hne6', Bool.false_eq_true, ↓reduceIte]
        rcases hBase.last6 with ⟨a, b, c0⟩
        change ((if (a != src128) = true then
            Host.next_hop6_v6 (ipMem R MB) hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
          else if (b != dst128) = true then
            Host.next_hop6_v6 (ipMem R MB) hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
          else ok (a, b, c0, hBase.last6_until)) >>=
          fun (i2, i3, o1, i4) =>
            fictionet_proto_ip.ipv6.write out
              { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
                hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
            fun (_, out1) => ok ({ hBase with last6 := (i2, i3, o1), last6_until := i4 }, out1)) = _
        by_cases h1 : (a != src128) = true
        · simp only [h1, Bool.true_or, ↓reduceIte]
        · have h1f : (a != src128) = false := Bool.eq_false_iff.mpr h1
          by_cases h2 : (b != dst128) = true
          · simp only [h1f, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          · have h2f : (b != dst128) = false := Bool.eq_false_iff.mpr h2
            simp only [h1f, h2f, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [hw6_step, hlast6_step, bind_tc_ok]
      rcases last6_new with ⟨a, b, c0⟩
      change (fictionet_proto_ip.ipv6.write out
          { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
            hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
        fun (_, out1) => ok ({ hBase with last6 := (a, b, c0), last6_until := hBase.last6_until }, out1)) = _
      rw [hw, bind_tc_ok]
    refine ⟨{ hBase with last6 := last6_new }, ?_, heff_val, rfl, rfl, fun hne => absurd rfl hne,
      { hinvBase with
        pmax := hinvBase.pmax.frame rfl rfl rfl
        routeCache := {
          last4_empty := hinvBase.routeCache.last4_empty
          last6_valid := fun src' dst' nh' heq' =>
            ⟨(hlast6_inv src' dst' nh' heq').1, eff, le_rfl,
             by simpa [selectRoute6_nil] using (hlast6_inv src' dst' nh' heq').2,
             fun hne => absurd rfl hne⟩ } }⟩
    rw [hwrap_step, hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hwrap6]; rfl
  · have hmono := hMono6 hr6
    have hr6_ne : s.host.routes6_len ≠ 0#usize := fun hz => hr6 (hinv.routes6_empty_iff.mp hz)
    have hr6_gt : s.host.routes6_len > 0#usize := by
      have : s.host.routes6_len.val ≠ 0 := fun hz => hr6_ne (UScalar.eq_of_val_eq hz)
      scalar_tac
    have hne6 : (s.host.routes6_len != 0#usize) = true := by simp [hr6_ne]
    have heff_eq_call : eff = callNow now := by
      have hnow1_val : (callNow now).val = Machines.callTime now := callNow_val now
      exact UScalar.eq_of_val_eq (by rw [heff_val, hnow1_val]; exact Nat.max_eq_left hmono)
    have hbase_mono : hBase.now.val ≤ Machines.callTime now := by
      show eff.val ≤ Machines.callTime now; rw [heff_eq_call, callNow_val]; exact le_rfl
    obtain ⟨host1, hset1, _, hnow1_val, hfresh1, hinv1⟩ :=
      hinvBase.set_now_monotone now hbase_mono
    have hroutes6_gt1 : host1.routes6_len > 0#usize := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1; exact hr6_gt
    have hs6_1 : (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host1.v6 = ok s6 := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1; exact hs6
    have hs6le_1 : host1.v6_len.val ≤ s6.length := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1; exact hs6le
    have hs6eq_1 : s6.val.take host1.v6_len.val = e6 := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1; exact hs6eq
    have hr6take_1 : host1.routes6.to_slice.val.take host1.routes6_len.val = r6 := by
      rw [set_now_route_cache_eq] at hset1; cases Library.ok_inj hset1
      simpa only [Array.val_to_slice, liveRoutes6] using hinv.routes6Take
    have hcfg1 : host1.config.gateway6 = c.gateway6 := by
      have set := congrArg (fun x => x.gateway6) hinv1.stored; exact set
    let hop : Option U128 :=
      if e6.any (fun e => decide (e.address = src128)) then
        hop6Of ((selectRoute6 r6 dst128 host1.now).getD c.gateway6) e6 dst128
      else none
    have hV6Det : Host.next_hop6_v6 (ipMem R MB) host1 src128 dst128 = ok hop := by
      unfold Host.next_hop6_v6 Host.next_hop6
      obtain ⟨held, hHeldRun, hHeldVal⟩ :=
        ok_of_spec (holds6_spec (ipMem R MB) host1 s6 hs6_1 hs6le_1 src128)
      rw [hs6eq_1] at hHeldVal
      rw [hHeldRun, bind_ok, hHeldVal]
      cases hEqHeld : e6.any (fun e => decide (e.address = src128)) with
      | false => simp only [hop, hEqHeld, Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [hop, hEqHeld, ↓reduceIte]
        have hAtExact := next_hop6_at_static_exact (ipMem R MB) host1 s6 host1.routes6.to_slice
          hs6_1 hs6le_1 rfl dst128 host1.now
        rw [hr6take_1, hs6eq_1, hcfg1] at hAtExact
        rw [hAtExact, bind_ok]
        cases hHop : hop6Of ((selectRoute6 r6 dst128 host1.now).getD c.gateway6) e6 dst128 with
        | none => simp only [Option.map_none]
        | some gw =>
          simp only [Option.map_some, lift, bind_ok, ok.injEq, Option.some.injEq]
          apply UScalar.eq_of_val_eq
          rw [u128_from_be_bytes_val, u128_to_be_bytes_wire, beNat_natBytes]
          have hlt : gw.val < 256 ^ 16 := by have := u128_lt gw; norm_num at *; omega
          exact Nat.mod_eq_of_lt hlt
    obtain ⟨deadline, hexp, hsafe, hwit⟩ :=
      earliest_expiry6_readback host1.routes6.to_slice host1.routes6_len host1.now
    have hwrap6 : wrap6 (ipMem R MB) host1 rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
        ok ({ host1 with
              last6 := if refreshStaticRoute6 host1 src128 dst128 then (src128, dst128, hop) else host1.last6
              last6_until := if refreshStaticRoute6 host1 src128 dst128 then deadline else host1.last6_until },
            out') := by
      have used : host1.routes6_len ≠ 0#usize := ne_of_gt hroutes6_gt1
      generalize hcache : host1.last6 = cached
      rcases cached with ⟨cachedSrc, cachedDst, cachedHop⟩
      unfold wrap6 refreshStaticRoute6
      simp only [lift, bind_ok, hcache, hroutes6_gt1, bne_iff_ne, ↓reduceIte]
      have compare (a b : U128) : a.val = b.val ↔ a = b :=
        ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
      by_cases sameSrc : cachedSrc = src128 <;>
        by_cases sameDst : cachedDst = dst128 <;>
        by_cases due : host1.last6_until ≤ host1.now <;>
        simp [src128, dst128, sameSrc, sameDst, due, used, hV6Det, hexp, hw, compare]
    rw [hr6take_1] at hsafe hwit
    have hdead_gt : host1.now.val < deadline.val := by
      rcases hwit with rfl | ⟨_, _, hgt, rfl⟩
      · have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
        rw [hmax64]; exact hinv1.nowBelowMax
      · exact hgt
    let host_new := { host1 with
      last6 := if refreshStaticRoute6 host1 src128 dst128 then (src128, dst128, hop) else host1.last6
      last6_until := if refreshStaticRoute6 host1 src128 dst128 then deadline else host1.last6_until }
    have hnow_new : host_new.now.val = max (Machines.callTime now) s.host.now.val := by
      show host1.now.val = _; rw [hnow1_val]; exact (Nat.max_eq_left hmono).symm
    have hfresh_new : Last6Fresh r6 { s with host := host_new } := by
      intro _ hne
      by_cases href : refreshStaticRoute6 host1 src128 dst128
      · simpa [host_new, href] using hdead_gt
      · simp only [host_new, href, ↓reduceIte] at hne ⊢
        exact hfresh1 hr6 hne
    have preserved : host_new.icmp = s.host.icmp ∧ redirOf host_new = redirOf s.host := by
      rw [set_now_route_cache_eq] at hset1
      cases Library.ok_inj hset1
      exact ⟨rfl, rfl⟩
    refine ⟨host_new, ?_, hnow_new, preserved.1, preserved.2, hfresh_new, {
      hinv1 with
      pmax := hinv1.pmax.frame rfl rfl rfl
      routeCache := {
        last4_empty := hinv1.routeCache.last4_empty
        last6_valid := fun src' dst' nh' heq' => by
          by_cases href : refreshStaticRoute6 host1 src128 dst128
          · simp only [host_new, href, ↓reduceIte] at heq' ⊢
            injection heq' with hs' hrest'; injection hrest' with hd' hnh'
            subst hs'; subst hd'
            simp only [hop] at hnh'
            split_ifs at hnh' with hheld'
            exact ⟨hheld', host1.now, le_rfl, hnh',
              fun _ => ⟨hdead_gt, hsafe⟩⟩
          · simp only [host_new, href, ↓reduceIte] at heq' ⊢
            exact hinv1.routeCache.last6_valid src' dst' nh' heq' } }⟩
    · rw [hwrap_step, hne6]; simp only [↓reduceIte, hset1, bind_ok]
      change (wrap6 (ipMem R MB) host1 rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out >>=
        fun (host2, out1) => ok ({ s with host := host2 }, out1)) = _
      rw [hwrap6, bind_tc_ok]

/-- Exact native IPv6 `Ip.wrap` writeback on `IpNativeEvolvedInv` across the
full `68..65535` link MTU range with arbitrary live static routes `r4`/`r6`,
under `r6 ≠ [] → s.host.now.val ≤ callTime now`. Preserves `IpNativeEvolvedInv`
and refreshes `last6`/`last6_until` with `Last6Fresh r6`. -/
theorem ipNativeEvolvedInv_wrap6_exact {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 16#usize} {now : U64} {out out' : Slice U8}
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hMono6 : r6 ≠ [] → s.host.now.val ≤ Machines.callTime now)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da)
    (hw : fictionet_proto_ip.ipv6.write out
        { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
          hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
          destination := core.num.U128.from_be_bytes da } = ok (true, out')) :
    ∃ host_new,
      (ipLayer R MB).wrap s now rq out = ok ({ s with host := host_new }, out') ∧
      host_new.now.val = max (Machines.callTime now) s.host.now.val ∧
      host_new.icmp = s.host.icmp ∧
      Last6Fresh r6 { s with host := host_new } ∧
      IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_new } q := by
  obtain ⟨host', wrapped, clock, icmp, _, fresh, inv⟩ :=
    ipNativeEvolvedInv_wrap6_exact_with_redirect hinv hMono6 hsrc_eq hdst_eq hw
  exact ⟨host', wrapped, clock, icmp, fresh, inv⟩

end NativeHeaderWraps

#print axioms ipNativeEvolvedInv_wrap4_exact
#print axioms ipNativeEvolvedInv_wrap6_exact_with_redirect
#print axioms ipNativeEvolvedInv_wrap6_exact

end StackGlue.Poll

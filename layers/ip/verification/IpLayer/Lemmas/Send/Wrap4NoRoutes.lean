import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.Send.Ipv6BuiltOfWrite
import IpLayer.Effect.Identification4
import IpLayer.Effect.Host.HeaderAnyIp4
import IpLayer.Effect.Ip.Wake
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostStep

/-! # IP send `wrap` helpers (`wrap4_no_routes`, `wrap6_no_routes`) and `HeaderSpecProp` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-! ## `wrap` helpers for IPv4 (with `cache_hop4` & optional redirect eviction) and IPv6 -/

/-- The native mode selector agrees with the requested mode and floor tag. -/
theorem select_df4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View mem h entries) (dst : U32) :
    Host.send_df4 mem h rq.df_mode dst =
    ok (if (sendOf rq []).df4
        (IpLayerPmtu.floorHeld4 entries h.path_mtu_entries.1.val dst h.now
          h.config.path_mtu_expiry_ms.1) then Df.Set else Df.Clear) := by
  rw [IpEffect.send_df4_eq]
  cases mode : rq.df_mode with
  | Dont => simp [sendOf, RfcFormIpReading.ipSendOf, Send.df4, mode]
  | Want =>
    rw [IpLayerPmtu.df4_native mem h entries cache dst]
    cases floor : IpLayerPmtu.floorHeld4 entries h.path_mtu_entries.1.val dst h.now
        h.config.path_mtu_expiry_ms.1 <;>
      simp [sendOf, RfcFormIpReading.ipSendOf, Send.df4, mode]
  | Do => simp [sendOf, RfcFormIpReading.ipSendOf, Send.df4, mode]

/-- The clock window used by the native allocator is the RFC host MDL. -/
theorem identification_lifetime_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ∃ lifetime, Host.identification_lifetime mem host = ok lifetime ∧
      lifetime.val = max 120000 (max 1 host.config.reassembly_timeout_ms.val) := by
  unfold Host.identification_lifetime
  by_cases greater : host.config.reassembly_timeout_ms.val > 120000
  · have native : host.config.reassembly_timeout_ms > 120000#u64 := greater
    exact ⟨host.config.reassembly_timeout_ms, by simp [native], by omega⟩
  · have native : ¬ host.config.reassembly_timeout_ms > 120000#u64 := greater
    refine ⟨120000#u64, by simp [native], ?_⟩
    change 120000 = max 120000 (max 1 host.config.reassembly_timeout_ms.val)
    omega

/-- `wrap` writes the IPv4 header and updates the clock, cached first hop,
redirect state when appropriate, and identification state for a non-atomic send. -/
structure Wrapped4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 4#usize) (now : U64) (out out' : Slice U8)
    (host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (floorHeld : Bool) (id : U16) : Prop where
  wrap_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
    ok ({ s with host := host_new }, out')
  routes4_len : host_new.routes4_len = s.host.routes4_len
  routes6_len : host_new.routes6_len = s.host.routes6_len
  config : host_new.config = s.host.config
  payload_max : host_new.payload_max = s.host.payload_max
  pmtu6 : host_new.pmtu6 = s.host.pmtu6
  path_mtu_entries : host_new.path_mtu_entries = s.host.path_mtu_entries
  has_pmtu4 : host_new.has_pmtu4 = s.host.has_pmtu4
  has_pmtu6 : host_new.has_pmtu6 = s.host.has_pmtu6
  link_mtu6 : host_new.link_mtu6 = s.host.link_mtu6
  pmtu4 : host_new.pmtu4 = s.host.pmtu4
  ident4_wake : host_new.ident4_wake = s.host.ident4_wake
  six : host_new.six = s.host.six := by rfl
  address_limits : host_new.address_limits = s.host.address_limits := by rfl
  identification :
    ((sendOf rq []).df4 floorHeld = true ∧ host_new.ident4 = s.host.ident4) ∨
      ∃ (lifetime : U64) (issued : Nat),
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        IpLayerId4.Issue s.host.ident4 host_new.ident4
          ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
          host_new.now lifetime id issued
  acquiring4 : host_new.acquiring4 = s.host.acquiring4
  v4 : host_new.v4 = s.host.v4
  v4_len : host_new.v4_len = s.host.v4_len
  v6 : host_new.v6 = s.host.v6
  v6_len : host_new.v6_len = s.host.v6_len
  groups4 : host_new.groups4 = s.host.groups4
  groups4_len : host_new.groups4_len = s.host.groups4_len
  groups6 : host_new.groups6 = s.host.groups6
  groups6_len : host_new.groups6_len = s.host.groups6_len
  last6 : host_new.last6 = s.host.last6
  icmp : host_new.icmp = s.host.icmp
  limit : host_new.limit = s.host.limit
  limit4 : host_new.limit4 = s.host.limit4
  now_val : host_new.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  /-- `IpInv0.last4` for the new host. -/
  last4 : ∀ d' nh', host_new.last4 = (d', some nh') →
    host_new.redirect4_set = false ∧
    ∀ src' tos', src'.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src')) = true →
      hop4For c e4 none src' d' tos' = some nh'
  /-- `IpInv0.last4Redir` for the new host. -/
  last4_redir : host_new.redirect4_set = true → host_new.last4 = (0#u32, none)
  /-- The redirect is kept, or dropped with nothing owed and the request not the redirected one. -/
  redir : redirOf host_new = redirOf s.host ∨
    (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
      redirOf host_new = none ∧ q.owed = [] ∧
      ¬ (rs = core.num.U32.from_be_bytes sa ∧ rd = core.num.U32.from_be_bytes da ∧ rt = rq.tos))

theorem wrap4_no_routes
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 4#usize) (now : U64) (out out' : Slice U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View mem s.host entries)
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
        Host.identification_lifetime mem s.host = ok lifetime ∧
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        id4.Identifications.take s.host.ident4 tuple eff lifetime = ok (some id, after) ∧
        IpLayerId4.Issue s.host.ident4 after tuple eff lifetime id issued)
    (_hdst_nz : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hw : fictionet_proto_ip.ipv4.write out
        { tos := rq.tos, identification := id,
          dont_fragment := (sendOf rq []).df4 floorHeld, ttl := rq.hop_limit.getD c.hop_limit,
          protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
          destination := core.num.U32.from_be_bytes da } = ok (true, out')) :
    ∃ host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6,
      Wrapped4 mem c e4 s q rq sa da now out out' host_new floorHeld id := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hcfg := hinv.cfgEq
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_ge : eff.val = max (min now.val (U64.max - 1)) s.host.now.val :=
    ipEff_val now s.host.now
  let hBase : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with config := s.host.config, now := eff }
  let df := (sendOf rq []).df4 floorHeld
  let tuple : id4.Tuple := ⟨src32, dst32, rq.protocol⟩
  let write4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (flag : Bool) (identification : U16) := do
    let (_, bytes) ← fictionet_proto_ip.ipv4.write out
      { tos := rq.tos, identification, dont_fragment := flag,
        ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
        source := src32, destination := dst32 }
    ok ({ s with host }, bytes)
  let finish (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
    let selected ← Host.send_df4 mem host rq.df_mode dst32
    match selected with
    | .Set => write4 host true 0#u16
    | .Clear =>
      let lifetime ← Host.identification_lifetime mem host
      let (got, ids) ← id4.Identifications.take host.ident4 tuple host.now lifetime
      match got with
      | none =>
        let empty ← core.slice.Slice.is_empty out
        if empty then ok ({ s with host := { host with ident4 := ids } }, out)
        else
          let bytes ← Slice.update out 0#usize 0#u8
          ok ({ s with host := { host with ident4 := ids } }, bytes)
      | some identification => write4 { host with ident4 := ids } false identification
  let sentHost (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := { host with ident4 := after }
  have finish_eq (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      (view : IpLayerPmtu.Pmtu4View mem host entries)
      (hhostFloor : floorHeld = IpLayerPmtu.floorHeld4 entries host.path_mtu_entries.1.val
        dst32 host.now host.config.path_mtu_expiry_ms.1)
      (hConfig : host.config = s.host.config) (hNow : host.now = eff)
      (hTable : host.ident4 = s.host.ident4) :
      finish host = ok ({ s with host := sentHost host }, out') := by
    have select := select_df4 mem host rq entries view dst32
    rw [← hhostFloor] at select
    unfold finish
    rw [select, bind_tc_ok]
    by_cases atomic : df = true
    · have mode : (sendOf rq []).df4 floorHeld = true := atomic
      have allocation := hAllocation
      simp only [mode, ↓reduceIte] at allocation
      obtain ⟨idZero, unchanged⟩ := allocation
      simp only [mode, ↓reduceIte, write4]
      have write := hw
      rw [mode, idZero] at write
      rw [write, bind_tc_ok]
      simp only [sentHost, unchanged, ← hTable]
    · have mode : (sendOf rq []).df4 floorHeld = false := Bool.eq_false_iff.mpr atomic
      have allocation := hAllocation
      simp only [mode, Bool.false_eq_true, ↓reduceIte] at allocation
      obtain ⟨lifetime, _, lifetimeCall, _, take, _⟩ := allocation
      have lifeSame : Host.identification_lifetime mem host = ok lifetime := by
        unfold Host.identification_lifetime at lifetimeCall ⊢
        rwa [hConfig]
      have takeThis : id4.Identifications.take host.ident4 tuple host.now lifetime =
          ok (some id, after) := by rwa [hTable, hNow]
      simp only [mode, Bool.false_eq_true, ↓reduceIte, lifeSame, bind_tc_ok, takeThis]
      change write4 (sentHost host) false id = _
      unfold write4
      have write := hw
      rw [mode] at write
      rw [write, bind_tc_ok]
  have identification (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hNow : host.now = eff) :
      (df = true ∧ (sentHost host).ident4 = s.host.ident4) ∨
      ∃ (lifetime : U64) (issued : Nat),
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        IpLayerId4.Issue s.host.ident4 (sentHost host).ident4 tuple host.now lifetime id issued := by
    by_cases atomic : df = true
    · have mode : (sendOf rq []).df4 floorHeld = true := atomic
      have allocation := hAllocation
      simp only [mode, ↓reduceIte] at allocation
      obtain ⟨_, unchanged⟩ := allocation
      exact .inl ⟨atomic, unchanged⟩
    · have mode : (sendOf rq []).df4 floorHeld = false := Bool.eq_false_iff.mpr atomic
      have allocation := hAllocation
      simp only [mode, Bool.false_eq_true, ↓reduceIte] at allocation
      obtain ⟨lifetime, count, _, lifeVal, _, issue⟩ := allocation
      exact .inr ⟨lifetime, count, lifeVal, by rwa [hNow]⟩
  have hstep0 : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      mem s now rq out = (do
        let host ←
          if (s.host.last4.1 != dst32) = true then
            Host.cache_hop4 mem hBase src32 dst32 rq.tos
          else ok hBase
        finish host) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    rw [call_time_eq, bind_ok, heff_ok, bind_ok]
    cases hhl : rq.hop_limit with
    | none =>
      simp only [bind_ok, hsrc_eq, hdst_eq, lift, hBase, src32, dst32, finish, write4, hhl, Option.getD_none]
      have hhl_eq : s.host.config.hop_limit = c.hop_limit := by rw [hcfg]
      rw [hhl_eq]
      rcases s.host.last4 with ⟨a, b⟩
      rfl
    | some h =>
      simp only [bind_ok, hsrc_eq, hdst_eq, lift, hBase, src32, dst32, finish, write4, hhl, Option.getD_some]
      rcases s.host.last4 with ⟨a, b⟩
      rfl
  by_cases hne_l : (s.host.last4.1 != dst32) = true
  · -- `cache_hop4` runs on `hBase`
    let bNew : Bool :=
      if s.host.redirect4_set then
        if s.host.icmp.len = 0#usize then
          if ((s.host.redirect4_src = src32) && (s.host.redirect4_dst = dst32)) &&
              (s.host.redirect4_tos = rq.tos)
          then true else false
        else true
      else false
    have hbNew_step :
        (if hBase.redirect4_set then do
          let b1 ←
            if hBase.icmp.len = 0#usize then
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
        · simp only [hlen0, ↓reduceIte]
          split_ifs <;> simp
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
            have hqlen : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
            have hqz : q.owed = [] := List.eq_nil_of_length_eq_zero (by rw [hqlen, hlen0]; rfl)
            refine ⟨trivial, by simp [hm], hqz, ?_⟩
            rintro ⟨h1, h2, h3⟩; apply hm; simp [h1, h2, h3]
        · simp [hlen0]
    let cond : Bool :=
      ((((s.host.v4_len = 1#usize) && (¬ bNew)) && (s.host.routes4_len = 0#usize)) &&
        (s24 != 0#u32)) && (s16 != 43518#u32)
    by_cases hcond : cond = true
    · -- `cache_hop4` populates `last4 := (dst32, o)` with `bNew = false`, `v4_len = 1`, `src32 / 2^24 ≠ 0`
      have hcond' := hcond
      simp only [cond, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond'
      obtain ⟨⟨⟨⟨hv4_1, hbNew_f⟩, _⟩, hs24_ne⟩, _⟩ := hcond'
      have hbNew_eq : bNew = false := Bool.eq_false_iff.mpr (by simpa using hbNew_f)
      let hMid : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
        { hBase with icmp := s.host.icmp, redirect4_set := bNew }
      obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop4_for_at_spec mem hMid s4 hs4 hs4le hinv.routes4Empty src32 dst32 rq.tos eff
          (IpLayerNoRoutes.ownSource4_noRoutes hinv.memLaws (h := hMid) hinv.routes4Empty _))
      have hredir_mid : redirOf hMid = none := by simp [redirOf, hMid, hbNew_eq]
      rw [hredir_mid, show hMid.config = c from hcfg, show s4.val.take hMid.v4_len.val = e4 from hs4eq] at ho1v
      let host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
        { hBase with last4 := (dst32, o1), icmp := s.host.icmp,
                     last4_until := core.num.U64.MAX, redirect4_set := bNew }
      have hcache_ok : Host.cache_hop4 mem hBase src32 dst32 rq.tos = ok host_new := by
        unfold Host.cache_hop4
        rw [hbNew_step, bind_ok]
        change (src32 >>> 24#i32 >>= fun i1 => src32 >>> 16#i32 >>= fun i2 =>
          if (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (i1 != 0#u32)) && (i2 != 43518#u32)) = true then
            Host.next_hop4_for_at mem hMid src32 dst32 rq.tos hBase.now >>= fun o =>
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
      -- Since `v4_len = 1` and `src32 / 2^24 ≠ 0`, `e4 = [e0]` with `e0.address = src32`!
      have he4_len : e4.length = 1 := by
        rw [← hs4eq, List.length_take, hv4_1]
        have h1 : (1#usize : Usize).val = 1 := rfl
        have hs4le' : 1 ≤ s4.val.length := by
          have := hs4le; rw [hv4_1, h1] at this; exact this
        rw [h1]; omega
      have hsrc_nz : src32.val / 2 ^ 24 ≠ 0 := fun e =>
        hs24_ne (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
      have hsrc_held : e4.any (fun e => e.address == src32) = true := by
        rcases hsrc_ok with ⟨hz, _⟩ | ⟨_, hh⟩
        · exact absurd hz hsrc_nz
        · exact hh
      refine ⟨sentHost host_new, {
        wrap_eq := ?_, routes4_len := rfl, routes6_len := rfl, config := rfl, payload_max := rfl,
        pmtu6 := rfl, path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl, link_mtu6 := rfl, pmtu4 := rfl,
        ident4_wake := rfl, identification := identification _ rfl, acquiring4 := rfl, v4 := rfl, v4_len := rfl,
        v6 := rfl, v6_len := rfl, groups4 := rfl, groups4_len := rfl, groups6 := rfl,
        groups6_len := rfl, last6 := rfl, icmp := rfl, limit := rfl, limit4 := rfl, now_val := heff_ge,
        last4 := ?_, last4_redir := ?_, redir := ?_ }⟩
      · rw [hstep0, hne_l]; simp only [↓reduceIte]; rw [hcache_ok, bind_ok]
        exact finish_eq host_new cache hfloor rfl rfl rfl
      · intro d' nh' heq'
        injection heq' with hd' hnh'
        subst hd'; rw [ho1v] at hnh'
        refine ⟨hbNew_eq, fun src' tos' _ hheld' => ?_⟩
        -- Because `e4.length = 1`, both `src32` and `src'` equal the unique element's address!
        cases he4 : e4 with
        | nil => rw [he4] at he4_len; simp at he4_len
        | cons e0 rest =>
          have hrest : rest = [] := by rw [he4] at he4_len; simpa using he4_len
          subst hrest
          rw [he4] at hsrc_held hheld' hnh'
          simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq, decide_eq_true_eq] at hsrc_held hheld'
          have hseq : src' = src32 := hheld'.symm.trans hsrc_held
          subst hseq
          -- `hop4For c e4 none` does not depend on `tos`!
          simpa [hop4For] using hnh'
      · intro ht; rw [show host_new.redirect4_set = false from hbNew_eq] at ht; cases ht
      · rcases hredir_rel with hsame | ⟨hset, hbf, hqz, hnm⟩
        · left; simp [redirOf, sentHost, host_new, hBase, hsame]
        · right
          exact ⟨s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos, s.host.redirect4_gw,
            by simp [redirOf, hset], by simp [redirOf, sentHost, host_new, hbf], hqz, hnm⟩
    · -- `cache_hop4` takes the `else` branch: `last4 := (0#u32, none)`
      let host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
        { hBase with last4 := (0#u32, none), icmp := s.host.icmp,
                     last4_until := core.num.U64.MAX, redirect4_set := bNew }
      have hcache_ok : Host.cache_hop4 mem hBase src32 dst32 rq.tos = ok host_new := by
        unfold Host.cache_hop4
        rw [hbNew_step, bind_ok]
        change (src32 >>> 24#i32 >>= fun i1 => src32 >>> 16#i32 >>= fun i2 =>
          if (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (i1 != 0#u32)) && (i2 != 43518#u32)) = true then _ else ok host_new) = ok host_new
        rw [hs24, bind_tc_ok, hs16, bind_tc_ok]
        have hcond_f : (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (s24 != 0#u32)) && (s16 != 43518#u32)) = false := by
          have : cond = false := Bool.eq_false_iff.mpr hcond
          simpa [cond, hBase, Bool.not_eq_true'] using this
        rw [hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨sentHost host_new, {
        wrap_eq := ?_, routes4_len := rfl, routes6_len := rfl, config := rfl, payload_max := rfl,
        pmtu6 := rfl, path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl, link_mtu6 := rfl, pmtu4 := rfl,
        ident4_wake := rfl, identification := identification _ rfl, acquiring4 := rfl, v4 := rfl, v4_len := rfl,
        v6 := rfl, v6_len := rfl, groups4 := rfl, groups4_len := rfl, groups6 := rfl,
        groups6_len := rfl, last6 := rfl, icmp := rfl, limit := rfl, limit4 := rfl, now_val := heff_ge,
        last4 := ?_, last4_redir := ?_, redir := ?_ }⟩
      · rw [hstep0, hne_l]; simp only [↓reduceIte]; rw [hcache_ok, bind_ok]
        exact finish_eq host_new cache hfloor rfl rfl rfl
      · intro d' nh' heq'; cases heq'
      · intro _; rfl
      · rcases hredir_rel with hsame | ⟨hset, hbf, hqz, hnm⟩
        · left; simp [redirOf, sentHost, host_new, hBase, hsame]
        · right
          exact ⟨s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos, s.host.redirect4_gw,
            by simp [redirOf, hset], by simp [redirOf, sentHost, host_new, hbf], hqz, hnm⟩
  · -- `last4.1 == dst32`: `cache_hop4` does not run (`host_new = hBase`)
    refine ⟨sentHost hBase, {
        wrap_eq := ?_, routes4_len := rfl, routes6_len := rfl, config := rfl, payload_max := rfl,
        pmtu6 := rfl, path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl, link_mtu6 := rfl, pmtu4 := rfl,
        ident4_wake := rfl, identification := identification _ rfl, acquiring4 := rfl, v4 := rfl, v4_len := rfl,
        v6 := rfl, v6_len := rfl, groups4 := rfl, groups4_len := rfl, groups6 := rfl,
        groups6_len := rfl, last6 := rfl, icmp := rfl, limit := rfl, limit4 := rfl, now_val := heff_ge,
        last4 := hinv.last4, last4_redir := hinv.last4Redir, redir := Or.inl rfl }⟩
    rw [hstep0, ite_eq_right_iff.mpr (fun h => absurd h hne_l), bind_ok]
    exact finish_eq hBase cache hfloor rfl rfl rfl

/-- `wrap` of an IPv6 request on a host with no static routes: it writes the header into `out` and
changes only the clock, to `eff`, and the cached first hop, to `last6_new`, which stays correct. -/
structure Wrapped6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (now : U64) (out out' : Slice U8)
    (eff : U64) (last6_new : U128 × U128 × Option U128) : Prop where
  wrap_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
    ok ({ s with host := { s.host with now := eff, last6 := last6_new } }, out')
  now_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val
  /-- `IpInv0.last6` for the new cached first hop. -/
  last6 : ∀ src' dst' nh', last6_new = (src', dst', some nh') →
    e6.any (fun e => decide (e.address = src')) = true ∧
    hop6Of c.gateway6 e6 dst' = some nh'

theorem wrap6_no_routes
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 16#usize) (now : U64) (out out' : Slice U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da)
    (hw : fictionet_proto_ip.ipv6.write out
        { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
          hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
          destination := core.num.U128.from_be_bytes da } = ok (true, out')) :
    ∃ (eff : U64) (last6_new : U128 × U128 × Option U128),
      Wrapped6 mem c e6 s rq now out out' eff last6_new := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hcfg := hinv.cfgEq
  have hr6_0 : ¬ (s.host.routes6_len > 0#usize) := by rw [hinv.routes6Empty]; scalar_tac
  let src128 := core.num.U128.from_be_bytes sa
  let dst128 := core.num.U128.from_be_bytes da
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_ge : eff.val = max (min now.val (U64.max - 1)) s.host.now.val :=
    ipEff_val now s.host.now
  let hBase : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with config := s.host.config, now := eff }
  obtain ⟨last6_new, hlast6_step, hlast6_inv⟩ :
      ∃ l6 : U128 × U128 × Option U128,
        (if (hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128) then do
          let o1 ← Host.next_hop6_v6 mem hBase src128 dst128
          ok (src128, dst128, o1, hBase.last6_until)
         else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) =
          ok (l6.1, l6.2.1, l6.2.2, hBase.last6_until) ∧
        ∀ src' dst' nh', l6 = (src', dst', some nh') →
          e6.any (fun e => decide (e.address = src')) = true ∧
          hop6Of c.gateway6 e6 dst' = some nh' := by
    by_cases hne_l : ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true
    · obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop6_v6_spec mem hBase s6 hs6 hs6le hinv.routes6Empty src128 dst128)
      rw [show hBase.config = c from hcfg, show s6.val.take hBase.v6_len.val = e6 from hs6eq] at ho1v
      refine ⟨(src128, dst128, o1), by simp [hne_l, ho1], ?_⟩
      intro src' dst' nh' heq'
      injection heq' with hs' hrest'
      injection hrest' with hd' hnh'
      subst hs'; subst hd'
      rw [ho1v] at hnh'
      by_cases hheld' : e6.any (fun e => decide (e.address = src128)) = true
      · rw [hheld'] at hnh'; exact ⟨hheld', by simpa using hnh'⟩
      · have hhf : e6.any (fun e => decide (e.address = src128)) = false := Bool.eq_false_iff.mpr hheld'
        rw [hhf] at hnh'; simp at hnh'
    · exact ⟨hBase.last6, by simp [hne_l], hinv.last6⟩
  refine ⟨eff, last6_new, { wrap_eq := ?_, now_val := heff_ge, last6 := hlast6_inv }⟩
  have hne6 : (s.host.routes6_len != 0#usize) = false := by rw [hinv.routes6Empty]; rfl
  have hwrap6 : wrap6 mem hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
      ok ({ hBase with last6 := last6_new }, out') := by
    have hw6_step : wrap6 mem hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
        ((if ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true then do
            let o1 ← Host.next_hop6_v6 mem hBase src128 dst128
            ok (src128, dst128, o1, hBase.last6_until)
          else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) >>=
          fun (i2, i3, o, i4) =>
            fictionet_proto_ip.ipv6.write out
              { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
                hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
            fun (_, out1) => ok ({ hBase with last6 := (i2, i3, o), last6_until := i4 }, out1)) := by
      unfold wrap6
      have hr6_0' : ¬ (hBase.routes6_len > 0#usize) := hr6_0
      have hne6' : (hBase.routes6_len != 0#usize) = false := hne6
      simp only [lift, bind_ok, hr6_0', hne6', Bool.false_eq_true, ↓reduceIte]
      rcases hBase.last6 with ⟨a, b, c0⟩
      change ((if (a != src128) = true then
          Host.next_hop6_v6 mem hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
        else if (b != dst128) = true then
          Host.next_hop6_v6 mem hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
        else ok (a, b, c0, hBase.last6_until)) >>=
        fun (i2, i3, o1, i4) =>
          fictionet_proto_ip.ipv6.write out
            { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
              hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
          fun (_, out1) => ok ({ hBase with last6 := (i2, i3, o1), last6_until := i4 }, out1)) = _
      by_cases h1 : (a != src128) = true
      · simp only [h1, Bool.true_or, ↓reduceIte]; rfl
      · have h1f : (a != src128) = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : (b != dst128) = true
        · simp only [h1f, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
        · have h2f : (b != dst128) = false := Bool.eq_false_iff.mpr h2
          simp only [h1f, h2f, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hw6_step, hlast6_step, bind_tc_ok]
    rcases hln : last6_new with ⟨a, b, c0⟩
    change (fictionet_proto_ip.ipv6.write out
            { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
              hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
        fun (_, out1) => ok ({ hBase with last6 := (a, b, c0), last6_until := hBase.last6_until }, out1)) = _
    rw [hw, bind_tc_ok]
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
  rw [call_time_eq, bind_ok, heff_ok, bind_ok]
  cases hhl : rq.hop_limit with
  | none =>
    simp only [bind_ok, hsrc_eq, hdst_eq]
    have hhl_eq : s.host.config.hop_limit = c.hop_limit := by rw [hcfg]
    have hwrap6' : wrap6 mem hBase rq.tos rq.protocol c.hop_limit sa da out =
        ok ({ hBase with last6 := last6_new }, out') := by simpa [hhl] using hwrap6
    change ((if (s.host.routes6_len != 0#usize) = true then Host.set_now mem hBase (callNow now) else ok hBase) >>=
      fun host1 => wrap6 mem host1 rq.tos rq.protocol s.host.config.hop_limit sa da out >>=
        fun (host2, out1) => ok ({ s with host := host2 }, out1)) = _
    rw [hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    rw [hhl_eq, hwrap6', bind_tc_ok]
  | some h =>
    simp only [bind_ok, hsrc_eq, hdst_eq]
    have hwrap6' : wrap6 mem hBase rq.tos rq.protocol h sa da out =
        ok ({ hBase with last6 := last6_new }, out') := by simpa [hhl] using hwrap6
    change ((if (s.host.routes6_len != 0#usize) = true then Host.set_now mem hBase (callNow now) else ok hBase) >>=
      fun host1 => wrap6 mem host1 rq.tos rq.protocol h sa da out >>=
        fun (host2, out1) => ok ({ s with host := host2 }, out1)) = _
    rw [hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    rw [hwrap6', bind_tc_ok]

/-! ## Master UNCONDITIONAL specification for `Ip.header`, `Ip.want`, and `Ip.wrap` -/

/-- What `Ip.header` answers on the request `rq`, `o`, and what `Ip.want` and `Ip.wrap` then do. -/
structure HeaderSpecFor
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (o : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal) : Prop where
  header_eq : Host.header_for mem s.host rq = ok o
  /-- `Sending.Now hd`: the header fits the link, and the wrapped request is sent or refused as the spec does. -/
  now : ∀ hd, o = .Now hd →
      hd.len.val ≤ c.mtu.val ∧ hd.least.val = 0 ∧
      hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
      (∀ (now : U64) (t : Nat) (out : Slice U8),
        t = max (min now.val (U64.max - 1)) s.host.now.val →
        out.length = hd.len.val + rq.payload.val →
        ∃ s' out' e q',
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
            ok (s', out') ∧
          out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q' ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
            [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
            [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t ∧
          s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
          s'.host.icmp.count = s.host.icmp.count ∧
          s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧
          IpInv mem c e4 e6 g4 g6 s' q') ∧
      (∀ (_t : Nat) (why : fictionet_interface_datagrams.SendRefusal),
        ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [.unsent (sendRefusalOf why)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.request (RfcFormIpReading.ipRequestOf rq)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf why)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
          [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none)
  /-- `Sending.Later`: `want` asks for a wake-up the host will give. -/
  later : o = .Later → ∀ (now : U64) s',
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s' →
      IpEffect.RetryArmed s'.host (max (min now.val (U64.max - 1)) s.host.now.val) ∧
      ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w ∧
        w.val ≠ U64.max
  /-- `Sending.Never f`: the spec refuses the request with `f`. -/
  never : ∀ f, o = .Never f → ∀ _t : Nat,
      ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.request (RfcFormIpReading.ipRequestOf rq)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none

/-- Both families arm a finite wake when the header admission asks to retry. -/
theorem header_spec_later
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (later : Host.header_for mem s.host rq = ok .Later)
    {frames : List StackBoundary.Frame} (owed : Owes mem s.host.icmp frames)
    (now : U64) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s') :
    IpEffect.RetryArmed s'.host (max (min now.val (U64.max - 1)) s.host.now.val) ∧
      ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w ∧
        w.val ≠ U64.max := by
  obtain ⟨armed, sameQueue⟩ := IpEffect.want_later_armed_with_queue mem s s' now rq later ran
  obtain ⟨front, read, _⟩ := front_spec mem s.host.icmp frames owed
  obtain ⟨w, run, finite⟩ := IpEffect.ip_wake_finite_when_armed mem s'
    ⟨front, by rw [sameQueue]; exact read⟩ armed
  rw [Machines.callNow_val] at armed
  exact ⟨armed, w, run, finite⟩

/-- Shared specification predicate for `Ip.header`, `Ip.want`, and `Ip.wrap`. -/
def HeaderSpecProp
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) : Prop :=
  ∃ o, HeaderSpecFor mem c e4 e6 g4 g6 s q rq o

end IpLayerSend

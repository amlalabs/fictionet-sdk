import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.V6.TooBig
import IpLayer.Lemmas.FrontFitting
import IpLayer.Step.Send

/-! # Transport-validated Path MTU handoff (`Ip::path_too_big`)

Connects a transport-validated `TooBig` report handed to `Ip::path_too_big`
to the quoted destination, the IPv4 `68`-octet floor, the IPv6 discard below
`1280` octets, the never-increasing rule, and the user-visible path limit
(`Ip::max_sizes4` / `Host::payload_max4` and `Host::payload_max6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerPmtu

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Pmtu4Cache.lower` never raises the path limit for any destination. -/
theorem pmtu4_lower_limit_le (cache : Pmtu4Cache) (link : Nat) (dst : BitVec 32) (mtu : Nat) :
    (cache.lower link dst mtu).limit link dst ≤ cache.limit link dst := by
  unfold Pmtu4Cache.lower
  split_ifs with h
  · have hlt := h.2
    unfold Pmtu4Cache.limit Pmtu4Cache.slot at hlt ⊢
    simp only [h.1, ↓reduceIte] at hlt ⊢
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_lt hlt)
  · exact Nat.le_refl _

/-- `Pmtu4Cache.learn` never raises the path limit for the destination. -/
theorem pmtu4_learn_limit_le (cache : Pmtu4Cache) (link : Nat) (dst : BitVec 32)
    (reported total header : Nat) :
    (cache.learn link dst reported total header).limit link dst ≤ cache.limit link dst := by
  unfold Pmtu4Cache.learn
  split_ifs
  · exact Nat.le_refl _
  · exact pmtu4_lower_limit_le cache link dst _
  · exact pmtu4_lower_limit_le cache link dst _
  · exact pmtu4_lower_limit_le cache link dst _
  · exact Nat.le_refl _

private theorem path_too_big_v4_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now eff : U64)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (t : fictionet_interface_datagrams.TooBig) (d : Array U8 4#usize)
    (htick : Host.tick mem s.host now = ok (eff, h1))
    (hd : t.destination = .V4 d) :
    Ip.path_too_big mem s now t =
      (do
        let h2 ← v4.lower_path mem h1 (core.num.U32.from_be_bytes d) t
        ok { s with host := h2 }) := by
  unfold Ip.path_too_big
  rw [htick, bind_ok, hd]
  change Std.bind (lift (core.num.U32.from_be_bytes d)) (fun i => do
    let h2 ← v4.lower_path mem h1 i t
    ok { s with host := h2 }) = _
  rw [lift, bind_ok]

private theorem path_too_big_v6_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now eff : U64)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (t : fictionet_interface_datagrams.TooBig) (d : Array U8 16#usize)
    (htick : Host.tick mem s.host now = ok (eff, h1))
    (hd : t.destination = .V6 d) :
    Ip.path_too_big mem s now t =
      (if UScalar.cast .Usize t.mtu >= v6.MTU_MIN then do
        let h2 ← Host.too_big6 mem h1 eff (core.num.U128.from_be_bytes d) t.mtu
        ok { s with host := h2 }
       else ok { s with host := h1 }) := by
  unfold Ip.path_too_big
  rw [htick, bind_ok, hd]
  change Std.bind (lift (UScalar.cast .Usize t.mtu)) (fun i =>
    if i >= v6.MTU_MIN then
      Std.bind (lift (core.num.U128.from_be_bytes d)) (fun i1 => do
        let h2 ← Host.too_big6 mem h1 eff i1 t.mtu
        ok { s with host := h2 })
    else ok { s with host := h1 }) = _
  rw [lift, bind_ok]
  split_ifs
  · rw [lift, bind_ok]
  · rfl

/-- Transport-validated IPv4 Path MTU handoff (`Ip.path_too_big` with `Address.V4 d`):
ticks the host clock, runs `v4.lower_path` on the quoted destination `dst`,
preserves `IpInv` and the `68`-octet floor, never increases the estimate, and
reflects the updated limit in the user-visible `Ip.max_sizes4` query for `dst`. -/
theorem ip_path_too_big_v4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (d : Array U8 4#usize) (hd : t.destination = .V4 d) :
    let dst := core.num.U32.from_be_bytes d
    let nextCache :=
      if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
      then q.pmtu4.learn c.mtu.val dst.bv (t.mtu.val % 65536) t.quoted.1.val t.quoted.2.val
      else q.pmtu4
    ∃ s',
      Ip.path_too_big mem s now t = ok s' ∧
      IpInv mem c e4 e6 g4 g6 s' { q with pmtu4 := nextCache } ∧
      nextCache.limit c.mtu.val dst.bv ≤ q.pmtu4.limit c.mtu.val dst.bv ∧
      (∀ (now' : U64) (src : U32) (proto : U8),
        ∃ ansBefore ansAfter : U32 × U32,
          Ip.max_sizes4 mem s now' (src, dst, proto) = ok ansBefore ∧
          Ip.max_sizes4 mem s' now' (src, dst, proto) = ok ansAfter ∧
          ansBefore.2.val + 20 = q.pmtu4.limit c.mtu.val dst.bv ∧
          ansAfter.2.val + 20 = nextCache.limit c.mtu.val dst.bv ∧
          ansAfter.2.val ≤ ansBefore.2.val) := by
  dsimp only
  let dst := core.num.U32.from_be_bytes d
  let nextCache :=
    if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
    then q.pmtu4.learn c.mtu.val dst.bv (t.mtu.val % 65536) t.quoted.1.val t.quoted.2.val
    else q.pmtu4
  obtain ⟨eff, h1, htick⟩ := host_tick_val mem s.host now
  have htick_run := htick.run
  have hh1_eq := htick.host_eq
  subst hh1_eq
  have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q :=
    ipInv_with_now hinv eff (by rw [htick.eff_val]; exact Nat.le_max_left _ _)
      (by have := hinv.nowBelowMax; rw [htick.eff_val]; omega)
  obtain ⟨hlo, hhi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨entries, view, cacheEq, floor⟩ := hinv1.pmtu4
  obtain ⟨p4, learned, updated, hlower, view', cacheEq', floor'⟩ :=
    lower_path_observed mem hinv1.memLaws { s.host with now := eff } dst t c.mtu.val
      (by omega) hhi hinv1.pmax.payload4 entries view floor
  let h2 := { s.host with now := eff, pmtu4 := p4, has_pmtu4 := learned }
  let s' := { s with host := h2 }
  have hrun : Ip.path_too_big mem s now t = ok s' := by
    rw [path_too_big_v4_eq mem s now eff _ t d htick_run hd, hlower, bind_ok]
  have hcache_eq : ipv4CacheOf updated h2.path_mtu_entries.1.val = nextCache := by
    simpa only [cacheEq, nextCache, h2] using cacheEq'
  have hinv' : IpInv mem c e4 e6 g4 g6 s' { q with pmtu4 := nextCache } :=
    IpInvFrame.inv_frame hinv1 [.pmtu4, .hasPmtu4] [.pmtu4]
      (by ip_frame_same)
      (by ip_frame_same)
      (by
        ip_frame_rest
        case pmtu4 => exact ⟨updated, view', hcache_eq.symm, floor'⟩)
  have hle : nextCache.limit c.mtu.val dst.bv ≤ q.pmtu4.limit c.mtu.val dst.bv := by
    dsimp only [nextCache]
    split_ifs
    · exact pmtu4_learn_limit_le q.pmtu4 c.mtu.val dst.bv _ _ _
    · exact Nat.le_refl _
  refine ⟨s', hrun, hinv', hle, ?_⟩
  intro now' src proto
  have hcfg0 := hinv.cfgEq
  have hcfg' := hinv'.cfgEq
  obtain ⟨e0, v0, c0, f0⟩ := hinv.pmtu4
  obtain ⟨e1, v1, c1, f1⟩ := hinv'.pmtu4
  obtain ⟨ansBefore, hmb, _, hsb⟩ := max_sizes4_native mem s now' (src, dst, proto)
    (by rw [hcfg0]; exact hlo) (by rw [hcfg0]; exact hhi)
    (by rw [hcfg0]; exact hinv.pmax.payload4) e0 v0
  obtain ⟨ansAfter, hma, _, hsa⟩ := max_sizes4_native mem s' now' (src, dst, proto)
    (by rw [hcfg']; exact hlo) (by rw [hcfg']; exact hhi)
    (by rw [hcfg']; exact hinv'.pmax.payload4) e1 v1
  have hlimBefore : ansBefore.2.val + 20 = q.pmtu4.limit c.mtu.val dst.bv := by
    dsimp only at hsb
    rw [c0, ipv4CacheOf_limit, hsb, hcfg0]
    split
    · rename_i hit
      have := pathSlot4_floor e0 _ dst f0 hit.1
      omega
    · omega
  have hlimAfter : ansAfter.2.val + 20 = nextCache.limit c.mtu.val dst.bv := by
    dsimp only at c1 hsa
    rw [c1, ipv4CacheOf_limit, hsa, hcfg']
    split
    · rename_i hit
      have := pathSlot4_floor e1 _ dst f1 hit.1
      omega
    · omega
  exact ⟨ansBefore, ansAfter, hmb, hma, hlimBefore, hlimAfter, by omega⟩

/-- Transport-validated IPv6 Path MTU handoff (`Ip.path_too_big` with `Address.V6 d`):
discards reports below `1280` octets (leaving the IPv6 PMTU table untouched),
and for `1280 ≤ t.mtu` updates the quoted destination's slot via `Host.too_big6`,
preserving `IpInv`, satisfying `cachedTooBig6` (with `1280` floor and no-increase),
and reflecting the non-increasing limit in the user-visible `Host.payload_max6`. -/
theorem ip_path_too_big_v6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (d : Array U8 16#usize) (hd : t.destination = .V6 d) :
    let dst := core.num.U128.from_be_bytes d
    ∃ s' q',
      Ip.path_too_big mem s now t = ok s' ∧
      IpInv mem c e4 e6 g4 g6 s' q' ∧
      (t.mtu.val < 1280 →
        s'.host.pmtu6 = s.host.pmtu6 ∧ s'.host.has_pmtu6 = s.host.has_pmtu6 ∧ q' = q) ∧
      (1280 ≤ t.mtu.val →
        ∀ (k : PathKey) (sent : Bool),
          k.ipv6 = true → k.destination = natBytes 16 dst.val →
          cachedTooBig6 q.pmtu6Slots (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths s'.host.now.val
            k t.mtu.val sent q'.paths) ∧
      (∃ pBefore pAfter : U32,
        Host.payload_max6 mem s.host dst = ok pBefore ∧
        Host.payload_max6 mem s'.host dst = ok pAfter ∧
        pAfter.val ≤ pBefore.val) := by
  dsimp only
  let dst := core.num.U128.from_be_bytes d
  obtain ⟨eff, h1, htick⟩ := host_tick_val mem s.host now
  have htick_run := htick.run
  have hh1_eq := htick.host_eq
  subst hh1_eq
  have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q :=
    ipInv_with_now hinv eff (by rw [htick.eff_val]; exact Nat.le_max_left _ _)
      (by have := hinv.nowBelowMax; rw [htick.eff_val]; omega)
  have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
  have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
  obtain ⟨e0, v0, _, _, _⟩ := hinv.pmtu
  obtain ⟨pBefore, hpb_run, _⟩ := payload_max6_native mem s.host e0 v0 dst
  by_cases hge : UScalar.cast .Usize t.mtu >= v6.MTU_MIN
  · have hge_v : 1280 ≤ t.mtu.val := by
      have : v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge
      omega
    obtain ⟨snap, htb_run, htb_cache, htb_rec, pBefore1, pAfter, hpb1_run, hpa_run, hle_pay⟩ :=
      host_too_big6_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q
        hinv1.toIpInv0 eff dst t.mtu hge_v
    let s' := { s with host := { s.host with now := eff, pmtu6 := snap.arena, has_pmtu6 := snap.learned } }
    let q' := { q with paths := { q.paths with paths := pmtuPaths snap.val } }
    have hrun : Ip.path_too_big mem s now t = ok s' := by
      rw [path_too_big_v6_eq mem s now eff _ t d htick_run hd, ite_eq_left hge]
      dsimp only at htb_run
      rw [htb_run, bind_ok]
    have hinv' : IpInv mem c e4 e6 g4 g6 s' q' := ipInv_with_pmtu hinv1 snap htb_cache
    have hpb_same : Host.payload_max6 mem { s.host with now := eff } dst = Host.payload_max6 mem s.host dst := by
      simp [Host.payload_max6, Host.pmtu6_entries]
    rw [hpb_same, hpb_run, Result.ok.injEq] at hpb1_run
    subst hpb1_run
    refine ⟨s', q', hrun, hinv', fun hlt => by omega, fun _ => htb_rec,
      pBefore, pAfter, hpb_run, hpa_run, hle_pay⟩
  · have hlt_v : t.mtu.val < 1280 := by
      have : ¬ v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge
      omega
    let s' := { s with host := { s.host with now := eff } }
    have hrun : Ip.path_too_big mem s now t = ok s' := by
      rw [path_too_big_v6_eq mem s now eff _ t d htick_run hd, ite_eq_right hge]
    have hpa_run : Host.payload_max6 mem s'.host dst = ok pBefore := by
      simpa [s', Host.payload_max6, Host.pmtu6_entries] using hpb_run
    exact ⟨s', q, hrun, hinv1, fun _ => ⟨rfl, rfl, rfl⟩, fun hge' => by omega,
      pBefore, pBefore, hpb_run, hpa_run, Nat.le_refl _⟩

end IpLayerPmtu

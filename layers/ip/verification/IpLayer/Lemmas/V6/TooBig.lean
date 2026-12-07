import Ipv6Upper
import IpLayer.Lemmas.V6.Base.WalkChainEqWalkAux
import IpLayer.Lemmas.V6.Send.HostSameCore
import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Inv.IpInv.FrameTactic

/-! # Transport-validated IPv6 Path MTU updates (`Host::too_big6`, RFC 8201 4)

* `hostSameCore_pmtu`, `pathsInv_with_pmtu`, `ipInv0_with_pmtu`, `ipInv_with_pmtu`:
  the invariants hold after the IPv6 Path MTU entries change with the records.
* `host_too_big6_spec`: for a transport-validated Packet Too Big reporting `mtu`
  for `dst` at `now` with `1280 ≤ mtu`, `Host.too_big6` updates `dst`'s slot and
  matches `cachedTooBig6` (never raising the estimate). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `HostSameCore` holds with the Path MTU entries put back. -/
theorem hostSameCore_pmtu
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (hs : HostSameCore h1 h2) :
    HostSameCore h1 { h2 with pmtu6 := h1.pmtu6, has_pmtu6 := h1.has_pmtu6 } :=
  { hs with pmtu6 := rfl, has_pmtu6 := rfl }

/-- `PathsInv` holds of the records the entries stand for, whatever they are,
while they are within their bounds. -/
theorem pathsInv_with_pmtu {c : Config} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) {t : List Pmtu6} (ok : IpLayerPmtu.TableOk c.mtu.val t) :
    PathsInv c redir { st with paths := IpLayerPmtu.pmtuPaths t } :=
  ⟨hp.1, IpLayerPmtu.shape_of_table ok, hp.2.2.1, hp.2.2.2⟩

structure Pmtu6Snapshot (P : Type) where
  arena : P
  learned : Bool
  val : List Pmtu6

/-- `IpInv0` holds after the IPv6 Path MTU entries become `t` and the PMTU
records become those `t` stands for. -/
theorem ipInv0_with_pmtu
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) (t : Pmtu6Snapshot P6)
    (cache : Pmtu6Related mem { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned }
      q.pmtu6Slots c.mtu.val (IpLayerPmtu.pmtuPaths t.val)) :
    IpInv0 mem c e4 e6 g4 g6 { s with host := { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned } }
      { q with paths := { q.paths with paths := IpLayerPmtu.pmtuPaths t.val } } := by
  have cacheRead := cache
  obtain ⟨_, _, _, table, bounds⟩ := cacheRead
  have shape := table.symm ▸ IpLayerPmtu.shape_of_table bounds
  obtain ⟨routes, _, bounded⟩ := hinv.paths
  exact IpInvFrame.inv0_frame hinv [.pmtu6, .hasPmtu6] [.paths]
    (by ip_frame_same)
    (by ip_frame_same)
    (by
      ip_frame_rest
      case paths => exact ⟨routes, shape, bounded⟩
      case pmtu => exact cache)

/-- `IpInv` holds after the IPv6 Path MTU entries become `t` and the PMTU
records become those `t` stands for. -/
theorem ipInv_with_pmtu
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Pmtu6Snapshot P6)
    (cache : Pmtu6Related mem { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned }
      q.pmtu6Slots c.mtu.val (IpLayerPmtu.pmtuPaths t.val)) :
    IpInv mem c e4 e6 g4 g6 { s with host := { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned } }
      { q with paths := { q.paths with paths := IpLayerPmtu.pmtuPaths t.val } } :=
  { ipInv0_with_pmtu hinv.toIpInv0 t cache with holdNone := hinv.holdNone }

/-- `Host.too_big6` for a transport-validated destination `dst` and `mtu ≥ 1280`
updates the IPv6 path MTU table as `cachedTooBig6` allows (preserving the
`1280` floor and never raising the path estimate) and never increases the
user-visible `Host.payload_max6` limit for `dst`. -/
theorem host_too_big6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (hinv : IpInv0 mem c e4 e6 g4 g6 s q)
    (now : U64) (dst : U128) (mtu : U32) (hge : 1280 ≤ mtu.val) :
    ∃ t : Pmtu6Snapshot P6,
      Host.too_big6 mem s.host now dst mtu = ok { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned } ∧
      Pmtu6Related mem { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned }
        q.pmtu6Slots c.mtu.val (IpLayerPmtu.pmtuPaths t.val) ∧
      (∀ (k : PathKey) (sent : Bool),
        k.ipv6 = true → k.destination = natBytes 16 dst.val →
        cachedTooBig6 q.pmtu6Slots (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths now.val k mtu.val sent
          { q.paths with paths := IpLayerPmtu.pmtuPaths t.val }) ∧
      (∃ pBefore pAfter : U32,
        Host.payload_max6 mem s.host dst = ok pBefore ∧
        Host.payload_max6 mem { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned } dst = ok pAfter ∧
        pAfter.val ≤ pBefore.val) := by
  obtain ⟨hlo, _⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨entries, view, countEq, pathsEq, tableOk⟩ := hinv.pmtu
  obtain ⟨pBefore, hpb_run, hpb_val⟩ := IpLayerPmtu.payload_max6_native mem s.host entries view dst
  let count := q.pmtu6Slots
  let current := entries.val.take count
  by_cases disabled : q.pmtu6Slots = 0
  · refine ⟨⟨s.host.pmtu6, s.host.has_pmtu6, current⟩,
      IpLayerPmtu.too_big6_disabled mem s.host now dst mtu (countEq.symm.trans disabled),
      ⟨entries, view, countEq, rfl, tableOk⟩, ?_, pBefore, pBefore, hpb_run, hpb_run, Nat.le_refl _⟩
    intro k sent _ _
    have same : ({ q.paths with paths := IpLayerPmtu.pmtuPaths current } : HostPaths) = q.paths := by
      rw [← pathsEq]
    rw [same, cachedTooBig6, ite_eq_left disabled]
  · have active : 0 < s.host.path_mtu_entries.2.val := countEq ▸ Nat.pos_of_ne_zero disabled
    obtain ⟨storage, updated, a, observed⟩ :=
      IpLayerPmtu.too_big6_spec mem hinv.memLaws s.host now dst mtu
        (by rw [hinv.cfgEq]; omega) active entries view
    have size : current.length = count := by
      apply List.length_take_of_le
      change q.pmtu6Slots ≤ entries.length
      rw [countEq]
      exact view.fits
    have width : count ≤ 256 ^ 16 := by
      change q.pmtu6Slots ≤ _
      rw [countEq]
      have hv := s.host.path_mtu_entries.2.hBounds
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
    let cfg := q.cfg6 (hostOf c e4 e6 g4 g6)
    have native := hinv.pmax.mtu6_eq
    have floor := hinv.pmax.mtu6_floor
    have bounded := hinv.pmax.mtu6_le
    have positive : 0 < cfg.mtu6 := by
      change min c.mtu.val 1280 ≤ cfg.mtu6 at floor
      omega
    have estimate := observed.estimate
    dsimp only at estimate
    have hslotOf : ∀ (k : PathKey), k.destination = natBytes 16 dst.val →
        IpLayerPmtu.slotOf count k.destination = dst.val % count := by
      intro k hk
      rw [hk]
      exact IpLayerPmtu.slotOf_natBytes _ _ (by have := dst.hmax; simpa using this)
    have hrec := fun (k : PathKey) (sent : Bool) (hv6 : k.ipv6 = true) (hk : k.destination = natBytes 16 dst.val) =>
      IpLayerPmtu.too_big6_received_effective cfg
        (cfg6_pmtuPath6 c e4 e6 g4 g6 q) rfl
        floor bounded positive size (Nat.pos_of_ne_zero disabled) width pathsEq tableOk
        (k := k) hv6 now mtu hge a (by
          rw [hslotOf k hk]
          simpa only [count, current, countEq, cfg, native] using estimate) sent
    let t : Pmtu6Snapshot P6 := ⟨storage, true, updated.val.take count⟩
    have htable : ∀ (k : PathKey), k.destination = natBytes 16 dst.val →
        t.val = current.set (IpLayerPmtu.slotOf count k.destination) ⟨a, now⟩ := by
      intro k hk
      rw [hslotOf k hk]
      simp only [t, current, count, countEq, observed.table_eq]
    let k0 : PathKey := ⟨true, [], natBytes 16 dst.val, 0⟩
    have hk0 : k0.destination = natBytes 16 dst.val := rfl
    obtain ⟨pAfter, hpa_run, hpa_val⟩ :=
      IpLayerPmtu.payload_max6_native mem { s.host with pmtu6 := storage, has_pmtu6 := true } updated observed.view dst
    have hle_pay : pAfter.val ≤ pBefore.val := by
      have hidx_lt : dst.val % s.host.path_mtu_entries.2.val < (entries.val.take s.host.path_mtu_entries.2.val).length := by
        rw [List.length_take_of_le view.fits]
        exact Nat.mod_lt _ active
      have hslot1 : (IpLayerPmtu.slot (updated.val.take s.host.path_mtu_entries.2.val)
          (dst.val % s.host.path_mtu_entries.2.val)).mtu.val = a.val := by
        rw [observed.table_eq, IpLayerPmtu.slot, List.getD_eq_getElem?_getD,
          List.getElem?_set_self hidx_lt, Option.getD_some]
      dsimp only at hpb_val hpa_val
      rw [hslot1] at hpa_val
      rw [hpa_val, hpb_val]
      by_cases h0 : (IpLayerPmtu.slot (entries.val.take s.host.path_mtu_entries.2.val)
          (dst.val % s.host.path_mtu_entries.2.val)).mtu.val = 0
      · rw [ite_eq_left h0]
        split_ifs <;> omega
      · rw [ite_eq_right h0]
        have ha_eq : a.val = min mtu.val (IpLayerPmtu.slot (entries.val.take s.host.path_mtu_entries.2.val)
            (dst.val % s.host.path_mtu_entries.2.val)).mtu.val := by
          simpa [h0] using estimate
        have ha_ne : a.val ≠ 0 := by omega
        rw [ite_eq_right ha_ne]
        omega
    refine ⟨t, observed.run,
      ⟨updated, observed.view, countEq, rfl, by
        change IpLayerPmtu.TableOk _ t.val
        rw [htable k0 hk0]
        exact (hrec k0 true rfl hk0).2⟩, ?_, pBefore, pAfter, hpb_run, hpa_run, hle_pay⟩
    intro k sent hv6 hk
    rw [cachedTooBig6, ite_eq_right disabled, htable k hk]
    exact (hrec k sent hv6 hk).1

end IpLayerV6

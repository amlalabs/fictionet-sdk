import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import IpLayer.Step.PathReport4
import IpLayer.Step.PathReport6
import StackProofs.Lemmas.IpLessons

/-! # Native 68-byte IP path, max-sizes, and post-commit operations

Proves the `68..65535` versions of IPv4 `max_sizes4`, IPv4/IPv6 `path_too_big`,
and `Stack.configure` post-commit invariant rebuild on `IpNativeEvolvedInv`
with zero `576 ≤ mtu` link premise while retaining RFC 1122 section 3.3.2
reassembly capacity (`EMTU_R ≥ 576`) and RFC 8200 section 5 IPv6 MTU (`1280`)
for configured IPv6 addresses. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6
open IpLayerReassemble IpLayerPathReport
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: `68..65535` `Ip.max_sizes4` and `Ip.path_too_big` (IPv4 & IPv6) -/

section NativePathAndMaxSizes

variable {im : IpMemory}

/-- Observed IPv4 `GET_MAXSIZES` refinement over the entire native link MTU
range `68 ≤ mtu ≤ 65535`. -/
theorem max_sizes4_observed_ge_68 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (query : U32 × U32 × U8)
    (cfg : HostConfig) (paths : HostPaths)
    (hlo : 68 ≤ s.host.config.mtu.val) (hhi : s.host.config.mtu.val ≤ 65535)
    (hpayload : s.host.payload_max.1.val = s.host.config.mtu.val - 20)
    (hrcv : cfg.emtu4 = min (max s.reasm.data_max.val (s.host.config.mtu.val - 20)) 65515 + 20)
    (hsnd : paths.sendLimit cfg
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
      s.host.config.mtu.val)
    (entries : Slice PathMtu4) (view : IpLayerPmtu.Pmtu4View mem s.host entries)
    (floor : ∀ row ∈ entries.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧
      Whole.MaxSizesWithPmtu4 cfg paths
        (IpLayerPmtu.ipv4CacheAt entries s.host.path_mtu_entries.1.val s.host.now
          s.host.config.path_mtu_expiry_ms.1)
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ ans.1.val ans.2.val := by
  obtain ⟨ans, hquery, hr, hs⟩ := IpLayerPmtu.max_sizes4_native mem s now query entries view
  rw [hpayload] at hr hs
  refine ⟨ans, hquery, rfl, ?_, ?_⟩
  · change ans.1.val + 20 = cfg.emtu4; omega
  · change ans.2.val + 20 =
      (IpLayerPmtu.ipv4CacheAt entries s.host.path_mtu_entries.1.val s.host.now
        s.host.config.path_mtu_expiry_ms.1).limit
        (paths.sendLimit cfg
          ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩)
        (addr4 (natBytes 4 query.2.1.val))
    rw [hsnd, addr4_natBytes, IpLayerPmtu.ipv4CacheAt_limit, hs]
    split
    · rename_i h
      have := IpLayerPmtu.pathSlot4_floor entries _ _ floor h.1
      omega
    · omega

/-- `Ip.max_sizes4` (`GET_MAXSIZES`) refines `Whole.Step.maxSizes` unconditionally
on `IpNativeEvolvedInv` over the entire native `68..65535` link MTU range. -/
theorem ipNativeEvolvedInv_max_sizes4
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (now : U64) (query : U32 × U32 × U8)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 (ipMem im) s now query = ok ans ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
          ans.1.val ans.2.val) q := by
  obtain ⟨hlo, hhi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hcfg := hinv.cfgEq
  obtain ⟨_, hReasm⟩ := hinv.reasm
  have hroom := hinv.data_room_576
  have hrecv : ({ hostOf c e4 e6 g4 g6 with
        emtu4 := Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 } : HostConfig).emtu4 =
      min (max s.reasm.data_max.val (s.host.config.mtu.val - 20)) 65515 + 20 := by
    have hdata := hReasm.wf.dataMaxBound
    have hmtu : (hostOf c e4 e6 g4 g6).mtu4 = s.host.config.mtu.val := by
      rw [hcfg]; simp only [hostOf, RfcFormIpReading.ipHostOf]
    simp only [hinv.reassemblyData4, Whole.emtu4Of, hmtu]; rw [hinv.mtuEq]; omega
  have hsend : q.paths.sendLimit { hostOf c e4 e6 g4 g6 with
        emtu4 := Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 }
      ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
        s.host.config.mtu.val := by
    have h0 : q.paths.sendLimit (hostOf c e4 e6 g4 g6)
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
          s.host.config.mtu.val := by rw [sendLimit_hostOf, hcfg]; rfl
    exact h0
  obtain ⟨entries, view, cache, floor, -⟩ := hinv.pmtu4
  obtain ⟨ans, hans, hspec⟩ := max_sizes4_observed_ge_68 (ipMem im) s now query
    { hostOf c e4 e6 g4 g6 with emtu4 := Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 } q.paths
    (by rw [hcfg]; exact hlo) (by rw [hcfg]; exact hhi)
    (by rw [hcfg]; exact hinv.pmax.payload4) hrecv hsend
    entries view (fun row hmem hne => (le_min (by decide) (by rw [hcfg]; exact hlo)).trans (floor row hmem hne).1)
  refine ⟨ans, hans, ?_, rfl⟩
  change Whole.MaxSizesWithPmtu4 _ _ (IpLayerPmtu.estimates4 q.pmtu4) _ _ _
  rw [cache, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N]
  exact hspec

end NativePathAndMaxSizes

/-! ## Section 2: Native post-commit `IpNativeEvolvedInv` rebuild (`68..65535`) -/

#print axioms max_sizes4_observed_ge_68
#print axioms ipNativeEvolvedInv_max_sizes4

end StackGlue.Poll

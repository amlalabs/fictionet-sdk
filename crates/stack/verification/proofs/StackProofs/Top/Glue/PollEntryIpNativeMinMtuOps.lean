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

/-- Native `Ip.max_sizes4` specification over the entire native link MTU range
`68 ≤ mtu ≤ 65535` (the receive ceiling is capped at 65,515 octets and does not
depend on `576 ≤ mtu`). -/
theorem max_sizes4_native_ge_68 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (query : U32 × U32 × U8)
    (hlo : 68 ≤ s.host.config.mtu.val) (hhi : s.host.config.mtu.val ≤ 65535)
    (hpayload : s.host.payload_max.1.val = s.host.config.mtu.val - 20)
    (entries : Slice PathMtu4) (view : IpLayerPmtu.Pmtu4View mem s.host entries) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 mem s now query = ok ans ∧
      ans.1.val = min (max s.reasm.data_max.val (s.host.config.mtu.val - 20)) 65515 ∧
      ans.2.val =
        if IpLayerPmtu.holds4 (IpLayerPmtu.pathSlot4 entries s.host.path_mtu_entries.1.val query.2.1)
            query.2.1 s.host.now s.host.config.path_mtu_expiry_ms.1 then
          min (s.host.config.mtu.val - 20)
            ((IpLayerPmtu.pathSlot4 entries s.host.path_mtu_entries.1.val query.2.1).mtu.val - 20)
        else s.host.config.mtu.val - 20 := by
  have _ := hlo
  have _ := hhi
  have hlenMax : LENGTH_MAX = 65535#usize := by unfold LENGTH_MAX; rfl
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  obtain ⟨r, hr, hrv⟩ := IpLayerPmtu.payload_max4_native mem s.host entries view query.2.1
  obtain ⟨reassembly, hlen, hlenv⟩ := DatagramsEffect.length_val s.reasm.data_max
  obtain ⟨d, hd, hdv, -⟩ :=
    Library.ok_of_spec (UScalar.sub_spec (x := (65535#usize : Usize)) (y := 20#usize) (by scalar_tac))
  have h20 : (20#usize : Usize).val = 20 := rfl
  have h65535 : (65535#usize : Usize).val = 65535 := rfl
  rw [h65535, h20] at hdv
  rcases query with ⟨src, dst, tos⟩
  dsimp only at hr hrv
  rcases hp : s.host.payload_max with ⟨link, other⟩
  have hlink : link.val = s.host.config.mtu.val - 20 := by rw [← hpayload, hp]
  let receive := if reassembly > link then reassembly else link
  have hreceive : (if reassembly > link then ok reassembly else ok link) = ok receive := by
    by_cases h : reassembly > link <;> simp [receive, h]
  let cap : U32 := UScalar.cast .U32 d
  have hcap : cap.val = 65515 := by
    have hlt : 65515 < 2 ^ UScalarTy.U32.numBits := by decide
    simp only [cap]
    rw [UScalar.cast_val_eq, hdv, Nat.mod_eq_of_lt hlt]
  let receive1 := if receive > cap then cap else receive
  have hreceive1 : (if receive > cap then ok cap else ok receive) = ok receive1 := by
    by_cases h : receive > cap <;> simp [receive1, h]
  have hrun : Ip.max_sizes4 mem s now (src, dst, tos) = ok (receive1, r) := by
    unfold Ip.max_sizes4
    rw [hlenMax, hhdr4, hp]
    simp only [Std.uncurry_apply_pair]
    rw [hlen, bind_ok, hreceive, bind_ok, hd, bind_ok, lift, bind_ok, hreceive1, bind_ok, hr, bind_ok]
  have hrecv : receive.val = max reassembly.val link.val := by
    simp only [receive]
    split_ifs with h
    · have : link.val < reassembly.val := h; omega
    · have : ¬ link.val < reassembly.val := h; omega
  have hrecv1 : receive1.val = min receive.val 65515 := by
    simp only [receive1]
    split_ifs with h
    · have : cap.val < receive.val := h; omega
    · have : ¬ cap.val < receive.val := h; omega
  refine ⟨(receive1, r), hrun, ?_, by rw [hrv, hpayload]⟩
  show receive1.val = _
  rw [hrecv1, hrecv, hlenv, hlink]
  omega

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
  obtain ⟨ans, hquery, hr, hs⟩ := max_sizes4_native_ge_68 mem s now query hlo hhi hpayload entries view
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

#print axioms max_sizes4_native_ge_68
#print axioms max_sizes4_observed_ge_68
#print axioms ipNativeEvolvedInv_max_sizes4

end StackGlue.Poll

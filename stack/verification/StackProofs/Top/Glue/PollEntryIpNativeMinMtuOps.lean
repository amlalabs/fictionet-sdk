import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import StackProofs.Top.Glue.PollEntryIpConfiguredPathCalls

/-! # Native 68-byte IP path, max-sizes, and post-commit operations

Proves the `68..65535` versions of IPv4 `max_sizes4`, IPv4/IPv6 `path_too_big`,
and `Stack.configure` post-commit invariant rebuild on `IpNativeEvolvedInv`
with zero `576 ≤ mtu` link premise while retaining RFC 1122 section 3.3.2
reassembly capacity (`EMTU_R ≥ 576`) and RFC 8200 section 5 IPv6 MTU (`1280`)
for configured IPv6 addresses. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6
open IpLayerReassemble IpLayerPathReport
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: `68..65535` `Ip.max_sizes4` and `Ip.path_too_big` (IPv4 & IPv6) -/

section NativePathAndMaxSizes

variable {R MB : Usize}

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
  obtain ⟨reassembly, hlen, hlenv⟩ := IpLayerDatagramLength.length_val s.reasm.data_max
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
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (query : U32 × U32 × U8)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 (ipMem R MB) s now query = ok ans ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
          ans.1.val ans.2.val) q := by
  obtain ⟨hlo, hhi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hcfg := hinv.cfgEq
  obtain ⟨_, _, hReasm⟩ := hinv.reasm
  have hroom := hinv.data_room_576
  have hrecv : ({ hostOf c e4 e6 g4 g6 with
        emtu4 := Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 } : HostConfig).emtu4 =
      min (max s.reasm.data_max.val (s.host.config.mtu.val - 20)) 65515 + 20 := by
    have hdata := hReasm.wf.dataMaxBound
    have hmtu : (hostOf c e4 e6 g4 g6).mtu4 = s.host.config.mtu.val := by
      rw [hcfg]; simp only [hostOf, RfcFormIpReading.ipHostOf]
    simp only [hinv.reassemblyData4, Whole.emtu4Of, hmtu]; rw [hcfg]; omega
  have hsend : q.paths.sendLimit { hostOf c e4 e6 g4 g6 with
        emtu4 := Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 }
      ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
        s.host.config.mtu.val := by
    have h0 : q.paths.sendLimit (hostOf c e4 e6 g4 g6)
        ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ =
          s.host.config.mtu.val := by rw [sendLimit_hostOf, hcfg]; rfl
    exact h0
  obtain ⟨entries, view, cache, floor, -⟩ := hinv.pmtu4
  obtain ⟨ans, hans, hspec⟩ := max_sizes4_observed_ge_68 (ipMem R MB) s now query
    { hostOf c e4 e6 g4 g6 with emtu4 := Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 } q.paths
    (by rw [hcfg]; exact hlo) (by rw [hcfg]; exact hhi)
    (by rw [hcfg]; exact hinv.pmax.payload4) hrecv hsend
    entries view (fun row hmem hne => (floor row hmem hne).1)
  refine ⟨ans, hans, ?_, rfl⟩
  change Whole.MaxSizesWithPmtu4 _ _ (IpLayerPmtu.estimates4 q.pmtu4) _ _ _
  rw [cache, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N]
  exact hspec

/-- IPv4 `Ip.path_too_big` refines `Whole.Step.pathTooBig` and preserves
`IpNativeEvolvedInv` unconditionally over the entire native `68..65535` link MTU range. -/
theorem ipNativeEvolvedInv_path_report_v4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (t : fictionet_interface_datagrams.TooBig) (d : Array U8 4#usize)
    (hd : t.destination = .V4 d)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hnow : min now.val (U64.max - 1) ≤ s.host.now.val) :
    ∃ s' q', Ip.path_too_big (ipMem R MB) s now t = ok s' ∧ s'.host.now = s.host.now ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.pathTooBig s.host.now.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged := by
  have hrun := path_too_big_v4_unfold (ipMem R MB) s now t d hd hnow
  have hcfg := hinv.cfgEq
  obtain ⟨hmtuLo, hmtuHi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hexp4 : 600000 ≤ s.host.config.path_mtu_expiry_ms.1.val := by rw [hcfg]; exact hinv.expiry4Min
  have hpay : s.host.payload_max.1.val = s.host.config.mtu.val - 20 := by
    rw [hcfg]; exact hinv.pmax.payload4
  obtain ⟨entries, view, est, floor, times⟩ := hinv.pmtu4
  rw [aged] at est times
  have est0 : IpLayerPmtu.estimates4 q.pmtu4 =
      IpLayerPmtu.ipv4CacheAt entries s.host.path_mtu_entries.1.val s.host.now
        s.host.config.path_mtu_expiry_ms.1 := by
    rw [IpLayerPmtu.ipv4CacheAt_eq_N]; exact est
  set dst := core.num.U32.from_be_bytes d
  obtain ⟨p, learned, updated, hlower, view', cacheEq', bounds', -, htimes, hrows⟩ :=
    lower_path_observed (ipMem R MB) hinv.memLaws s.host dst t s.host.config.mtu.val
      (by rw [hcfg]; exact hmtuLo) (by rw [hcfg]; exact hmtuHi) hpay (by omega) entries view
      (fun row hm hne => floor row (List.mem_of_mem_take hm) hne)
  let c4 : Whole.Pmtu4Cache :=
    if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
    then q.pmtu4.learnAt s.host.config.mtu.val dst.bv (t.mtu.val % 65536) t.quoted.1.val t.quoted.2.val
      s.host.now.val
    else q.pmtu4
  have hr6 : (RfcFormIpReading.ipReportOf t).ipv6 = false := by simp [RfcFormIpReading.ipReportOf, hd]
  have hrm : (RfcFormIpReading.ipReportOf t).mtu = t.mtu.val % 65536 := by simp [RfcFormIpReading.ipReportOf, hd]
  have haddr : addr4 (RfcFormIpReading.ipReportOf t).destination = dst.bv := by
    simp only [RfcFormIpReading.ipReportOf, hd, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
    rw [← u32_from_be_bytes_wire d, addr4_natBytes]
  have hmtu4 : (hostOf c e4 e6 g4 g6).mtu4 = s.host.config.mtu.val := by rw [hcfg]; rfl
  refine ⟨{ s with host := { s.host with pmtu4 := p, has_pmtu4 := learned } },
    { q with paths := q.paths, pmtu4 := c4 }, by rw [hrun, hlower, bind_ok], rfl, ?_, ?_, rfl, rfl⟩
  · refine ⟨q.paths, c4, ?_, rfl⟩
    unfold Whole.PathReported; rw [hr6]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rw [haddr, hmtu4, hrm]
    by_cases hu : dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
    · rw [ite_eq_left (show Whole.unicast4 dst.bv from hu)]; exact ite_eq_left hu
    · rw [ite_eq_right (show ¬ Whole.unicast4 dst.bv from hu)]; exact ite_eq_right hu
  · refine { hinv with
      pmax := hinv.pmax.frame rfl rfl rfl
      routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
      pmtu4 := ⟨updated, view', ?_, ?_, ?_⟩ }
    · show IpLayerPmtu.estimates4 c4 =
        IpLayerPmtu.ipv4CacheAtN updated s.host.path_mtu_entries.1.val q.aged s.host.config.path_mtu_expiry_ms.1
      rw [aged, ← IpLayerPmtu.ipv4CacheAt_eq_N, cacheEq']
      by_cases hu : dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
      · show IpLayerPmtu.estimates4 (if _ then _ else _) = _
        rw [ite_eq_left hu, ite_eq_left hu, IpLayerPmtu.estimates4_learnAt, est0]
      · show IpLayerPmtu.estimates4 (if _ then _ else _) = _
        rw [ite_eq_right hu, ite_eq_right hu, est0]
    · intro row hrow hne
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hrow
      by_cases hic : i < s.host.path_mtu_entries.1.val
      · by_cases hslot : i = dst.val % s.host.path_mtu_entries.1.val
        · have hin : row ∈ updated.val.take s.host.path_mtu_entries.1.val := by
            apply List.mem_of_getElem?; rw [List.getElem?_take_of_lt hic]; exact hi
          exact bounds' row hin hne
        · rw [hrows i (Or.inr hslot)] at hi; exact floor row (List.mem_of_getElem? hi) hne
      · rw [hrows i (Or.inl (by omega))] at hi; exact floor row (List.mem_of_getElem? hi) hne
    · show IpLayerPmtu.Times4 updated s.host.path_mtu_entries.1.val q.aged s.host.config.path_mtu_expiry_ms.1 c4
      rw [aged]; exact htimes hexp4 q.pmtu4 est0 times

/-- IPv6 `Ip.path_too_big` refines `Whole.Step.pathTooBig` and preserves
`IpNativeEvolvedInv` unconditionally over the entire native `68..65535` link MTU range. -/
theorem ipNativeEvolvedInv_path_report_v6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (t : fictionet_interface_datagrams.TooBig) (d : Array U8 16#usize)
    (hd : t.destination = .V6 d)
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hnow : min now.val (U64.max - 1) ≤ s.host.now.val) :
    ∃ s' q', Ip.path_too_big (ipMem R MB) s now t = ok s' ∧ s'.host.now = s.host.now ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.pathTooBig s.host.now.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged := by
  have hrun := path_too_big_v6_unfold (ipMem R MB) s now t d hd hnow
  have hcfg := hinv.cfgEq
  have hmtuLo := (nativeConfigOk_mtu4_ge_68 hinv.cfgOk).1
  have hmtuHi := hinv.cfgOk.mtu_le
  have hexp6 : 0 < s.host.config.path_mtu_expiry_ms.2.val := by
    have := hinv.expiry6Min; rw [← hcfg] at this; omega
  have floor := hinv.pmax.mtu6_floor
  have bounded := hinv.pmax.mtu6_le
  have hmtu6 := hinv.pmax.mtu6_eq
  obtain ⟨entries, view, sameCount, records, bounds⟩ := hinv.pmtu
  rw [sameCount, aged] at records; rw [sameCount] at bounds
  have hkd0 : (Whole.reportKey6 (RfcFormIpReading.ipReportOf t)).destination =
      natBytes 16 (core.num.U128.from_be_bytes d).val := by
    simp only [Whole.reportKey6, RfcFormIpReading.ipReportOf, hd, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire]
    exact (u128_from_be_bytes_wire d).symm
  have hr6 : (RfcFormIpReading.ipReportOf t).ipv6 = true := by simp [RfcFormIpReading.ipReportOf, hd]
  have hrm : (RfcFormIpReading.ipReportOf t).mtu = t.mtu.val := by simp [RfcFormIpReading.ipReportOf, hd]
  set dst := core.num.U128.from_be_bytes d
  set rep := RfcFormIpReading.ipReportOf t
  set k := Whole.reportKey6 rep
  set cfg := q.cfg6 (hostOf c e4 e6 g4 g6)
  have hkd : k.destination = natBytes 16 dst.val := hkd0
  have hk6 : k.ipv6 = true := rfl
  set count := s.host.path_mtu_entries.2.val
  set expiry := s.host.config.path_mtu_expiry_ms.2
  set tbl := entries.val.take count
  set tH := IpLayerPmtu.held6 s.host.now.val expiry tbl
  have records' : q.paths.paths = IpLayerPmtu.pmtuPaths tH := records
  have hlenTbl : tbl.length = count := by rw [List.length_take, Nat.min_eq_left view.fits]
  have size' : tH.length = q.pmtu6Slots := by rw [IpLayerPmtu.held6_length, hlenTbl, sameCount]
  have width : q.pmtu6Slots ≤ 256 ^ 16 := by
    have hv := s.host.path_mtu_entries.2.hBounds; rw [sameCount]
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  have hdisc : cfg.discover6 = true := rfl
  have hpath : cfg.pmtuPath6 = Whole.pmtuPath6For q.pmtu6Slots := cfg6_pmtuPath6 c e4 e6 g4 g6 q
  have boundsC : IpLayerPmtu.TableOk s.host.config.mtu.val tbl := by rw [hcfg]; exact bounds
  have hslotOf : IpLayerPmtu.slotOf q.pmtu6Slots k.destination = dst.val % count := by
    rw [hkd, IpLayerPmtu.slotOf_natBytes _ _ (by have := dst.hmax; simpa using this), sameCount]
  have hest : 0 < count → q.paths.estimate cfg k = IpLayerPmtu.activeEstimate6 s.host entries s.host.now dst := by
    intro hpos
    have hpos' : 0 < q.pmtu6Slots := by rw [sameCount]; exact hpos
    rw [(IpLayerPmtu.estimate_entry cfg hpath hdisc size' hpos' width records' hk6).1, hslotOf]
    have hsl := IpLayerPmtu.slot_held6 s.host.now expiry tbl (dst.val % count)
    change IpLayerPmtu.slot tH (dst.val % count) = _ at hsl
    rw [hsl]; unfold IpLayerPmtu.activeEstimate6; dsimp only
    by_cases holds : IpLayerPmtu.holds6Spec (IpLayerPmtu.slot tbl (dst.val % count)) s.host.now expiry
    · simp only [holds, ↓reduceIte, holds.1]; exact (ite_eq_left holds).symm
    · simp only [holds, ↓reduceIte]
      refine Eq.trans ?_ (ite_eq_right holds).symm
      simpa [IpLayerPmtu.none6] using hmtu6
  have keepRep : t.mtu.val < 1280 ∨ q.pmtu6Slots = 0 ∨ q.paths.estimate cfg k ≤ t.mtu.val →
      Whole.PathReported (hostOf c e4 e6 g4 g6) ipChoices q s.host.now.val rep q.paths q.pmtu4 := by
    intro hcase
    unfold Whole.PathReported; rw [ite_eq_left hr6]; refine ⟨rfl, ?_⟩
    by_cases hle : q.paths.estimate cfg k ≤ t.mtu.val
    · rw [ite_eq_left ⟨rfl, by rw [hrm]; exact hle⟩]
    · rw [ite_eq_right (fun h => hle (by rw [← hrm]; exact h.2))]
      unfold Whole.cachedTooBig6
      by_cases hz : q.pmtu6Slots = 0
      · rw [ite_eq_left hz]
      · rw [ite_eq_right hz]
        have hsmall : t.mtu.val < 1280 := by
          rcases hcase with h | h | h
          · exact h
          · exact absurd h hz
          · exact absurd h hle
        unfold TooBigReceived6; rw [ite_eq_right (fun h => by rw [hrm] at h; omega)]
  have keep : t.mtu.val < 1280 ∨ q.pmtu6Slots = 0 ∨ q.paths.estimate cfg k ≤ t.mtu.val →
      Ip.path_too_big (ipMem R MB) s now t = ok { s with host := s.host } →
      ∃ s' q', Ip.path_too_big (ipMem R MB) s now t = ok s' ∧ s'.host.now = s.host.now ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.pathTooBig s.host.now.val rep) q' ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged :=
    fun hcase hok => ⟨{ s with host := s.host }, { q with paths := q.paths, pmtu4 := q.pmtu4 },
      hok, rfl, ⟨q.paths, q.pmtu4, keepRep hcase, rfl⟩, hinv, rfl, rfl⟩
  by_cases hge : UScalar.cast .Usize t.mtu >= v6.MTU_MIN
  · have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
    have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
    have hge_v : 1280 ≤ t.mtu.val := by have : v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge; omega
    have hmtu32 : s.host.config.mtu.val < 2 ^ 32 := by rw [hcfg]; omega
    have hmtu6Le : IpLayerPmtu.hostMtu6 s.host ≤ s.host.config.mtu.val := by rw [hcfg, ← hmtu6]; exact bounded
    obtain ⟨out, updated, htb_run, hframe, view', tbl', hlow, -, hkeep, -⟩ :=
      host_too_big6_spec (ipMem R MB) hinv.memLaws s.host dst t.mtu hmtu32 hmtu6Le
        hge_v hexp6 entries view boundsC
    rw [ite_eq_left hge, htb_run, bind_ok] at hrun
    by_cases hlt : 0 < count ∧ t.mtu.val < IpLayerPmtu.activeEstimate6 s.host entries s.host.now dst
    · obtain ⟨_, htake⟩ := hlow hlt.1 hlt.2
      obtain ⟨p6, b6, rfl⟩ : ∃ p b, out = { s.host with pmtu6 := p, has_pmtu6 := b } := ⟨_, _, hframe⟩
      let x : Pmtu6 := ⟨t.mtu, s.host.now⟩
      have hpos' : 0 < q.pmtu6Slots := by rw [sameCount]; exact hlt.1
      have hestLt : t.mtu.val < q.paths.estimate cfg k := by rw [hest hlt.1]; exact hlt.2
      have hE := (IpLayerPmtu.estimate_entry cfg hpath hdisc size' hpos' width records' hk6).1
      obtain ⟨hrecv, hok'⟩ := IpLayerPmtu.too_big6_received_effective cfg hpath hdisc floor bounded
        (by omega) size' hpos' width records' (tableOk_held6 bounds) hk6 s.host.now t.mtu hge_v t.mtu
        (by rw [← hE]; omega) true
      let P : HostPaths :=
        { q.paths with paths := IpLayerPmtu.pmtuPaths (tH.set (IpLayerPmtu.slotOf q.pmtu6Slots k.destination) x) }
      have hrep : Whole.PathReported (hostOf c e4 e6 g4 g6) ipChoices q s.host.now.val rep P q.pmtu4 := by
        unfold Whole.PathReported; rw [ite_eq_left hr6]; refine ⟨rfl, ?_⟩
        rw [ite_eq_right (fun h => absurd h.2 (by rw [hrm]; exact Nat.not_le.mpr hestLt))]
        unfold Whole.cachedTooBig6; rw [ite_eq_right (by omega), hrm]; exact hrecv
      have hx : x.mtu.val ≠ 0 ∧ s.host.now.val - x.too_big_at.val < expiry.val :=
        ⟨by show t.mtu.val ≠ 0; omega, by show s.host.now.val - s.host.now.val < expiry.val; omega⟩
      have hinv' : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6
          { s with host := { s.host with pmtu6 := p6, has_pmtu6 := b6 } }
          { q with paths := P, pmtu4 := q.pmtu4 } :=
        { hinv with
          pmax := hinv.pmax.frame rfl rfl rfl
          routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
          paths := ⟨hinv.paths.1, IpLayerPmtu.shape_of_table hok', hinv.paths.2.2.1, hinv.paths.2.2.2⟩
          pmtu := ⟨updated, view', sameCount, by
            show IpLayerPmtu.pmtuPaths (tH.set (IpLayerPmtu.slotOf q.pmtu6Slots k.destination) x) =
              IpLayerPmtu.pmtuPaths (IpLayerPmtu.held6 q.aged expiry (updated.val.take q.pmtu6Slots))
            rw [hslotOf, sameCount, htake, aged, held6_set _ _ _ hx],
            by show IpLayerPmtu.TableOk c.mtu.val (updated.val.take q.pmtu6Slots); rw [sameCount, ← hcfg]; exact tbl'⟩ }
      exact ⟨_, _, hrun, rfl, ⟨P, q.pmtu4, hrep, rfl⟩, hinv', rfl, rfl⟩
    · have hcase : t.mtu.val < 1280 ∨ q.pmtu6Slots = 0 ∨ q.paths.estimate cfg k ≤ t.mtu.val := by
        by_cases hz : count = 0
        · exact Or.inr (Or.inl (by rw [sameCount]; exact hz))
        · refine Or.inr (Or.inr ?_); rw [hest (Nat.pos_of_ne_zero hz)]
          exact Nat.le_of_not_gt (fun h => hlt ⟨Nat.pos_of_ne_zero hz, h⟩)
      have hdisj : s.host.path_mtu_entries.2.val = 0 ∨
          IpLayerPmtu.activeEstimate6 s.host entries s.host.now dst ≤ t.mtu.val := by
        by_cases hz : count = 0
        · exact Or.inl hz
        · exact Or.inr (Nat.le_of_not_gt (fun h => hlt ⟨Nat.pos_of_ne_zero hz, h⟩))
      obtain ⟨hout, -⟩ := hkeep hdisj; rw [hout] at hrun; exact keep hcase hrun
  · have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
    have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
    have hlt_v : t.mtu.val < 1280 := by have : ¬ v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge; omega
    rw [ite_eq_right hge] at hrun; exact keep (Or.inl hlt_v) hrun

end NativePathAndMaxSizes

/-! ## Section 2: Native post-commit `IpNativeEvolvedInv` rebuild (`68..65535`) -/

section NativePostCommit

variable {R MB : Usize}

/-- Native post-commit snapshot matching `IpConfiguredPostCommit` down to the
68-byte link MTU floor (`IpNativeLiveBounds` instead of `IpLiveBounds`). -/
structure IpNativePostCommit
    (before : Stack R MB) (addrs6 : Array Cidr6 8#usize) (addrs6_len : Usize)
    (routing : Routing) (out : Stack R MB) : Prop where
  aux : IpConfigAuxPreserved before.ip out.ip
  bounds : IpNativeLiveBounds out.ip
  configEq : out.ip.host.config =
    { before.ip.host.config with
      gateway4 := routing.gateway4
      gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
  v4Ok : ∀ e ∈ liveAddrs4 out.ip, Addr4Ok (liveAddrs4 out.ip) e
  v6Empty : out.ip.host.v6_len = 0#usize
  liveAddrs6Empty : liveAddrs6 out.ip = []
  gateway4Eq : liveGateway4 out.ip = routing.gateway4
  gateway6Eq : liveGateway6 out.ip = IpLayerSix.gatewayOf out.ip.host.six
  sixLenEq : out.ip.host.six.len.val = min addrs6_len.val 8
  sixGatewayEq : out.ip.host.six.gateway = routing.gateway6
  sixChangesEq : out.ip.host.six.changes = core.num.U64.wrapping_add before.ip.host.six.changes 1#u64
  sixAddrsEq : out.ip.host.six.addresses.val.take out.ip.host.six.len.val =
    addrs6.val.take out.ip.host.six.len.val
  sixAssignedFalse : out.ip.host.six.assigned.val.take out.ip.host.six.len.val =
    List.replicate out.ip.host.six.len.val false
  sixDeprecatedFalse : out.ip.host.six.deprecated.val.take out.ip.host.six.len.val =
    List.replicate out.ip.host.six.len.val false
  sixValid : ∀ e ∈ out.ip.host.six.addresses.val.take out.ip.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  routes4LenEq : out.ip.host.routes4_len.val =
    min routing.routes4_len.val (min 8 before.ip.host.route_limits.1.val)
  routes6LenEq : out.ip.host.routes6_len.val =
    min routing.routes6_len.val (min 8 before.ip.host.route_limits.2.val)
  routes4Eq : liveRoutes4 out.ip = routing.routes4.val.take out.ip.host.routes4_len.val
  routes6Eq : liveRoutes6 out.ip = routing.routes6.val.take out.ip.host.routes6_len.val
  redirect4Cleared : out.ip.host.redirect4_set = false ∧ out.ip.host.redirect4_gw = 0#u32
  last4Cleared : out.ip.host.last4 = (0#u32, none)
  last6Cleared : out.ip.host.last6 = (0#u128, 0#u128, none) ∧
    out.ip.host.last6_until = core.num.U64.MAX
  pmtu4Cleared : out.ip.host.has_pmtu4 = false ∧ ∀ row ∈ out.ip.host.pmtu4.val, row = NO_PMTU4
  payloadMax4 : out.ip.host.payload_max.1.val = before.ip.host.config.mtu.val - 20
  payloadMax6 : out.ip.host.payload_max.2.val = min (IpLayerPmtu.hostMtu6 before.ip.host - 40) 65535

theorem IpConfiguredPostCommit.toNativeOfFloor
    {floor : Nat} {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize}
    {routing : Routing} (post : IpConfiguredPostCommit before addrs6 addrs6_len routing out floor)
    (floorBound : 68 ≤ floor) :
    IpNativePostCommit before addrs6 addrs6_len routing out where
  aux := post.aux; bounds := post.bounds.toNativeOfFloor floorBound; configEq := post.configEq
  v4Ok := post.v4Ok; v6Empty := post.v6Empty; liveAddrs6Empty := post.liveAddrs6Empty
  gateway4Eq := post.gateway4Eq; gateway6Eq := post.gateway6Eq; sixLenEq := post.sixLenEq
  sixGatewayEq := post.sixGatewayEq; sixChangesEq := post.sixChangesEq
  sixAddrsEq := post.sixAddrsEq; sixAssignedFalse := post.sixAssignedFalse
  sixDeprecatedFalse := post.sixDeprecatedFalse; sixValid := post.sixValid
  routes4LenEq := post.routes4LenEq; routes6LenEq := post.routes6LenEq
  routes4Eq := post.routes4Eq; routes6Eq := post.routes6Eq
  redirect4Cleared := post.redirect4Cleared; last4Cleared := post.last4Cleared
  last6Cleared := post.last6Cleared; pmtu4Cleared := post.pmtu4Cleared
  payloadMax4 := post.payloadMax4; payloadMax6 := post.payloadMax6

theorem IpConfiguredPostCommit.toNative
    {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize}
    {routing : Routing} (post : IpConfiguredPostCommit before addrs6 addrs6_len routing out) :
    IpNativePostCommit before addrs6 addrs6_len routing out :=
  post.toNativeOfFloor (by decide)

/-- Post-commit `IpNativeEvolvedInv` rebuild over the entire native `68..65535`
link MTU range, preserving `NativeConfigOk`, RFC 1122 section 3.3.2 `dataRoom`,
and RFC 8200 section 5 `1280` IPv6 floor for configured IPv6 addresses. -/
theorem ipNativeEvolvedInv_post_commit_rebuild
    {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize}
    {routing : Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State}
    (hPrev : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 before.ip q)
    (post : IpNativePostCommit before addrs6 addrs6_len routing out)
    (hOwedOut : Owes (ipMem R MB) out.ip.host.icmp
      (q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) []))) :
    let c' : Config :=
      { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    let q' : Whole.State :=
      { q with
        paths := { q.paths with routes := [] }
        owed := q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])
        pmtu4 := ⟨q.pmtu4.count, fun _ => none, fun _ => none, fun _ => false⟩
        six := ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway,
          routerOf out.ip.host.six.router⟩ }
    IpNativeEvolvedInv c' (liveAddrs4 out.ip) [] (liveRoutes4 out.ip) (liveRoutes6 out.ip) g4 g6 out.ip q' := by
  intro c' q'
  have hAux := post.aux
  have hCfgEq : out.ip.host.config = c' := by rw [post.configEq, hPrev.cfgEq]
  have hCfg6Eq : (q'.cfg6 (hostOf c' (liveAddrs4 out.ip) [] g4 g6)).mtu6 =
      (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 := by
    dsimp only [q', Whole.State.cfg6, HostConfig.withLinkMtu6]
    cases q.linkMtu6 <;> simp [hostOf, RfcFormIpReading.ipHostOf, c']
  have hP4View : IpLayerPmtu.Pmtu4View (ipMem R MB) out.ip.host out.ip.host.pmtu4.to_slice := by
    obtain ⟨entries0, view0, _, _, _⟩ := hPrev.pmtu4
    have hLenEq : out.ip.host.pmtu4.to_slice.length = entries0.length := by
      have : entries0 = before.ip.host.pmtu4.to_slice := Result.ok_injective view0.read.symm
      subst this; simp [Array.to_slice, Slice.length]
    refine ⟨rfl, by rw [hAux.pathMtuEntriesEq, hLenEq]; exact view0.fits,
      by simp [post.pmtu4Cleared.1], fun _ row hmem => by
        have hno := post.pmtu4Cleared.2 row
          (by simpa only [Array.val_to_slice] using List.mem_of_mem_take hmem)
        simp [hno, NO_PMTU4]⟩
  have hP4Count : q.pmtu4.count = out.ip.host.path_mtu_entries.1.val := by
    obtain ⟨_, _, hest, _, _⟩ := hPrev.pmtu4
    simpa [IpLayerPmtu.estimates4, IpLayerPmtu.ipv4CacheAtN, hAux.pathMtuEntriesEq] using
      congrArg Whole.Pmtu4Cache.count hest
  have hNowEq : out.ip.host.now = before.ip.host.now := hAux.stable.2.2.2.2.1
  have hMtu : c'.mtu = c.mtu := rfl
  have hPmtuExp : c'.path_mtu_expiry_ms = c.path_mtu_expiry_ms := rfl
  have hMtuLo : 68 ≤ c'.mtu.val := by rw [hMtu]; exact (nativeConfigOk_mtu4_ge_68 hPrev.cfgOk).1
  have hOwedWire' : ∀ f ∈ q'.owed, f.bytes.length ≤ c'.mtu.val ∧ f.tos = 0 := by
    intro f hf
    obtain ⟨a, ha, hSurv⟩ := List.mem_filterMap.mp hf
    have haW := hPrev.owedWire a ha
    by_cases hFam : a.nextHop.length = 4
    · simp only [IpLayerDropTo.revalidate_frame6, hFam, ↓reduceIte, Option.some.injEq] at hSurv
      subst hSurv; exact haW
    · by_cases hV6 : 40 ≤ a.bytes.length ∧ v6Version a.bytes = 6
      · simp only [IpLayerDropTo.revalidate_frame6, hFam, hV6, and_self, ↓reduceIte] at hSurv
        split at hSurv
        · cases hSel : hop6Of (liveGateway6 out.ip) [] ⟨BitVec.ofNat 128 (v6Dst a.bytes)⟩ with
          | none => simp [hSel] at hSurv
          | some hop =>
            simp only [hSel, Option.map_some, Option.some.injEq] at hSurv; subst hSurv; exact haW
        · cases hSurv
      · simp [IpLayerDropTo.revalidate_frame6, hFam, hV6] at hSurv
  have hSixAsNil : q'.six.assigned = [] := by
    have hAllF : ∀ e ∈ configuredOf out.ip.host.six, e.assigned = false := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      have hmem := (List.of_mem_zip (List.of_mem_zip hp).2).1
      rw [post.sixAssignedFalse, List.mem_replicate] at hmem; exact hmem.2
    have hf1 : (configuredOf out.ip.host.six).filter (fun e => e.assigned && !e.deprecated) = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by simp [hAllF e he]
    have hf2 : (configuredOf out.ip.host.six).filter (fun e => e.assigned && e.deprecated) = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by simp [hAllF e he]
    simp [q', Whole.Six.assigned, hf1, hf2]
  exact {
    memLaws := hPrev.memLaws, cfgEq := hCfgEq
    cfgOk := {
      mtu_ge := by simpa using hMtuLo, mtu_le := hPrev.cfgOk.mtu_le
      hop_limit_pos := hPrev.cfgOk.hop_limit_pos
      reassembly_timeout_pos := hPrev.cfgOk.reassembly_timeout_pos
      any_ip_off := hPrev.cfgOk.any_ip_off, addrs4_ok := post.v4Ok
      addrs6_ok := fun _ hm => by cases hm
      groups4_ok := hPrev.cfgOk.groups4_ok, groups6_ok := hPrev.cfgOk.groups6_ok }
    pmax := {
      payload4 := by rw [post.payloadMax4, hPrev.cfgEq]
      payload6 := by rw [post.payloadMax6, hCfg6Eq, hPrev.pmax.mtu6_eq]
      mtu6_eq := by rw [hCfg6Eq, hAux.hostMtu6Eq]; exact hPrev.pmax.mtu6_eq
      mtu6_floor := by rw [hCfg6Eq]; exact hPrev.pmax.mtu6_floor
      mtu6_le := by rw [hCfg6Eq]; exact hPrev.pmax.mtu6_le }
    addr4 := ⟨out.ip.host.v4.to_slice, rfl, by simpa [Array.to_slice, Slice.length] using post.bounds.v4Len,
      by simp only [Array.val_to_slice, liveAddrs4]⟩
    addr6 := ⟨out.ip.host.v6.to_slice, rfl, by simpa [Array.to_slice, Slice.length] using post.bounds.v6Len,
      by simp only [Array.val_to_slice, post.v6Empty]; rfl⟩
    groups4Len := by rw [hAux.groups4LenEq]; exact hPrev.groups4Len
    groups4Take := by rw [hAux.groups4Eq, hAux.groups4LenEq]; exact hPrev.groups4Take
    groups6Len := by rw [hAux.groups6LenEq]; exact hPrev.groups6Len
    groups6Take := by rw [hAux.groups6Eq, hAux.groups6LenEq]; exact hPrev.groups6Take
    last4 := fun _ _ h => by rw [post.last4Cleared] at h; cases h
    last4Redir := fun h => by rw [post.redirect4Cleared.1] at h; cases h
    redirGateway := fun h => by rw [post.redirect4Cleared.1] at h; cases h
    routeCache := IpConfiguredRouteCache.of_cleared post.last4Cleared post.last6Cleared.1
    reasm := by
      obtain ⟨rCfg, hTo, hR⟩ := hPrev.reasm
      refine ⟨rCfg, fun k => ?_, ?_⟩
      · rw [hTo]; cases k <;> rfl
      · rw [hAux.stable.1]; exact hR
    owed := hOwedOut, icmpCountHalf := post.bounds.icmpCountHalf
    icmpSizeMtu := by rw [hAux.icmpSizeEq]; exact hPrev.icmpSizeMtu
    icmpSizeMax := by rw [hAux.icmpSizeEq]; exact hPrev.icmpSizeMax
    owedWire := hOwedWire'
    limit := by rw [hAux.limitEq]; exact hPrev.limit
    limit4 := by rw [hAux.limit4Eq]; exact hPrev.limit4
    limitLeNow := by rw [hAux.limitEq, hNowEq]; exact hPrev.limitLeNow
    nowBelowMax := by rw [hNowEq]; exact hPrev.nowBelowMax
    paths := ⟨hPrev.paths.1, hPrev.paths.2.1, (fun _ hm => by cases hm),
      (fun _ _ _ _ hr => by simp [redirOf, post.redirect4Cleared.1] at hr)⟩
    ident4Valid := by rw [hAux.ident4Eq]; exact hPrev.ident4Valid
    ident4Clock := by rw [hAux.ident4Eq, hNowEq]; exact hPrev.ident4Clock
    ident4Deadline := by rw [hAux.ident4WakeEq, hNowEq]; exact hPrev.ident4Deadline
    sent4Ids := by rw [hAux.ident4Eq, hNowEq]; exact hPrev.sent4Ids
    heldNone := hPrev.heldNone, anyIpOff := hPrev.anyIpOff
    routes4Len := post.bounds.routes4Len, routes4Take := rfl
    routes6Len := post.bounds.routes6Len, routes6Take := rfl
    expiry6Min := hPrev.expiry6Min, expiry4Min := hPrev.expiry4Min
    agedLe := by rw [hNowEq]; exact hPrev.agedLe
    slotsFrozen := by rw [hAux.stable.1]; exact hPrev.slotsFrozen
    ringFrozen := by rw [hAux.icmpCountEq]; exact hPrev.ringFrozen
    dataRoom := by rw [hAux.stable.1]; exact hPrev.dataRoom
    reassemblyData4 := by rw [hAux.stable.1]; exact hPrev.reassemblyData4
    sound := hPrev.sound, v4Live := hPrev.v4Live
    pmtu := by
      obtain ⟨e6s, v6, hcnt, hpth, hok⟩ := hPrev.pmtu
      exact ⟨e6s, ⟨by rw [hAux.pmtu6Eq]; exact v6.read,
          by rw [hAux.pathMtuEntriesEq]; exact v6.fits,
          by rw [hAux.hasPmtu6Eq, hAux.pathMtuEntriesEq]; exact v6.empty⟩,
        by rw [hAux.pathMtuEntriesEq]; exact hcnt,
        by rw [hCfgEq, hPmtuExp, ← hPrev.cfgEq]; exact hpth, hok⟩
    pmtu4 := by
      refine ⟨out.ip.host.pmtu4.to_slice, hP4View, ?_, fun row hmem => by
          have hno := post.pmtu4Cleared.2 row (by simpa only [Array.val_to_slice] using hmem)
          simp [hno, NO_PMTU4],
        IpLayerPmtu.times4_of_unlearned (fun row hmem => by
          have hno := post.pmtu4Cleared.2 row (by simpa only [Array.val_to_slice] using hmem)
          simp [hno, NO_PMTU4])⟩
      dsimp only [q', IpLayerPmtu.estimates4, IpLayerPmtu.ipv4CacheAtN]; rw [hP4Count]
      congr 1 <;> (funext idx; cases hg : (out.ip.host.pmtu4.to_slice.val.take out.ip.host.path_mtu_entries.1.val)[idx]? with
        | none => rfl
        | some row =>
          have hno := post.pmtu4Cleared.2 row
            (by simpa only [Array.val_to_slice] using List.mem_of_mem_take (List.mem_of_getElem? hg))
          simp [hno, NO_PMTU4])
    acquiring4 := by rw [hAux.stable.2.2.2.2.2]; exact hPrev.acquiring4
    sixLen := post.bounds.sixLen
    six := {
      configured := rfl, held := rfl, held_assigned := hSixAsNil.symm
      gateway := rfl, router := rfl, default := IpLayerReconfig.gatewayOf_eq out.ip.host.six }
    sixValid := post.sixValid
    holdNone := by rw [hAux.stable.1]; exact hPrev.holdNone }

end NativePostCommit

#print axioms max_sizes4_native_ge_68
#print axioms max_sizes4_observed_ge_68
#print axioms ipNativeEvolvedInv_max_sizes4
#print axioms ipNativeEvolvedInv_path_report_v4
#print axioms ipNativeEvolvedInv_path_report_v6
#print axioms IpConfiguredPostCommit.toNative
#print axioms ipNativeEvolvedInv_post_commit_rebuild

end StackGlue.Poll

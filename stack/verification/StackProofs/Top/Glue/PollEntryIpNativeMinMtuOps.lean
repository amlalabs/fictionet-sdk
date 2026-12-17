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
theorem ipNativeEvolvedInv_max_sizes4 {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (query : U32 × U32 × U8)
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 (ipMem R MB) s now query = ok ans ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
          ans.1.val ans.2.val) q := by
  obtain ⟨hlo, hhi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hcfg := hinv.stored
  obtain ⟨_, _, _, hReasm⟩ := hinv.slots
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
  have hcfg := hinv.stored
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
  have hcfg := hinv.stored
  have hmtuLo := (nativeConfigOk_mtu4_ge_68 hinv.cfgOk).1
  have hmtuHi := hinv.cfgOk.mtu_le
  have hexp6 : 0 < s.host.config.path_mtu_expiry_ms.2.val := by
    have := hinv.expiry6Min; rw [← hinv.expiryEq] at this; omega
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
    have hmtu32 : s.host.config.mtu.val < 2 ^ 32 := by rw [hinv.mtuEq]; omega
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
          paths := { hinv.paths with learned := IpLayerPmtu.shape_of_table hok' }
          pmtu := ⟨updated, view', sameCount, by
            show IpLayerPmtu.pmtuPaths (tH.set (IpLayerPmtu.slotOf q.pmtu6Slots k.destination) x) =
              IpLayerPmtu.pmtuPaths (IpLayerPmtu.held6 q.aged expiry (updated.val.take q.pmtu6Slots))
            rw [hslotOf, sameCount, htake, aged, held6_set _ _ _ hx],
            by show IpLayerPmtu.TableOk c.mtu.val (updated.val.take q.pmtu6Slots); rw [sameCount, ← hinv.mtuEq]; exact tbl'⟩ }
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

#print axioms max_sizes4_native_ge_68
#print axioms max_sizes4_observed_ge_68
#print axioms ipNativeEvolvedInv_max_sizes4
#print axioms ipNativeEvolvedInv_path_report_v4
#print axioms ipNativeEvolvedInv_path_report_v6

end StackGlue.Poll

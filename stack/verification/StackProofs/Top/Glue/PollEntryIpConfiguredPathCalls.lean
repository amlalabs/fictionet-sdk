import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import IpLayer.Step.PathReport4
import IpLayer.Step.PathReport6
import StackProofs.Lemmas.IpLessons

/-! Configured IP entered API call proofs (`maxSizes`, `pathTooBig` IPv4/IPv6, and
complete `MeetsRfc.call` for `StackIpLessons.ipApi`) directly on `IpEvolvedInv` and
`IpEvolvedRel` with arbitrary nonempty static routes, live IPv4/IPv6 owed ICMP, and
live IPv4/IPv6 reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6
open IpLayerReassemble IpLayerPathReport
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedPathCalls

variable {R MB : Usize}

/-- `Ip.max_sizes4` (`GET_MAXSIZES`) refines `Whole.Step.maxSizes` unconditionally
on `IpEvolvedInv` (zero empty-route or frozen-table assumption). -/
theorem ipEvolvedInv_max_sizes4_spec
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (query : U32 × U32 × U8)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 (StackEffect.Tx.ipMem R MB) s now query = ok ans ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
          ans.1.val ans.2.val) q := by
  obtain ⟨hlo, hhi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg := hinv.cfgEq
  obtain ⟨_, hReasm⟩ := hinv.reasm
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
  obtain ⟨ans, hans, hspec⟩ := IpLayerPmtu.max_sizes4_observed (StackEffect.Tx.ipMem R MB) s now query
    { hostOf c e4 e6 g4 g6 with emtu4 := Whole.emtu4Of (hostOf c e4 e6 g4 g6) q.reassembly_data4 } q.paths
    (by rw [hcfg]; exact hlo) (by rw [hcfg]; exact hhi)
    (by rw [hcfg]; exact hinv.pmax.payload4) hrecv hsend
    entries view (fun row hmem hne => (floor row hmem hne).1)
  refine ⟨ans, hans, ?_, rfl⟩
  change Whole.MaxSizesWithPmtu4 _ _ (IpLayerPmtu.estimates4 q.pmtu4) _ _ _
  rw [cache, aged, ← IpLayerPmtu.ipv4CacheAt_eq_N]
  exact hspec

/-- IPv4 `Ip.path_too_big` refines `Whole.Step.pathTooBig` and preserves `IpEvolvedInv`
unconditionally (zero empty-route assumption). -/
theorem ipEvolvedInv_path_report_v4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (t : fictionet_interface_datagrams.TooBig) (d : Array U8 4#usize)
    (hd : t.destination = .V4 d)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hnow : min now.val (U64.max - 1) ≤ s.host.now.val) :
    ∃ s' q', Ip.path_too_big (StackEffect.Tx.ipMem R MB) s now t = ok s' ∧ s'.host.now = s.host.now ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.pathTooBig s.host.now.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged := by
  have hrun := path_too_big_v4_unfold (StackEffect.Tx.ipMem R MB) s now t d hd hnow
  have hcfg := hinv.cfgEq
  have hmtuLo := (hostOf_mtu4_ge_576 hinv.cfgOk).1
  have hmtuHi := hinv.cfgOk.mtu_le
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
    lower_path_observed (StackEffect.Tx.ipMem R MB) hinv.memLaws s.host dst t s.host.config.mtu.val
      (by rw [hcfg]; omega) (by rw [hcfg]; exact hmtuHi) hpay (by omega) entries view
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

/-- IPv6 `Ip.path_too_big` refines `Whole.Step.pathTooBig` and preserves `IpEvolvedInv`
unconditionally (zero empty-route assumption). -/
theorem ipEvolvedInv_path_report_v6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64) (t : fictionet_interface_datagrams.TooBig) (d : Array U8 16#usize)
    (hd : t.destination = .V6 d)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hnow : min now.val (U64.max - 1) ≤ s.host.now.val) :
    ∃ s' q', Ip.path_too_big (StackEffect.Tx.ipMem R MB) s now t = ok s' ∧ s'.host.now = s.host.now ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.pathTooBig s.host.now.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged := by
  have hrun := path_too_big_v6_unfold (StackEffect.Tx.ipMem R MB) s now t d hd hnow
  have hcfg := hinv.cfgEq
  have hmtuLo := (hostOf_mtu4_ge_576 hinv.cfgOk).1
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
      Ip.path_too_big (StackEffect.Tx.ipMem R MB) s now t = ok { s with host := s.host } →
      ∃ s' q', Ip.path_too_big (StackEffect.Tx.ipMem R MB) s now t = ok s' ∧ s'.host.now = s.host.now ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.pathTooBig s.host.now.val rep) q' ∧
        IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged :=
    fun hcase hok => ⟨{ s with host := s.host }, { q with paths := q.paths, pmtu4 := q.pmtu4 },
      hok, rfl, ⟨q.paths, q.pmtu4, keepRep hcase, rfl⟩, hinv, rfl, rfl⟩
  by_cases hge : UScalar.cast .Usize t.mtu >= v6.MTU_MIN
  · have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
    have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
    have hge_v : 1280 ≤ t.mtu.val := by have : v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge; omega
    have hmtu32 : s.host.config.mtu.val < 2 ^ 32 := by rw [hcfg]; omega
    have hmtu6Le : IpLayerPmtu.hostMtu6 s.host ≤ s.host.config.mtu.val := by rw [hcfg, ← hmtu6]; exact bounded
    obtain ⟨out, updated, htb_run, hframe, view', tbl', hlow, -, hkeep, -⟩ :=
      host_too_big6_spec (StackEffect.Tx.ipMem R MB) hinv.memLaws s.host dst t.mtu hmtu32 hmtu6Le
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
      have hinv' : IpEvolvedInv c e4 e6 r4 r6 g4 g6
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

private theorem forall₂_snoc {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (h : List.Forall₂ R xs ys) (hxy : R x y) : List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons hab _ ih => exact .cons hab ih

/-- Complete `MeetsRfc.call` clause for `.maxSizes` on `IpEvolvedRel`. -/
theorem ipEvolvedRel_call_maxSizes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (query : U32 × U32 × U8)
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ ans es, Ip.max_sizes4 (StackEffect.Tx.ipMem R MB) s now query = ok ans ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨ans, hans, hstep⟩ := ipEvolvedInv_max_sizes4_spec now query atSt.inv atSt.aged
  let ev : IpEvolvedEv :=
    .normal (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩
      ans.1.val ans.2.val)
  have hRuns' := atSt.snoc_normal hstep (by simp [Whole.Ev.Reconfig])
  have hRunsInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hB : ipEvolvedBelow c₀ ev = [] := rfl
  have hA : ipEvolvedAbove c₀ ev = [.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩] := rfl
  have hU : ipEvolvedUp c₀ ev = [.maxSizes ans.1.val ans.2.val] := rfl
  have hD : ipEvolvedDown c₀ ev = [] := rfl
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) := by
    refine ⟨⟨st, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipEvolvedRfc, Machines.Rfc.ofSteps, hB, List.flatMap_append]
        using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipEvolvedRfc,
        Machines.Rfc.ofSteps, hA, List.flatMap_append] using
        congrArg (· ++ [Whole.FromTransport.maxSizes
          ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipEvolvedRfc, Machines.Rfc.ofSteps, hU, List.flatMap_append]
        using forall₂_snoc atSt.kept.up (by simp [RfcFormIpReading.ipReading])
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil,
        r, ipEvolvedRfc, Machines.Rfc.ofSteps, hD, List.flatMap_append] using atSt.kept.down
  have hAt : r.At (r.clock l now) [ev] := fun x hx _ ht => by
    simp only [List.mem_singleton] at hx; subst hx; cases ht
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨ans, [ev], hans, ⟨c, e4, e6, r4, r6, st, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := hRuns', inv := atSt.inv, v6_entries := atSt.v6_entries
    kept := hKept'
    now_eq := by rw [atSt.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := atSt.aged }⟩, hAt,
    ipEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunsInit' atSt.inv.heldNone (fun f hf => by rw [← hMtu]; exact atSt.inv.owedWire f hf) hAt⟩

/-- Complete `MeetsRfc.call` clause for `.pathTooBig` on `IpEvolvedRel` (unconditional
for arbitrary `now : U64` and arbitrary nonempty static routes). -/
theorem ipEvolvedRel_call_pathTooBig
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, Ip.path_too_big (StackEffect.Tx.ipMem R MB) s now t = ok s' ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  obtain ⟨eff, h_tick, htickPost⟩ := host_tick_val (StackEffect.Tx.ipMem R MB) s.host now
  have htick_ok := htickPost.run
  have heff_v := htickPost.eff_val
  have htick_eq := htickPost.host_eq; subst htick_eq
  have heff_ge : s.host.now.val ≤ eff.val := by omega
  have heff_clk : eff.val = r.clock l now := by rw [hclk, heff_v]; omega
  have hinvT := atSt.inv.with_now heff_ge (by have := atSt.inv.nowBelowMax; omega)
  have hnowT : min now.val (U64.max - 1) ≤ eff.val := by omega
  obtain ⟨k4, k6, qa, hStepA, hInvA, hShapeA⟩ :=
    hinvT.age_step eff.val (by rw [atSt.aged]; exact heff_ge) (le_refl _)
  have htickT : Host.tick (StackEffect.Tx.ipMem R MB) { s.host with now := eff } now =
      ok (eff, { s.host with now := eff }) := by
    rw [host_tick_spec]
    have hng : ¬ (callNow now > eff) := fun hgt => by
      have h1 : eff.val < (callNow now).val := hgt; rw [callNow_val] at h1; omega
    simp [hng]
  have hsame : Ip.path_too_big (StackEffect.Tx.ipMem R MB) s now t =
      Ip.path_too_big (StackEffect.Tx.ipMem R MB) { s with host := { s.host with now := eff } } now t := by
    unfold Ip.path_too_big; rw [htick_ok, htickT]
  have hfam : ∃ s' q',
      Ip.path_too_big (StackEffect.Tx.ipMem R MB) { s with host := { s.host with now := eff } } now t = ok s' ∧
      s'.host.now = eff ∧
      Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices qa
        (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' ∧ q'.reasm = qa.reasm ∧ q'.aged = qa.aged := by
    cases hdest : t.destination with
    | V4 d => exact ipEvolvedInv_path_report_v4 now t d hdest hInvA (by rw [hShapeA]) hnowT
    | V6 d => exact ipEvolvedInv_path_report_v6 now t d hdest hInvA (by rw [hShapeA]) hnowT
  obtain ⟨s', q', hrunT, hnow', hStepP, hInv', hreasm', haged'⟩ := hfam
  let eva : IpEvolvedEv := .normal (.age eff.val k4 k6)
  let evp : IpEvolvedEv := .normal (.pathTooBig eff.val (RfcFormIpReading.ipReportOf t))
  have hRunsA := atSt.snoc_normal hStepA (by simp [Whole.Ev.Reconfig])
  have hHostA : ({ st with q := qa } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hInvA.six (hInvA.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hInvA.loopback hInvA.timeout4
  have hRunsP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [eva, evp]) { st with q := q' } := by
    rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp]
    exact .snoc hRunsA ⟨id, q', (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
      change Whole.Step (({ st with q := qa } : IpEvolvedState).hostConfig c₀) ipChoices qa _ q'
      rw [hHostA]; exact hStepP), rfl⟩
  have hRunsInit' : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [eva, evp]) { st with q := q' } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRunsP
  have hBA : ipEvolvedBelow c₀ eva = [] := rfl
  have hAA : ipEvolvedAbove c₀ eva = [] := rfl
  have hUA : ipEvolvedUp c₀ eva = [] := rfl
  have hDA : ipEvolvedDown c₀ eva = [] := rfl
  have hBP : ipEvolvedBelow c₀ evp = [] := rfl
  have hAP : ipEvolvedAbove c₀ evp = [.pathTooBig (RfcFormIpReading.ipReportOf t)] := rfl
  have hUP : ipEvolvedUp c₀ evp = [.pathTaken] := rfl
  have hDP : ipEvolvedDown c₀ evp = [] := rfl
  have hKept' : Kept r RfcFormIpReading.ipReading (l ++ [eva, evp])
      (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) := by
    refine ⟨⟨_, hRunsInit'⟩, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow, r, ipEvolvedRfc, Machines.Rfc.ofSteps, hBA, hBP, List.flatMap_append]
        using atSt.kept.below
    · simpa [tookAbove_append, tookAbove, RfcFormIpReading.ipReading, r, ipEvolvedRfc,
        Machines.Rfc.ofSteps, hAA, hAP, List.flatMap_append] using
        congrArg (· ++ [Whole.FromTransport.pathTooBig (RfcFormIpReading.ipReportOf t)]) atSt.kept.above
    · simpa [Machines.Rfc.madeUp, ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil,
        r, ipEvolvedRfc, Machines.Rfc.ofSteps, hUA, hUP, List.flatMap_append]
        using forall₂_snoc atSt.kept.up (by simp [RfcFormIpReading.ipReading])
    · simpa [Machines.Rfc.madeDown, downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil,
        r, ipEvolvedRfc, Machines.Rfc.ofSteps, hDA, hDP, List.flatMap_append] using atSt.kept.down
  have hAt : r.At (r.clock l now) [eva, evp] := by
    intro x hx tx htx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> (
      change some eff.val = some tx at htx; injection htx with htx; omega)
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨s', [eva, evp], by rw [hsame, hrunT], ⟨c, e4, e6, r4, r6, { st with q := q' }, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq, runs := hRunsP, inv := hInv'
    v6_entries := by rw [hreasm', hShapeA]; exact atSt.v6_entries
    kept := hKept'
    now_eq := by
      rw [show l ++ [eva, evp] = (l ++ [eva]) ++ [evp] by simp, IpLayerTop.latest_append,
        IpLayerTop.latest_append, latest_singleton_some _ _ eff.val rfl,
        latest_singleton_some _ _ eff.val rfl, ← atSt.now_eq, hnow']; omega
    aged := by rw [haged', hShapeA, hnow'] }⟩, hAt,
    ipEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      hRunsInit' hInv'.heldNone (fun f hf => by rw [← hMtu]; exact hInv'.owedWire f hf) hAt⟩

/-- Complete `MeetsRfc.call` clause for `StackIpLessons.ipApi` on `IpEvolvedRel`. -/
theorem ipEvolvedRel_call_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (q : RfcFormIpReading.IpCall)
    (rel : IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (adm : (StackIpLessons.ipApi (StackEffect.Tx.ipMem R MB)).admits s q) :
    let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ a s' es, (StackIpLessons.ipApi (StackEffect.Tx.ipMem R MB)).call s now q = ok (a, s') ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call q), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  cases q with
  | maxSizes query =>
    obtain ⟨ans, es, hcall, hrel', hAt, hOn⟩ := ipEvolvedRel_call_maxSizes now query rel
    exact ⟨.sizes ans, s, es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
      hrel', hAt, hOn⟩
  | pathTooBig report =>
    obtain ⟨s', es, hcall, hrel', hAt, hOn⟩ := ipEvolvedRel_call_pathTooBig now report rel
    exact ⟨.taken, s', es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
      hrel', hAt, hOn⟩
  | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ => exact False.elim adm

end EvolvedPathCalls

#print axioms ipEvolvedInv_max_sizes4_spec
#print axioms ipEvolvedInv_path_report_v4
#print axioms ipEvolvedInv_path_report_v6
#print axioms ipEvolvedRel_call_maxSizes
#print axioms ipEvolvedRel_call_pathTooBig
#print axioms ipEvolvedRel_call_spec

end StackGlue.Poll

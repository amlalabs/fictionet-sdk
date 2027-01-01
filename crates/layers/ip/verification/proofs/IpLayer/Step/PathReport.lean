import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.V4.Deliver.PathReport4Facts
import IpLayer.Lemmas.V6.Learn6
import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.Frame

/-! # A transport's report of a path (`Ip.path_too_big`) is `Whole.Ev.pathTooBig`

With the learned estimates aged to the host's clock, the call is the RFC host's `pathTooBig` at that clock.
For IPv4 (RFC 1191 5, 7) a report of a path to a unicast destination lowers its bucket as `Pmtu4Cache.learn` does and
restarts the time of the bucket's last Datagram Too Big (`Pmtu4Cache.learnAt`, RFC 1191 3); any other changes nothing.
For IPv6 (RFC 8201 4) a report below the path's estimate and at least 1280 octets lowers the path's bucket to the
reported MTU at that time (`TooBigReceived6`); any other changes nothing (the lower-only choice, Linux
`__ip6_rt_update_pmtu`, or a report below 1280 octets, discarded). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerPathReport

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32}
  {g6 : List U128} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State} {t : fictionet_interface_datagrams.TooBig}

/-- Only what IP learned of its paths differs, and it is what the rules know of them. -/
structure PathsLearned (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : Whole.State) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q' : Whole.State) : Prop where
  native : s' = { s with host := { s.host with
    pmtu4 := s'.host.pmtu4, has_pmtu4 := s'.host.has_pmtu4, pmtu6 := s'.host.pmtu6, has_pmtu6 := s'.host.has_pmtu6 } }
  rules : q' = { q with paths := { q.paths with paths := q'.paths.paths }, pmtu4 := q'.pmtu4 }
  shape : IpLayerPmtu.PmtuShape s.host.config.mtu.val q'.paths.paths
  six : Pmtu6Related mem s'.host q.pmtu6Slots s.host.config.mtu.val q.aged q'.paths.paths
  four : Pmtu4Related mem s'.host q.aged q'.pmtu4

theorem PathsLearned.routed (learned : PathsLearned mem s q s' q') (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 s' q' := by
  obtain ⟨native, rules, shape, six, four⟩ := learned
  generalize s'.host.pmtu4 = table4, s'.host.has_pmtu4 = some4, s'.host.pmtu6 = table6, s'.host.has_pmtu6 = some6 at native
  generalize q'.paths.paths = paths, q'.pmtu4 = estimates at rules shape six four
  subst native rules
  rw [inv.cfgEq] at shape six
  refine routedInv_frame inv [.pmtu4, .hasPmtu4, .pmtu6, .hasPmtu6] [.paths, .pmtu4] (by ip_frame_same) (by ip_frame_same) ?_
  routed_frame_rest
  case paths => exact { inv.paths with learned := shape }
  case pmtu => exact six
  case pmtu4 => exact four

/-- No route has a part in it. -/
theorem PathsLearned.at_ {c₀ : Config} {h : Hosted} {st : IpEvolvedState} (learned : PathsLearned mem s st.q s' q')
    (at_ : RoutedAt mem c₀ h s st) : RoutedAt mem c₀ h s' { st with q := q' } := by
  have inv := learned.routed at_.inv
  have redirect : redirOf s'.host = redirOf s.host := congrArg (redirOf ·.host) learned.native
  have rules := learned.rules
  generalize q'.paths.paths = paths, q'.pmtu4 = estimates at rules
  subst rules
  exact { at_ with inv, entries4 := redirect ▸ at_.entries4 }

theorem PathsLearned.direct (learned : PathsLearned mem s q s' q') (inv : IpInv mem c e4 e6 g4 g6 s q) :
    IpInv mem c e4 e6 g4 g6 s' q' := by
  obtain ⟨native, rules, shape, six, four⟩ := learned
  generalize s'.host.pmtu4 = table4, s'.host.has_pmtu4 = some4, s'.host.pmtu6 = table6, s'.host.has_pmtu6 = some6 at native
  generalize q'.paths.paths = paths, q'.pmtu4 = estimates at rules shape six four
  subst native rules
  rw [inv.cfgEq] at shape six
  refine IpInvFrame.inv_frame inv [.pmtu4, .hasPmtu4, .pmtu6, .hasPmtu6] [.paths, .pmtu4] (by ip_frame_same) (by ip_frame_same) ?_
  ip_frame_rest
  case paths =>
    obtain ⟨failed, _, routes, redirect⟩ := inv.paths
    exact ⟨failed, shape, routes, redirect⟩
  case pmtu => exact six
  case pmtu4 => exact four

/-- A report of the path to an IPv4 destination. -/
private theorem reported4 (hinv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (d : Array U8 4#usize) (hd : t.destination = .V4 d) :
    ∃ host estimates, v4.lower_path mem s.host (core.num.U32.from_be_bytes d) t = ok host ∧
      PathReported (hostOf c e4 e6 g4 g6) ipChoices q s.host.now.val (RfcFormIpReading.ipReportOf t) q.paths estimates ∧
      host = { s.host with pmtu4 := host.pmtu4, has_pmtu4 := host.has_pmtu4 } ∧ Pmtu4Related mem host q.aged estimates := by
  have hcfg := hinv.cfgEq
  have hmtuLo : 68 ≤ c.mtu.val := by have := hinv.cfgOk.mtu_ge; split at this <;> omega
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
  set dst := core.num.U32.from_be_bytes d with hdst
  obtain ⟨p, learned, updated, hlower, view', cacheEq', bounds', -, htimes, hrows⟩ :=
    lower_path_observed mem hinv.memLaws s.host dst t s.host.config.mtu.val
      (by rw [hcfg]; omega) (by rw [hcfg]; exact hmtuHi) hpay (by omega) entries view
      (fun row hm hne => floor row (List.mem_of_mem_take hm) hne)
  let c4 : Whole.Pmtu4Cache :=
    if unicast4 dst.bv
    then q.pmtu4.learnAt s.host.config.mtu.val dst.bv (t.mtu.val % 65536) t.quoted.1.val t.quoted.2.val
      s.host.now.val
    else q.pmtu4
  have hr6 : (RfcFormIpReading.ipReportOf t).ipv6 = false := by
    simp [RfcFormIpReading.ipReportOf, hd]
  have hrm : (RfcFormIpReading.ipReportOf t).mtu = t.mtu.val % 65536 := by
    simp [RfcFormIpReading.ipReportOf, hd]
  have haddr : addr4 (RfcFormIpReading.ipReportOf t).destination = dst.bv := by
    simp only [RfcFormIpReading.ipReportOf, hd, RfcFormIpReading.ipAddrOf, ipWire_eq_wire]
    rw [← u32_from_be_bytes_wire d, addr4_natBytes]
  have hmtu4 : (hostOf c e4 e6 g4 g6).mtu4 = s.host.config.mtu.val := by
    rw [hcfg]; rfl
  refine ⟨{ s.host with pmtu4 := p, has_pmtu4 := learned }, c4, hlower, ?_, rfl, ?_⟩
  · unfold Whole.PathReported
    rw [hr6]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rw [haddr, hmtu4, hrm]
    by_cases hu : unicast4 dst.bv
    · rw [ite_eq_left hu]
      exact ite_eq_left hu
    · rw [ite_eq_right hu]
      exact ite_eq_right hu
  · refine ⟨updated, view', ?_, ?_, ?_⟩
    · show IpLayerPmtu.estimates4 c4 = IpLayerPmtu.ipv4CacheAtN updated s.host.path_mtu_entries.1.val q.aged
        s.host.config.path_mtu_expiry_ms.1
      rw [aged, ← IpLayerPmtu.ipv4CacheAt_eq_N, cacheEq']
      by_cases hu : unicast4 dst.bv
      · show IpLayerPmtu.estimates4 (if _ then _ else _) = _
        rw [ite_eq_left hu, ite_eq_left hu, IpLayerPmtu.estimates4_learnAt, est0]
      · show IpLayerPmtu.estimates4 (if _ then _ else _) = _
        rw [ite_eq_right hu, ite_eq_right hu, est0]
    · intro row hrow hne
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hrow
      by_cases hic : i < s.host.path_mtu_entries.1.val
      · by_cases hslot : i = dst.val % s.host.path_mtu_entries.1.val
        · have hin : row ∈ updated.val.take s.host.path_mtu_entries.1.val := by
            apply List.mem_of_getElem?
            rw [List.getElem?_take_of_lt hic]
            exact hi
          exact bounds' row hin hne
        · rw [hrows i (Or.inr hslot)] at hi
          exact floor row (List.mem_of_getElem? hi) hne
      · rw [hrows i (Or.inl (by omega))] at hi
        exact floor row (List.mem_of_getElem? hi) hne
    · show IpLayerPmtu.Times4 updated s.host.path_mtu_entries.1.val q.aged s.host.config.path_mtu_expiry_ms.1 c4
      rw [aged]
      exact htimes hexp4 q.pmtu4 est0 times


/-- A report of the path to an IPv6 destination. -/
private theorem reported6 (hinv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (d : Array U8 16#usize) (hd : t.destination = .V6 d) :
    ∃ host paths, (if UScalar.cast .Usize t.mtu >= v6.MTU_MIN then
          Host.too_big6 mem s.host s.host.now (core.num.U128.from_be_bytes d) t.mtu
        else ok s.host) = ok host ∧
      PathReported (hostOf c e4 e6 g4 g6) ipChoices q s.host.now.val (RfcFormIpReading.ipReportOf t) paths q.pmtu4 ∧
      Learned6 mem s.host q host paths := by
  have hcfg := hinv.cfgEq
  have hmtuLo : 68 ≤ c.mtu.val := by have := hinv.cfgOk.mtu_ge; split at this <;> omega
  have hmtuHi := hinv.cfgOk.mtu_le
  have hexp6 : 0 < s.host.config.path_mtu_expiry_ms.2.val := by
    have := hinv.expiry6Min; rw [← hcfg] at this; omega
  have floor := hinv.pmax.mtu6_floor
  have bounded := hinv.pmax.mtu6_le
  have hmtu6 := hinv.pmax.mtu6_eq
  have hkd0 : (reportKey6 (RfcFormIpReading.ipReportOf t)).destination =
      natBytes 16 (core.num.U128.from_be_bytes d).val := by
    simp only [reportKey6, RfcFormIpReading.ipReportOf, hd, RfcFormIpReading.ipAddrOf, ipWire_eq_wire]
    exact (u128_from_be_bytes_wire d).symm
  have hr6 : (RfcFormIpReading.ipReportOf t).ipv6 = true := by simp [RfcFormIpReading.ipReportOf, hd]
  have hrm : (RfcFormIpReading.ipReportOf t).mtu = t.mtu.val := by
    simp [RfcFormIpReading.ipReportOf, hd]
  set dst := core.num.U128.from_be_bytes d with hdst
  set r := RfcFormIpReading.ipReportOf t with hrdef
  set k := reportKey6 r with hkdef
  set cfg := q.cfg6 (hostOf c e4 e6 g4 g6) with hcfgdef
  have hkd : k.destination = natBytes 16 dst.val := hkd0
  have hk6 : k.ipv6 = true := rfl
  -- A report that changes nothing.
  have keepRep : t.mtu.val < 1280 ∨ q.pmtu6Slots = 0 ∨ q.paths.estimate cfg k ≤ t.mtu.val →
      PathReported (hostOf c e4 e6 g4 g6) ipChoices q s.host.now.val r q.paths q.pmtu4 := by
    intro hcase
    unfold PathReported
    rw [ite_eq_left hr6]
    refine ⟨rfl, ?_⟩
    by_cases hle : q.paths.estimate cfg k ≤ t.mtu.val
    · rw [ite_eq_left ⟨rfl, by rw [hrm]; exact hle⟩]
    · rw [ite_eq_right (fun h => hle (by rw [← hrm]; exact h.2))]
      unfold cachedTooBig6
      by_cases hz : q.pmtu6Slots = 0
      · rw [ite_eq_left hz]
      · rw [ite_eq_right hz]
        have hsmall : t.mtu.val < 1280 := by
          rcases hcase with h | h | h
          · exact h
          · exact absurd h hz
          · exact absurd h hle
        unfold TooBigReceived6
        rw [ite_eq_right (fun h => by rw [hrm] at h; omega)]
  by_cases hge : UScalar.cast .Usize t.mtu >= v6.MTU_MIN
  · have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
    have h1280_v : v6.MTU_MIN.val = 1280 := by rw [IpEffect.v6_MTU_MIN_eq]; rfl
    have hge_v : 1280 ≤ t.mtu.val := by
      have : v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge
      omega
    obtain ⟨out, paths, ran, learned, result⟩ :=
      learn6 (h := s.host) (q := q) cfg hinv.memLaws aged (by rw [hcfg]; exact hinv.pmtu)
        (by rw [hcfg]; exact hmtuHi) hexp6 rfl (cfg6_pmtuPath6 c e4 e6 g4 g6 q)
        (by rw [hcfg]; exact floor) (by rw [hcfg]; exact bounded) (by omega) hmtu6 k dst hk6 hkd t.mtu hge_v
    have hrep : PathReported (hostOf c e4 e6 g4 g6) ipChoices q s.host.now.val r paths q.pmtu4 := by
      unfold PathReported
      rw [ite_eq_left hr6]
      refine ⟨rfl, ?_⟩
      rw [hrm]
      split at result
      · rw [ite_eq_right (fun h => Nat.not_le.mpr (by assumption) h.2)]; exact result
      · rw [ite_eq_left ⟨rfl, Nat.le_of_not_gt (by assumption)⟩]; exact result
    exact ⟨out, paths, by rw [ite_eq_left hge, ran], hrep, learned⟩
  · have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
    have h1280_v : v6.MTU_MIN.val = 1280 := by rw [IpEffect.v6_MTU_MIN_eq]; rfl
    have hlt_v : t.mtu.val < 1280 := by
      have : ¬ v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge
      omega
    exact ⟨s.host, q.paths, ite_eq_right hge, keepRep (Or.inl hlt_v), rfl, rfl, hcfg ▸ hinv.paths.learned, hcfg ▸ hinv.pmtu⟩

/-- **The report is the rules' event `pathTooBig`** at the clock of the call, which the host `clocked` has. -/
theorem path_reported {now clock : U64} {clocked : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (tick : Host.tick mem s.host now = ok (clock, clocked)) (is : clocked.now = clock)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := clocked } q) (aged : q.aged = clock.val) :
    ∃ s' q', Ip.path_too_big mem s now t = ok s' ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.pathTooBig clock.val (RfcFormIpReading.ipReportOf t)) q' ∧
      PathsLearned mem { s with host := clocked } q s' q' := by
  subst is
  unfold Ip.path_too_big
  rw [tick, bind_ok, Std.uncurry_apply_pair]
  cases to_ : t.destination with
  | V4 d =>
    obtain ⟨host, estimates, run, reported, native, four⟩ := reported4 inv aged d to_
    exact ⟨{ s with host }, { q with pmtu4 := estimates }, by simp [lift, run], ⟨q.paths, estimates, reported, rfl⟩,
      { native := by rw [native], rules := rfl, shape := inv.cfgEq ▸ inv.paths.learned
        six := by rw [native, inv.cfgEq]; exact inv.pmtu, four }⟩
  | V6 d =>
    obtain ⟨host, paths, run, reported, native, rest, shape, six⟩ := reported6 inv aged d to_
    refine ⟨{ s with host }, { q with paths }, ?_, ⟨paths, q.pmtu4, reported, rfl⟩,
      { native := by rw [native], rules := by rw [rest], shape, six, four := by rw [native]; exact inv.pmtu4 }⟩
    dsimp only at run ⊢
    by_cases large : UScalar.cast .Usize t.mtu >= v6.MTU_MIN
    · rw [ite_eq_left large] at run
      simp only [lift, bind_ok, ite_eq_left large, run]
    · rw [ite_eq_right large] at run
      cases Library.ok_inj run
      simp only [lift, bind_ok, ite_eq_right large]

end IpLayerPathReport

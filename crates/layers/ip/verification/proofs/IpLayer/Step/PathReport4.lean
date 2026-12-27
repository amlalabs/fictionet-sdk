import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.V4.Deliver.PathReport4Facts
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Inv.IpInv.FrameTactic

/-! # A transport's IPv4 path report (`Ip.path_too_big` with `Address.V4`) refines `Whole.Ev.pathTooBig`

With the learned estimates aged to the host clock and the call's time not past it, `Ip.path_too_big`
for an IPv4 destination is the RFC host's `pathTooBig` at that clock (`PathReported`, RFC 1191 5, 7):
a report of a path to a unicast destination lowers its bucket as `Pmtu4Cache.learn` does and restarts
the time of the bucket's last Datagram Too Big (`Pmtu4Cache.learnAt`, RFC 1191 3); any other report
changes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerPathReport

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip.path_too_big` with an IPv4 destination, when the call's time is not past the host clock. -/
theorem path_too_big_v4_unfold
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (t : fictionet_interface_datagrams.TooBig) (d : Array U8 4#usize)
    (hd : t.destination = .V4 d) (hnow : min now.val (U64.max - 1) ≤ s.host.now.val) :
    Ip.path_too_big mem s now t =
      (do
        let h2 ← v4.lower_path mem s.host (core.num.U32.from_be_bytes d) t
        ok { s with host := h2 }) := by
  have htick : Host.tick mem s.host now = ok (s.host.now, s.host) := by
    rw [host_tick_spec]
    have hng : ¬ (callNow now > s.host.now) := fun hgt => by
      have h1 : s.host.now.val < (callNow now).val := hgt
      rw [callNow_val] at h1
      omega
    simp [hng]
  unfold Ip.path_too_big
  rw [htick, bind_ok, hd]
  change Std.bind (lift (core.num.U32.from_be_bytes d)) (fun i => do
    let h2 ← v4.lower_path mem s.host i t
    ok { s with host := h2 }) = _
  rw [lift, bind_ok]

/-- **A transport's IPv4 path report.** From `IpInv` with the learned estimates aged to the host
clock, and a call's time not past it, `Ip.path_too_big` for an IPv4 destination is the RFC host's
`pathTooBig` at the host clock; the clock stays, `IpInv` holds after it, and the reassemblies and
when the estimates were aged are kept. -/
theorem path_report_v4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (t : fictionet_interface_datagrams.TooBig) (d : Array U8 4#usize)
    (hd : t.destination = .V4 d)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hnow : min now.val (U64.max - 1) ≤ s.host.now.val) :
    ∃ s' q', Ip.path_too_big mem s now t = ok s' ∧ s'.host.now = s.host.now ∧ s'.host.ident4 = s.host.ident4 ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.pathTooBig s.host.now.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged := by
  have hrun := path_too_big_v4_unfold mem s now t d hd hnow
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
  set dst := core.num.U32.from_be_bytes d with hdst
  obtain ⟨p, learned, updated, hlower, view', cacheEq', bounds', -, htimes, hrows⟩ :=
    lower_path_observed mem hinv.memLaws s.host dst t s.host.config.mtu.val
      (by rw [hcfg]; omega) (by rw [hcfg]; exact hmtuHi) hpay (by omega) entries view
      (fun row hm hne => floor row (List.mem_of_mem_take hm) hne)
  let c4 : Whole.Pmtu4Cache :=
    if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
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
  refine ⟨{ s with host := { s.host with pmtu4 := p, has_pmtu4 := learned } },
    { q with paths := q.paths, pmtu4 := c4 }, by rw [hrun, hlower, bind_ok], rfl, rfl, ?_, ?_, rfl, rfl⟩
  · refine ⟨q.paths, c4, ?_, rfl⟩
    unfold Whole.PathReported
    rw [hr6]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rw [haddr, hmtu4, hrm]
    by_cases hu : dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14
    · rw [ite_eq_left (show unicast4 dst.bv from hu)]
      exact ite_eq_left hu
    · rw [ite_eq_right (show ¬ unicast4 dst.bv from hu)]
      exact ite_eq_right hu
  · refine IpInvFrame.inv_frame hinv [.pmtu4, .hasPmtu4] [.pmtu4] (by ip_frame_same) (by ip_frame_same) ?_
    ip_frame_rest
    case pmtu4 =>
      refine ⟨updated, view', ?_, ?_, ?_⟩
      · show IpLayerPmtu.estimates4 c4 = IpLayerPmtu.ipv4CacheAtN updated s.host.path_mtu_entries.1.val q.aged
          s.host.config.path_mtu_expiry_ms.1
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

end IpLayerPathReport

import IpLayer.Lemmas.V6.Learn6
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Effect.Constants

/-! # A transport's IPv6 path report (`Ip.path_too_big` with `Address.V6`) refines `Whole.Ev.pathTooBig`

With the learned estimates aged to the host clock and the call's time not past it, `Ip.path_too_big`
for an IPv6 destination is the RFC host's `pathTooBig` at that clock (`PathReported`, RFC 8201 4):
a report below the path's estimate and at least 1280 octets lowers the path's bucket to the reported
MTU at that time (`TooBigReceived6`); any other report changes nothing (the lower-only choice,
Linux `__ip6_rt_update_pmtu`, or a report below 1280 octets, discarded). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerPathReport

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip.path_too_big` with an IPv6 destination, when the call's time is not past the host clock. -/
theorem path_too_big_v6_unfold
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (t : fictionet_interface_datagrams.TooBig) (d : Array U8 16#usize)
    (hd : t.destination = .V6 d) (hnow : min now.val (U64.max - 1) ≤ s.host.now.val) :
    Ip.path_too_big mem s now t =
      (if UScalar.cast .Usize t.mtu >= v6.MTU_MIN then do
        let h2 ← Host.too_big6 mem s.host s.host.now (core.num.U128.from_be_bytes d) t.mtu
        ok { s with host := h2 }
       else ok { s with host := s.host }) := by
  have htick : Host.tick mem s.host now = ok (s.host.now, s.host) := by
    rw [host_tick_spec]
    have hng : ¬ (callNow now > s.host.now) := fun hgt => by
      have h1 : s.host.now.val < (callNow now).val := hgt
      rw [callNow_val] at h1
      omega
    simp [hng]
  unfold Ip.path_too_big
  rw [htick, bind_ok, hd]
  change Std.bind (lift (UScalar.cast .Usize t.mtu)) (fun i =>
    if i >= v6.MTU_MIN then
      Std.bind (lift (core.num.U128.from_be_bytes d)) (fun i1 => do
        let h2 ← Host.too_big6 mem s.host s.host.now i1 t.mtu
        ok { s with host := h2 })
    else ok { s with host := s.host }) = _
  rw [lift, bind_ok]
  split_ifs
  · rw [lift, bind_ok]
  · rfl

/-- **A transport's IPv6 path report.** From `IpInv` with the learned estimates aged to the host
clock, and a call's time not past it, `Ip.path_too_big` for an IPv6 destination is the RFC host's
silent-to-the-link `pathTooBig` at the host clock; the clock stays, `IpInv` holds after it, and the
reassemblies and when the estimates were aged are kept. -/
theorem path_report_v6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (t : fictionet_interface_datagrams.TooBig) (d : Array U8 16#usize)
    (hd : t.destination = .V6 d)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (aged : q.aged = s.host.now.val)
    (hnow : min now.val (U64.max - 1) ≤ s.host.now.val) :
    ∃ s' q', Ip.path_too_big mem s now t = ok s' ∧ s'.host.now = s.host.now ∧ s'.host.ident4 = s.host.ident4 ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.pathTooBig s.host.now.val (RfcFormIpReading.ipReportOf t)) q' ∧
      IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged := by
  have hrun := path_too_big_v6_unfold mem s now t d hd hnow
  have hcfg := hinv.cfgEq
  have hmtuLo := (hostOf_mtu4_ge_576 hinv.cfgOk).1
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
  have keep : t.mtu.val < 1280 ∨ q.pmtu6Slots = 0 ∨ q.paths.estimate cfg k ≤ t.mtu.val →
      Ip.path_too_big mem s now t = ok { s with host := s.host } →
      ∃ s' q', Ip.path_too_big mem s now t = ok s' ∧ s'.host.now = s.host.now ∧ s'.host.ident4 = s.host.ident4 ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.pathTooBig s.host.now.val r) q' ∧
        IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.reasm = q.reasm ∧ q'.aged = q.aged := by
    intro hcase hok
    exact ⟨{ s with host := s.host }, { q with paths := q.paths, pmtu4 := q.pmtu4 }, hok, rfl, rfl,
      ⟨q.paths, q.pmtu4, keepRep hcase, rfl⟩, hinv, rfl, rfl⟩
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
    rw [ite_eq_left hge, ran, bind_ok] at hrun
    have hrep : PathReported (hostOf c e4 e6 g4 g6) ipChoices q s.host.now.val r paths q.pmtu4 := by
      unfold PathReported
      rw [ite_eq_left hr6]
      refine ⟨rfl, ?_⟩
      rw [hrm]
      split at result
      · rw [ite_eq_right (fun h => Nat.not_le.mpr (by assumption) h.2)]; exact result
      · rw [ite_eq_left ⟨rfl, Nat.le_of_not_gt (by assumption)⟩]; exact result
    refine ⟨_, { q with paths }, hrun, ?_, ?_, ⟨_, _, hrep, rfl⟩, learned.inv hinv, rfl, rfl⟩
    · rw [learned.1]
    · rw [learned.1]
  · have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
    have h1280_v : v6.MTU_MIN.val = 1280 := by rw [IpEffect.v6_MTU_MIN_eq]; rfl
    have hlt_v : t.mtu.val < 1280 := by
      have : ¬ v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge
      omega
    rw [ite_eq_right hge] at hrun
    exact keep (Or.inl hlt_v) hrun

end IpLayerPathReport

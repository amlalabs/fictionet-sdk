import IpLayer.Lemmas.V6.TooBig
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

/-- Forgetting expired IPv6 records keeps the table's bounds. -/
theorem tableOk_held6 {mtu now : Nat} {expiry : U64} {t : List Pmtu6}
    (ok : IpLayerPmtu.TableOk mtu t) : IpLayerPmtu.TableOk mtu (IpLayerPmtu.held6 now expiry t) := by
  intro e he hne
  simp only [IpLayerPmtu.held6, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  split at hne
  · rw [ite_eq_left (by assumption)]
    exact ok x hx hne
  · exact absurd rfl hne

/-- A record that holds at `now` written into a table, read at `now`, is the written record. -/
theorem held6_set {now : Nat} {expiry : U64} (t : List Pmtu6) (i : Nat) (x : Pmtu6)
    (hx : x.mtu.val ≠ 0 ∧ now - x.too_big_at.val < expiry.val) :
    IpLayerPmtu.held6 now expiry (t.set i x) = (IpLayerPmtu.held6 now expiry t).set i x := by
  simp only [IpLayerPmtu.held6, List.map_set, ite_eq_left hx]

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
  obtain ⟨entries, view, sameCount, records, bounds⟩ := hinv.pmtu
  rw [sameCount, aged] at records
  rw [sameCount] at bounds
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
  set count := s.host.path_mtu_entries.2.val with hcount
  set expiry := s.host.config.path_mtu_expiry_ms.2 with hexpiry
  set tbl := entries.val.take count with htbl
  set tH := IpLayerPmtu.held6 s.host.now.val expiry tbl with htH
  have records' : q.paths.paths = IpLayerPmtu.pmtuPaths tH := records
  have hlenTbl : tbl.length = count := by
    rw [htbl, List.length_take, Nat.min_eq_left view.fits]
  have size' : tH.length = q.pmtu6Slots := by
    rw [htH, IpLayerPmtu.held6_length, hlenTbl, sameCount]
  have width : q.pmtu6Slots ≤ 256 ^ 16 := by
    have hv := s.host.path_mtu_entries.2.hBounds
    rw [sameCount]
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  have hdisc : cfg.discover6 = true := rfl
  have hpath : cfg.pmtuPath6 = Whole.pmtuPath6For q.pmtu6Slots := cfg6_pmtuPath6 c e4 e6 g4 g6 q
  have boundsC : IpLayerPmtu.TableOk s.host.config.mtu.val tbl := by rw [hcfg]; exact bounds
  have hslotOf : IpLayerPmtu.slotOf q.pmtu6Slots k.destination = dst.val % count := by
    rw [hkd, IpLayerPmtu.slotOf_natBytes _ _ (by have := dst.hmax; simpa using this), sameCount]
  -- The path's estimate is the native active estimate.
  have hest : 0 < count → q.paths.estimate cfg k = IpLayerPmtu.activeEstimate6 s.host entries s.host.now dst := by
    intro hpos
    have hpos' : 0 < q.pmtu6Slots := by rw [sameCount]; exact hpos
    rw [(IpLayerPmtu.estimate_entry cfg hpath hdisc size' hpos' width records' hk6).1, hslotOf]
    have hsl := IpLayerPmtu.slot_held6 s.host.now expiry tbl (dst.val % count)
    change IpLayerPmtu.slot tH (dst.val % count) = _ at hsl
    rw [hsl]
    unfold IpLayerPmtu.activeEstimate6
    dsimp only
    by_cases holds : IpLayerPmtu.holds6Spec (IpLayerPmtu.slot tbl (dst.val % count)) s.host.now expiry
    · simp only [holds, ↓reduceIte, holds.1]
      exact (ite_eq_left holds).symm
    · simp only [holds, ↓reduceIte]
      refine Eq.trans ?_ (ite_eq_right holds).symm
      simpa [IpLayerPmtu.none6] using hmtu6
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
    have hmtu32 : s.host.config.mtu.val < 2 ^ 32 := by rw [hcfg]; omega
    have hmtu6Le : IpLayerPmtu.hostMtu6 s.host ≤ s.host.config.mtu.val := by
      rw [hcfg, ← hmtu6]; exact bounded
    obtain ⟨out, updated, htb_run, hframe, view', tbl', hlow, -, hkeep, -⟩ :=
      host_too_big6_spec mem hinv.memLaws s.host dst t.mtu hmtu32 hmtu6Le hge_v hexp6 entries view boundsC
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
      have hrep : PathReported (hostOf c e4 e6 g4 g6) ipChoices q s.host.now.val r P q.pmtu4 := by
        unfold PathReported
        rw [ite_eq_left hr6]
        refine ⟨rfl, ?_⟩
        rw [ite_eq_right (fun h => absurd h.2 (by rw [hrm]; exact Nat.not_le.mpr hestLt))]
        unfold cachedTooBig6
        rw [ite_eq_right (by omega), hrm]
        exact hrecv
      have hx : x.mtu.val ≠ 0 ∧ s.host.now.val - x.too_big_at.val < expiry.val := by
        refine ⟨by show t.mtu.val ≠ 0; omega, by show s.host.now.val - s.host.now.val < expiry.val; omega⟩
      have hinv' : IpInv mem c e4 e6 g4 g6
          { s with host := { s.host with pmtu6 := p6, has_pmtu6 := b6 } }
          { q with paths := P, pmtu4 := q.pmtu4 } := by
        refine IpInvFrame.inv_frame hinv [.pmtu6, .hasPmtu6] [.paths] (by ip_frame_same) (by ip_frame_same) ?_
        ip_frame_rest
        case paths =>
          obtain ⟨failed, _, routes, redirect⟩ := hinv.paths
          exact ⟨failed, IpLayerPmtu.shape_of_table hok', routes, redirect⟩
        case pmtu =>
          refine ⟨updated, view', sameCount, ?_, ?_⟩
          · show IpLayerPmtu.pmtuPaths (tH.set (IpLayerPmtu.slotOf q.pmtu6Slots k.destination) x) =
              IpLayerPmtu.pmtuPaths (IpLayerPmtu.held6 q.aged expiry (updated.val.take q.pmtu6Slots))
            rw [hslotOf, sameCount, htake, aged, held6_set _ _ _ hx]
          · show IpLayerPmtu.TableOk c.mtu.val (updated.val.take q.pmtu6Slots)
            rw [sameCount, ← hcfg]
            exact tbl'
      exact ⟨_, _, hrun, rfl, rfl, ⟨P, q.pmtu4, hrep, rfl⟩, hinv', rfl, rfl⟩
    · have hcase : t.mtu.val < 1280 ∨ q.pmtu6Slots = 0 ∨ q.paths.estimate cfg k ≤ t.mtu.val := by
        by_cases hz : count = 0
        · exact Or.inr (Or.inl (by rw [sameCount]; exact hz))
        · refine Or.inr (Or.inr ?_)
          rw [hest (Nat.pos_of_ne_zero hz)]
          exact Nat.le_of_not_gt (fun h => hlt ⟨Nat.pos_of_ne_zero hz, h⟩)
      have hdisj : s.host.path_mtu_entries.2.val = 0 ∨
          IpLayerPmtu.activeEstimate6 s.host entries s.host.now dst ≤ t.mtu.val := by
        by_cases hz : count = 0
        · exact Or.inl hz
        · exact Or.inr (Nat.le_of_not_gt (fun h => hlt ⟨Nat.pos_of_ne_zero hz, h⟩))
      obtain ⟨hout, -⟩ := hkeep hdisj
      rw [hout] at hrun
      exact keep hcase hrun
  · have hmtu_u : (UScalar.cast .Usize t.mtu : Usize).val = t.mtu.val := U32.cast_Usize_val_eq t.mtu
    have h1280_v : v6.MTU_MIN.val = 1280 := by rw [IpEffect.v6_MTU_MIN_eq]; rfl
    have hlt_v : t.mtu.val < 1280 := by
      have : ¬ v6.MTU_MIN.val ≤ (UScalar.cast .Usize t.mtu : Usize).val := hge
      omega
    rw [ite_eq_right hge] at hrun
    exact keep (Or.inl hlt_v) hrun

end IpLayerPathReport

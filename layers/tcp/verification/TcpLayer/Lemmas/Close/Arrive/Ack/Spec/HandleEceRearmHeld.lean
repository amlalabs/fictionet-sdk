import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSpec

section AeneasSpecs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for `arrive_ack_with` sub-helpers

Total, named-projection Aeneas `*_spec` lemmas for the sub-helpers invoked by
`arrive.Conn.arrive_ack_with` on non-`SynReceived`, non-`TimeWait` rows
(`Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`):
1. `update_window_scaled_spec`, `update_window_spec`
2. `ingest_sack_blocks_total_spec` (via `assemble.Runs.add` totality + `TcpLayerSackInv.ingest_sack_inv`)
3. `sample_total_spec`, `sample_karn_total_spec`, `sample_from_ack_total_spec` (via `RttProofs.tcp_observe_spec`)
4. `handle_ece_total_spec` (via `TcpLayerSackEcn.handle_ece_rfc` + `TcpLayerArrive.handle_ece_frame`)
-/

/-! ## 1. `update_window_scaled` and `update_window` -/

theorem update_window_scaled_spec (c : conn.Conn B E) (position ack window : U64) :
    ∃ c', arrive.Conn.update_window_scaled iR iM eR eM c position ack window = ok c' ∧
      (let p32 := UInt32.ofNat position.val
       let wl1_32 := UInt32.ofNat c.incarnation.send.wl1.val
       let isNewer : Bool :=
         TcpProtoSpec.lt32 wl1_32 p32 ||
         (decide (wl1_32 = p32) &&
           TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.send.wl2.val) (UInt32.ofNat ack.val))
       c' = if isNewer then { c with incarnation.send := { c.incarnation.send with window := window, wl1 := position, wl2 := ack } }
            else c) := by
  unfold arrive.Conn.update_window_scaled
  obtain ⟨wp, hwp, hwpv⟩ := TcpLayerArrive.wire_val position
  obtain ⟨wl1, hwl1, hwl1v⟩ := TcpLayerArrive.wire_val c.incarnation.send.wl1
  obtain ⟨wl2, hwl2, hwl2v⟩ := TcpLayerArrive.wire_val c.incarnation.send.wl2
  obtain ⟨wa, hwa, hwav⟩ := TcpLayerArrive.wire_val ack
  have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
    rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
  have hwp_eq : UInt32.ofNat wp.val = UInt32.ofNat position.val := by
    apply UInt32.toNat_inj.mp; simp [hwpv]
  have hwl1_eq : UInt32.ofNat wl1.val = UInt32.ofNat c.incarnation.send.wl1.val := by
    apply UInt32.toNat_inj.mp; simp [hwl1v]
  have hwl2_eq : UInt32.ofNat wl2.val = UInt32.ofNat c.incarnation.send.wl2.val := by
    apply UInt32.toNat_inj.mp; simp [hwl2v]
  have hwa_eq : UInt32.ofNat wa.val = UInt32.ofNat ack.val := by
    apply UInt32.toNat_inj.mp; simp [hwav]
  set d := core.num.U32.wrapping_sub wp wl1
  have hd_val : d.val = (wp.val + 4294967296 - wl1.val) % 4294967296 := by
    dsimp only [d]
    rw [core.num.U32.wrapping_sub_val_eq, h32]
    have h1 : wp.val < 4294967296 := wp.hBounds
    have h2 : wl1.val < 4294967296 := wl1.hBounds
    omega
  have hd_zero_iff : d = 0#u32 ↔ UInt32.ofNat c.incarnation.send.wl1.val = UInt32.ofNat position.val := by
    rw [← hwl1_eq, ← hwp_eq]
    have h1 : wp.val < 4294967296 := wp.hBounds
    have h2 : wl1.val < 4294967296 := wl1.hBounds
    constructor
    · intro h0
      have hv : d.val = 0 := by rw [h0]; rfl
      rw [hd_val] at hv
      apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_ofNat']; omega
    · intro heq
      have hv := congrArg UInt32.toNat heq
      simp only [UInt32.toNat_ofNat'] at hv
      apply UScalar.eq_of_val_eq
      change d.val = 0
      rw [hd_val]; omega
  by_cases hd0 : d = 0#u32
  · have hd0' : core.num.U32.wrapping_sub wp wl1 = 0#u32 := hd0
    have heq := hd_zero_iff.mp hd0
    have hlt_f : TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.send.wl1.val) (UInt32.ofNat position.val) = false := by
      rw [heq, TcpLayerArrive.lt32_nat]; simp
    refine ⟨if TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.send.wl2.val) (UInt32.ofNat ack.val)
        then { c with incarnation.send := { c.incarnation.send with window := window, wl1 := position, wl2 := ack } } else c,
      ?_, ?_⟩
    · simp only [hwp, hwl1, bind_ok, lift, hd0', ↓reduceIte, hwl2, hwa, seq_le32_spec, hwl2_eq, hwa_eq]
      by_cases h : TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.send.wl2.val) (UInt32.ofNat ack.val) = true <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte]
    · dsimp only
      rw [hlt_f, heq]
      simp only [Bool.false_or, decide_true, Bool.true_and]
  · have hd0' : core.num.U32.wrapping_sub wp wl1 ≠ 0#u32 := hd0
    have hne : UInt32.ofNat c.incarnation.send.wl1.val ≠ UInt32.ofNat position.val := fun h => hd0 (hd_zero_iff.mpr h)
    have hle_eq : TcpProtoSpec.le32 (UInt32.ofNat (0#u32).val)
        (UInt32.ofNat (core.num.U32.wrapping_sub wp wl1).val) =
        TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.send.wl1.val) (UInt32.ofNat position.val) := by
      change TcpProtoSpec.le32 (UInt32.ofNat (0#u32).val) (UInt32.ofNat d.val) = _
      have hd_ne0 : d.val ≠ 0 := fun hv => hd0 (UScalar.eq_of_val_eq hv)
      have h1 : wp.val < 4294967296 := wp.hBounds
      have h2 : wl1.val < 4294967296 := wl1.hBounds
      have hd_lt : d.val < 4294967296 := d.hBounds
      rw [TcpLayerArrive.le32_nat, TcpLayerArrive.lt32_nat, ← hwl1_eq, ← hwp_eq]
      simp only [UInt32.toNat_ofNat']
      have h0v : (0#u32).val = 0 := rfl
      rw [h0v, Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
        Nat.mod_eq_of_lt (by omega : 0 < 4294967296)]
      by_cases hlt : (wp.val + 4294967296 - wl1.val) % 4294967296 < 2147483648
      · rw [decide_eq_true (by omega), decide_eq_true (by omega)]
      · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    refine ⟨if TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.send.wl1.val) (UInt32.ofNat position.val)
        then { c with incarnation.send := { c.incarnation.send with window := window, wl1 := position, wl2 := ack } } else c,
      ?_, ?_⟩
    · simp only [hwp, hwl1, bind_ok, lift, hd0', ↓reduceIte, seq_le32_spec, hle_eq]
      by_cases h : TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.send.wl1.val) (UInt32.ofNat position.val) = true <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte]
    · simp only [hne, decide_false, Bool.false_and, Bool.or_false]

/-- `take_window` (RFC 9293 §3.10.7.4, §3.8.6), from the step of
`update_window_scaled` it makes first (`c1`). When that step leaves SND.WL1
and SND.WL2 at the segment's position and ACK, the result is `c1`. Otherwise
SND.WND, an offset from SND.UNA, shrinks by the octets acknowledged,
saturating at zero, so the right edge stays where it was; when that leaves it
zero, `zwp_acked` runs on the shrunk connection. -/
theorem take_window_spec (c c1 : conn.Conn B E) (position una ack window : U64)
    (hua : una.val ≤ ack.val)
    (hc1 : arrive.Conn.update_window_scaled iR iM eR eM c position ack window = ok c1) :
    (c1.incarnation.send.wl1 = position ∧ c1.incarnation.send.wl2 = ack →
      arrive.Conn.take_window iR iM eR eM c position una ack window = ok c1) ∧
    (¬ (c1.incarnation.send.wl1 = position ∧ c1.incarnation.send.wl2 = ack) →
      ∃ w : U64, w.val = c.incarnation.send.window.val - (ack.val - una.val) ∧
        (w.val ≠ 0 → arrive.Conn.take_window iR iM eR eM c position una ack window =
          ok { c1 with incarnation.send := { c1.incarnation.send with window := w } }) ∧
        (w.val = 0 → arrive.Conn.take_window iR iM eR eM c position una ack window =
          alive.Conn.zwp_acked iR iM eR eM { c1 with incarnation.send := { c1.incarnation.send with window := w } })) := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun hk => ?_⟩
  · unfold arrive.Conn.take_window
    rw [hc1, bind_ok]
    simp [h1, h2]
  · obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.sub_spec (x := ack) (y := una) (by omega))
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (TcpLayerAcceptable.sub0_spec c.incarnation.send.window i)
    have hcond : ((c1.incarnation.send.wl1 != position) || (c1.incarnation.send.wl2 != ack)) = true := by
      by_cases h1 : c1.incarnation.send.wl1 = position
      · have h2 : c1.incarnation.send.wl2 ≠ ack := fun h2 => hk ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    refine ⟨w, by rw [hwv, hiv.1], fun hz => ?_, fun hz => ?_⟩
    · have hw0 : (w = 0#u64) = False := by
        apply propext; constructor
        · intro h; exact hz (by rw [h]; rfl)
        · intro h; exact h.elim
      unfold arrive.Conn.take_window
      rw [hc1, bind_ok]
      simp only [hcond, ↓reduceIte, hi, bind_ok, hw, hw0]
    · have hw0 : w = 0#u64 := UScalar.eq_of_val_eq (by rw [hz]; rfl)
      unfold arrive.Conn.take_window
      rw [hc1, bind_ok]
      simp only [hcond, ↓reduceIte, hi, bind_ok, hw, hw0]

theorem smoothed_rtt_total (t : fictionet_core.rtt.Tcp) :
    ∃ o : Option U64, fictionet_core.rtt.Tcp.smoothed_rtt t = ok o := by
  unfold fictionet_core.rtt.Tcp.smoothed_rtt
  cases h : t.estimate with
  | none => exact ⟨none, rfl⟩
  | some est =>
    have hnz : fictionet_core.rtt.SCALE.val ≠ 0 := by unfold fictionet_core.rtt.SCALE; decide
    obtain ⟨q, hq, _⟩ := ok_of_spec (UScalar.div_ceil.spec est.smoothed.upper fictionet_core.rtt.SCALE hnz)
    exact ⟨some (UScalar.cast .U64 q), by simp only [core.num.U128.div_ceil, hq, bind_ok, lift]⟩

theorem ep_round_check_ok (c : conn.Conn B E) (covered : Bool) :
    ∃ d, arrive.Conn.ep_round_check iR iM eR eM c covered = ok d := by
  unfold arrive.Conn.ep_round_check
  cases c.incarnation.congestion.repair <;> simp only [bind_ok, uncurry_apply_pair] <;>
    split <;> exact ⟨_, rfl⟩

theorem ep_round_check_total (c : conn.Conn B E) (covered : Bool) :
    ∃ segments : U64,
      arrive.Conn.ep_round_check iR iM eR eM c covered =
        ok { c with incarnation.send_cold.ep_seg_sent := segments } := by
  obtain ⟨d, hd⟩ := ep_round_check_ok iR iM eR eM c covered
  obtain ⟨count, rfl⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM c d covered hd
  exact ⟨count, hd⟩

theorem ep_round_ack_total (c : conn.Conn B E) (ack : U64) :
    ∃ segments : U64,
      arrive.Conn.ep_round_ack iR iM eR eM c ack =
        ok { c with incarnation.send_cold.ep_seg_sent := segments } := by
  unfold arrive.Conn.ep_round_ack
  exact ep_round_check_total iR iM eR eM c _

/-! ## 3. Total `sample`, `sample_karn`, and `sample_from_ack` -/

/-- An RTT observation at or after its send moves the estimator and records the minimum sample. -/
theorem observe_rtt_ok (c : conn.Conn B E) (obs : fictionet_core.rtt.TcpSample)
    (t : fictionet_core.rtt.Tcp) (hle : obs.sent_at.val ≤ obs.acknowledged_at.val)
    (ht : fictionet_core.rtt.Tcp.observe c.incarnation.rtt_config c.incarnation.rtt obs = ok t) :
    ∃ m : U64, arrive.Conn.observe_rtt iR iM eR eM c obs =
      ok { c with incarnation.rtt := t, incarnation.min_rtt_sample := some m } := by
  unfold arrive.Conn.observe_rtt
  obtain ⟨e, he, -⟩ := ok_of_spec (UScalar.sub_spec (x := obs.acknowledged_at) (y := obs.sent_at) hle)
  rw [he, bind_ok]
  cases hm : c.incarnation.min_rtt_sample with
  | none => exact ⟨e, by simp only [hm, bind_ok, ht]⟩
  | some p =>
    unfold seq.min64
    by_cases hlt : p < e
    · exact ⟨p, by simp only [hm, hlt, ↓reduceIte, bind_ok, ht]⟩
    · exact ⟨e, by simp only [hm, hlt, ↓reduceIte, bind_ok, ht]⟩

theorem sample_total_spec (c : conn.Conn B E) (echo : U32)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ rtt' m, arrive.Conn.sample iR iM eR eM c echo =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m } ∧
      (RttProofs.tcp rtt').Bounded ∧
      (∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
        let r := core.num.U32.wrapping_sub tv echo
        (r.val ≥ 2147483648 → rtt' = c.incarnation.rtt) ∧
        (r.val < 2147483648 →
          RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
            (RttProofs.tcp c.incarnation.rtt)
            (RttProofs.sample
              { sent_at := 0#u64, acknowledged_at := core.convert.num.FromU64U32.from r,
                retransmitted := false, timestamp_disambiguated := true }))) := by
  obtain ⟨tv, htv, _⟩ := tx_tsval_spec iR iM eR eM c
  set r := core.num.U32.wrapping_sub tv echo
  by_cases hge : r >= 2147483648#u32
  · have hgev : (core.num.U32.wrapping_sub tv echo).val ≥ 2147483648 := hge
    dsimp only [r] at hge
    refine ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, ?_, hbound, fun tv0 htv0 => by
      rw [htv] at htv0; obtain rfl := Result.ok_injective htv0
      exact ⟨fun _ => rfl, fun hlt => by omega⟩⟩
    unfold arrive.Conn.sample
    simp only [htv, bind_ok, lift, hge, ↓reduceIte]
  · have hltv : (core.num.U32.wrapping_sub tv echo).val < 2147483648 := by
      have : ¬ (r.val ≥ 2147483648) := hge; dsimp only [r] at this; omega
    dsimp only [r] at hge
    let obs : fictionet_core.rtt.TcpSample :=
      { sent_at := 0#u64, acknowledged_at := core.convert.num.FromU64U32.from r,
        retransmitted := false, timestamp_disambiguated := true }
    obtain ⟨rtt', hrtt', hrtt'_eq⟩ := ok_of_spec
      (RttProofs.tcp_observe_spec c.incarnation.rtt_config c.incarnation.rtt obs hvalid hbound)
    have hrep : (RttProofs.sample obs).Representable := by
      simp only [RttProofs.sample, RttSpec.Tcp.Sample.Representable, RttSpec.clockLimit]
      constructor <;> scalar_tac
    have hbound' : (RttProofs.tcp rtt').Bounded := by
      rw [hrtt'_eq]
      exact RttSpec.FiniteTcp.observe_bounded ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
        (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample obs) hbound hrep
    obtain ⟨m, hm⟩ := observe_rtt_ok iR iM eR eM c obs rtt' (by dsimp only [obs]; simp) hrtt'
    refine ⟨rtt', some m, ?_, hbound', fun tv0 htv0 => by
      rw [htv] at htv0; obtain rfl := Result.ok_injective htv0
      exact ⟨fun h => by omega, fun _ => hrtt'_eq⟩⟩
    unfold arrive.Conn.sample
    dsimp only [obs, r] at hm
    simp only [htv, bind_ok, lift, hge, ↓reduceIte, hm]

theorem sample_karn_total_spec (c : conn.Conn B E)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ rtt' m, arrive.Conn.sample_karn iR iM eR eM c =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } } ∧
      (RttProofs.tcp rtt').Bounded ∧
      (c.now.val < c.incarnation.karn.sent_at.val → rtt' = c.incarnation.rtt) ∧
      (c.incarnation.karn.sent_at.val ≤ c.now.val →
        RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
          (RttProofs.tcp c.incarnation.rtt)
          (RttProofs.sample
            { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
              retransmitted := false, timestamp_disambiguated := false })) := by
  unfold arrive.Conn.sample_karn
  by_cases hlt : c.now < c.incarnation.karn.sent_at
  · have hltv : c.now.val < c.incarnation.karn.sent_at.val := hlt
    exact ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, by simp [hlt], hbound, fun _ => rfl,
      fun h => by omega⟩
  · have hgev : c.incarnation.karn.sent_at.val ≤ c.now.val := by
      have : ¬ (c.now.val < c.incarnation.karn.sent_at.val) := hlt; omega
    let obs : fictionet_core.rtt.TcpSample :=
      { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
        retransmitted := false, timestamp_disambiguated := false }
    obtain ⟨rtt', hrtt', hrtt'_eq⟩ := ok_of_spec
      (RttProofs.tcp_observe_spec c.incarnation.rtt_config c.incarnation.rtt obs hvalid hbound)
    have hrep : (RttProofs.sample obs).Representable := by
      simp only [RttProofs.sample, RttSpec.Tcp.Sample.Representable, RttSpec.clockLimit]
      constructor <;> scalar_tac
    have hbound' : (RttProofs.tcp rtt').Bounded := by
      rw [hrtt'_eq]
      exact RttSpec.FiniteTcp.observe_bounded ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
        (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample obs) hbound hrep
    obtain ⟨m, hm⟩ := observe_rtt_ok iR iM eR eM
      { c with incarnation.karn := { c.incarnation.karn with active := false } } obs rtt' hgev hrtt'
    dsimp only [obs] at hm
    exact ⟨rtt', some m, by simp only [hlt, ↓reduceIte]; exact hm, hbound',
      fun h => by omega, fun _ => hrtt'_eq⟩

/-- Subtracting a timestamp emitted with the same connection offset gives
elapsed time modulo the wire clock period. -/
theorem ack_timestamp_elapsed (c : conn.Conn B E) {tv echo : U32} {sent : Nat}
    (current : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (encoded : UInt32.ofNat echo.val =
      UInt32.ofNat sent + UInt32.ofNat c.incarnation.send_cold.ts_offset.val)
    (chronology : sent ≤ c.now.val) :
    (core.num.U32.wrapping_sub tv echo).val = (c.now.val - sent) % 4294967296 := by
  obtain ⟨actual, written, encoding⟩ := tx_tsval_spec iR iM eR eM c
  rw [current] at written
  obtain rfl := Result.ok_injective written
  change UInt32.ofNat tv.val =
    UInt32.ofNat c.now.val + UInt32.ofNat c.incarnation.send_cold.ts_offset.val at encoding
  have nowWire := congrArg UInt32.toNat encoding
  have sentWire := congrArg UInt32.toNat encoded
  have tvBound : tv.val < 4294967296 := tv.hBounds
  have echoBound : echo.val < 4294967296 := echo.hBounds
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat'] at nowWire sentWire
  rw [Nat.mod_eq_of_lt tvBound] at nowWire
  rw [Nat.mod_eq_of_lt echoBound] at sentWire
  rw [core.num.U32.wrapping_sub_val_eq]
  have period : UScalar.size UScalarTy.U32 = 4294967296 := by
    rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
    rfl
  rw [period]
  omega

#print axioms ack_timestamp_elapsed

/-! ## 4. Total `loss_threshold`, `cubic_w_max_update`, `cubic_on_ece`, and `handle_ece` -/

theorem seq_min64_spec (a b : U64) : ∃ v : U64, seq.min64 a b = ok v ∧ v.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · have hv : a.val < b.val := h; exact ⟨a, by simp only [h, ↓reduceIte], by omega⟩
  · have hv : ¬ (a.val < b.val) := h; exact ⟨b, by simp only [h, ↓reduceIte], by omega⟩

theorem seq_max64_spec (a b : U64) : ∃ v : U64, seq.max64 a b = ok v ∧ v.val = max a.val b.val := by
  unfold seq.max64
  by_cases h : a < b
  · have hv : a.val < b.val := h; exact ⟨b, by simp only [h, ↓reduceIte], by omega⟩
  · have hv : ¬ (a.val < b.val) := h; exact ⟨a, by simp only [h, ↓reduceIte], by omega⟩

theorem timers_settle_spec (t : conn.Timers) :
    ∃ w : U64, conn.Timers.settle t = ok { t with wake := w } ∧
      w.val = min t.retransmit.val (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) := by
  unfold conn.Timers.settle
  obtain ⟨first, h1, h1v⟩ := seq_min64_spec t.retransmit t.persist
  obtain ⟨second, h2, h2v⟩ := seq_min64_spec t.time_wait t.ack
  obtain ⟨i, h3, h3v⟩ := seq_min64_spec first second
  obtain ⟨i1, h4, h4v⟩ := seq_min64_spec i t.idle
  refine ⟨i1, by simp only [h1, bind_ok, h2, h3, h4], ?_⟩
  omega

theorem conn_rto_ms_spec (c : conn.Conn B E) :
    ∃ rto : U64, conn.Conn.rto_ms iR iM eR eM c = ok rto := by
  obtain ⟨r128, hr128, _⟩ := ok_of_spec (RttProofs.tcp_rto_spec c.incarnation.rtt)
  unfold conn.Conn.rto_ms
  simp only [hr128, bind_ok, lift]
  split <;> exact ⟨_, rfl⟩

theorem loss_threshold_total_spec (flight mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ th : U64, congestion.loss_threshold flight mss = ok th ∧
      th.val = max (flight.val / 2) (2 * mss.val) := by
  unfold congestion.loss_threshold
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have h2 : (2#u64).val = 2 := rfl
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := flight) (y := 2#u64) (by decide)
  obtain ⟨m2, hm2, hm2v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [h2, hmax64]; omega))
  obtain ⟨th, hth, hthv⟩ := seq_max64_spec q m2
  refine ⟨th, ?_, by rw [hthv, hqv, hm2v, h2]⟩
  simp only [hq, bind_ok, hm2, hth]

theorem cubic_w_max_update_total_spec (cwnd w_max : U64) (fast_convergence : Bool) :
    ∃ w' : U64, congestion.cubic_w_max_update cwnd w_max fast_convergence = ok w' := by
  unfold congestion.cubic_w_max_update
  by_cases h : fast_convergence && decide (cwnd < w_max)
  · simp only [h, ↓reduceIte, lift, bind_ok]
    have hmax128 : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have hcw : (UScalar.cast .U128 cwnd).val < 2 ^ 64 := by
      rw [UScalar.cast_val_eq]
      have hb : cwnd.val < 2 ^ 64 := cwnd.hBounds
      simp only [UScalarTy.numBits]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hb
    have h17 : (17#u128).val = 17 := rfl
    obtain ⟨i1, hi1, _⟩ := ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .U128 cwnd) (y := 17#u128) (by rw [h17, hmax128]; omega))
    obtain ⟨i2, hi2, _⟩ := UScalar.div_spec (x := i1) (y := 20#u128) (by decide)
    exact ⟨UScalar.cast .U64 i2, by simp only [hi1, bind_ok, hi2]⟩
  · exact ⟨cwnd, by simp only [h, Bool.false_eq_true, ↓reduceIte]⟩

theorem cubic_on_ece_total_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_on_ece c cb flight = ok (c', cb') ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.recovery = c.recovery ∧
      c'.repair = c.repair ∧ c'.round_end = c.round_end ∧
      c'.duplicate_acks = c.duplicate_acks := by
  unfold congestion.cubic_on_ece
  obtain ⟨w', hw'⟩ := cubic_w_max_update_total_spec c.cwnd cb.w_max cb.fast_convergence
  have hmax128 : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hfl : (UScalar.cast .U128 flight).val < 2 ^ 64 := by
    rw [UScalar.cast_val_eq]
    have hb : flight.val < 2 ^ 64 := flight.hBounds
    simp only [UScalarTy.numBits]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hb
  have h7 : (7#u128).val = 7 := rfl
  have h2 : (2#u64).val = 2 := rfl
  obtain ⟨i2, hi2, _⟩ := ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 flight) (y := 7#u128) (by rw [h7, hmax128]; omega))
  obtain ⟨i3, hi3, _⟩ := UScalar.div_spec (x := i2) (y := 10#u128) (by decide)
  set raw := UScalar.cast .U64 i3
  obtain ⟨i4, hi4, _⟩ := seq_max64_spec raw c.mss
  obtain ⟨i5, hi5, _⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := c.mss) (by rw [h2, hmax64]; omega))
  obtain ⟨i6, hi6, _⟩ := seq_max64_spec raw i5
  refine ⟨{ c with cwnd := i4, ssthresh := i6 },
    { cb with w_max := w', cwnd_prior := c.cwnd, epoch_active := false, cwnd_cnt := 0#u64, est_rem := 0#u64 },
    ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [raw] at hi4 hi6
  simp only [hw', bind_ok, lift, hi2, hi3, hi4, hi5, hi6]

/-- ECE does not start or end loss recovery and does not change its duplicate
ACK count or repair mode. Its congestion update only reduces the current window or threshold. -/
structure EceAckFrame (old new : congestion.Congestion) : Prop where
  mss_kept : new.mss = old.mss
  recover_kept : new.recover = old.recover
  recovery_kept : new.recovery = old.recovery
  duplicate_acks_kept : new.duplicate_acks = old.duplicate_acks
  cwnd_le : new.cwnd.val ≤ old.cwnd.val
  ssthresh_le : new.ssthresh.val ≤ old.ssthresh.val
  repair_kept : new.repair = old.repair

theorem EceAckFrame.refl (state : congestion.Congestion) : EceAckFrame state state where
  mss_kept := rfl
  recover_kept := rfl
  recovery_kept := rfl
  duplicate_acks_kept := rfl
  cwnd_le := le_rfl
  ssthresh_le := le_rfl
  repair_kept := rfl

/-- `handle_ece` inside the reduced window (SND.UNA below `reduced_until`, or
the data end at most `reduced_until`) returns at its guard and leaves the row
as it was (RFC 3168 section 6.1.2: at most one reduction per window of data). -/
theorem handle_ece_guard_same {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (hg : x.send.una.val < x.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) :
    d = x := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · exact (TcpLayerArrive.ok_inj h).symm
  rename_i hnoguard
  exact absurd (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hg with hg | hg
    · exact Or.inl (Or.inr hg)
    · exact Or.inr hg) hnoguard

/-- `handle_ece` while our SYN is unacknowledged (SND.UNA = ISS) returns at its guard and
leaves the row as it was: nothing we sent before then was ECN-Capable (RFC 3168 section
6.1.1), so ECN-Echo reports nothing about our data (arrive.rs `handle_ece`, its
`syn_unacked` guard). -/
theorem handle_ece_syn_unacked {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (hui : x.send.una = x.send.iss) :
    d = x := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · exact (TcpLayerArrive.ok_inj h).symm
  rename_i hnoguard
  exact absurd (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl hui)) hnoguard

/-- `handle_ece` moves the retransmission deadline only on a cut at one segment, and
there it sets the RFC 3168 section 6.1.2 hold (arrive.rs `handle_ece`: `timer_hold = true`
before `set_retransmit`). -/
theorem handle_ece_rearm_held {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    d.timers.retransmit = x.timers.retransmit ∨ d.ecn.timer_hold = true := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← TcpLayerArrive.ok_inj h]; exact Or.inl rfl
  obtain ⟨flight, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  split at h
  · obtain ⟨rto, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨self1, hself1, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨⟨i1, cc1⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
    have he : self1.ecn =
        ({ x.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd x.send, timer_hold := true } :
          conn.EcnState) := by
      split at hself1
      · unfold conn.Conn.set_retransmit at hself1
        obtain ⟨t, -, hself1⟩ := TcpLayerArrive.bind_ok_inv hself1
        rw [← TcpLayerArrive.ok_inj hself1]
      · rw [← TcpLayerArrive.ok_inj hself1]
    rw [hm]
    dsimp only
    rw [he]
    exact Or.inr rfl
  · obtain ⟨⟨ci, ci1, ci2, ci3, cr, ci4, ci5, cr1, cb_out⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
    rw [hm]
    exact Or.inl rfl

/-- A saturated hold came from a retained deadline or an allocation with the
pre-ACK timeout estimate. -/
def EcnHoldSource {B E : Type} (row : conn.Conn B E) : Prop :=
  (row.ecn.timer_hold = true ∧ row.timers.retransmit = seq.FAR) ∨
    core.num.U64.saturating_add row.now (connRtoU64 row) = seq.FAR

/-- The source of a saturated pacing deadline after processing an ACK. -/
def AckHoldSource {B E : Type} (before after : conn.Conn B E) : Prop :=
  after.ecn.timer_hold = true → after.timers.retransmit = seq.FAR →
    EcnHoldSource before ∨ seq.FAR.val ≤ after.now.val + max 1000 after.rtt.rto.val

/-- A partial ACK leaves a finite timer, a saturated allocation after RTT
sampling, or a held timer whose saturated deadline originated before sampling. -/
def AckRtoArmed {B E : Type} (before after : conn.Conn B E) : Prop :=
  after.timers.retransmit ≠ seq.FAR ∨
    seq.FAR.val ≤ after.now.val + max 1000 after.rtt.rto.val ∨
    (after.ecn.timer_hold = true ∧ EcnHoldSource before)

end AeneasSpecs
end TcpLayerTopCloseArriveAckSpec

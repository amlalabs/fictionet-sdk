import FictionetLayerTcp
import Library
import TcpLayer.Effect.Icmp.PathMtu
import TcpLayer.Effect.Icmp.Constants
import TcpLayer.Effect.Arrive.Constants

/-! # `Conn::limit_segment` for a size refusal

IP refused a SEND as larger than it may send whole and named the most
transport octets it takes, `cap` (RFC 9293 section 3.7.1: MMS_S, the
largest transport message IP can send). `limit_segment` with
`Limit::Segment cap` takes `cap - 20` as the path MSS: a limit leaving fewer
than `MIN_DEVICE_MSS` (28) octets changes nothing (`SegmentLimitRun.small`);
otherwise the path MSS and the send MSS are lowered to what the limit
leaves (each lowered only; a lowered send MSS owes a segment) and the
congestion state follows the new SMSS (`TcpEffect.PathWindow`), the same
write `path_mtu` makes (`TcpEffect.pathWritten`), with no floor of 512
(`SegmentLimitRun.written`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The options every segment of the row carries, as `limit_segment` reads them. -/
def segmentOptions (self : conn.Conn B E) : U64 :=
  match self.incarnation.agreed.stamps with
  | .Off => 0#u64
  | .On => arrive.TIMESTAMPS_LEN

theorem segmentOptions_val (self : conn.Conn B E) :
    (segmentOptions self).val = match self.incarnation.agreed.stamps with | .Off => 0 | .On => 12 := by
  unfold segmentOptions; split
  · rfl
  · exact arrive.TIMESTAMPS_LEN_val

/-- What a run of `limit_segment` with `Limit::Segment cap` left the row as. -/
inductive SegmentLimitRun (self : conn.Conn B E) (cap : U32) : conn.Conn B E → Prop
  /-- The limit leaves fewer than `MIN_DEVICE_MSS` octets: the row as it was. -/
  | small (below : cap.val - 20 < 28) : SegmentLimitRun self cap self
  /-- The limit is written: path MSS `rawMss`, send MSS `mss`. -/
  | written {rawMss mss : U64} {c : congestion.Congestion}
      (atLeast : 28 ≤ cap.val - 20)
      (rawMssVal : rawMss.val = cap.val - 20)
      (mssVal : mss.val = rawMss.val - (segmentOptions self).val)
      (window : TcpEffect.PathWindow self mss c) :
      SegmentLimitRun self cap (TcpEffect.pathWritten self rawMss mss c)

/-- A run of `lower_send_mss` with `options` at most the raw MSS is the
`path_mtu` write. -/
theorem lower_send_mss_effect (self : conn.Conn B E) (raw options : U64) (after : conn.Conn B E)
    (fits : options.val ≤ raw.val)
    (run : icmp.Conn.lower_send_mss iR iM eR eM self raw options = ok after) :
    ∃ (mss : U64) (c : congestion.Congestion), mss.val = raw.val - options.val ∧
      TcpEffect.PathWindow self mss c ∧ after = TcpEffect.pathWritten self raw mss c := by
  obtain ⟨mss, hmss, hmssv⟩ := Library.ok_of_spec (UScalar.sub_spec (x := raw) (y := options)
    (by scalar_tac))
  have mssRead : mss.val = raw.val - options.val := by scalar_tac
  have pathMss : (if raw < self.incarnation.send_cold.path_mss then ok raw
      else ok self.incarnation.send_cold.path_mss : Result U64) =
      ok (if raw < self.incarnation.send_cold.path_mss then raw
        else self.incarnation.send_cold.path_mss) := by
    split <;> rfl
  have sendMss : (if mss < self.incarnation.agreed.send_mss then ok (mss, true)
      else ok (self.incarnation.agreed.send_mss, self.owes) : Result (U64 × Bool)) =
      ok (if mss < self.incarnation.agreed.send_mss then mss else self.incarnation.agreed.send_mss,
        if mss < self.incarnation.agreed.send_mss then true else self.owes) := by
    split <;> rfl
  unfold icmp.Conn.lower_send_mss at run
  rw [pathMss, bind_ok, hmss, bind_ok, sendMss, bind_ok] at run
  simp only [uncurry_apply_pair] at run
  refine ⟨mss, ?_⟩
  by_cases below : mss < self.incarnation.congestion.mss
  · rw [ite_eq_left below] at run
    have flagged : ∀ (st : conn.State) (flag : Bool),
        (st = .SynReceived ↔ flag = true) →
        ((flag || decide (self.incarnation.send.una = self.incarnation.send.iss)) = true ↔
          (st = .SynReceived ∨ self.incarnation.send.una = self.incarnation.send.iss)) := by
      intro st flag h
      cases flag <;> simp_all
    cases hs : self.incarnation.state <;> simp only [hs, bind_ok, uncurry_apply_pair] at run <;>
    · by_cases before : TcpEffect.pathBeforeData self
      · have before' := before
        unfold TcpEffect.pathBeforeData at before'
        rw [ite_eq_left (by simp_all)] at run
        obtain ⟨c, lowered, run⟩ := Library.bind_ok_inv run
        refine ⟨c, mssRead, .beforeData below before lowered, ?_⟩
        rw [← Library.ok_inj run]
        unfold TcpEffect.pathWritten
        simp only [← hs]
      · have before' := before
        unfold TcpEffect.pathBeforeData at before'
        rw [ite_eq_right (by simp_all)] at run
        simp only [lift, bind_ok] at run
        by_cases synAcked : self.incarnation.send.una =
            core.num.U64.saturating_add self.incarnation.send.iss 1#u64
        · rw [ite_eq_left synAcked] at run
          obtain ⟨c, lowered, run⟩ := Library.bind_ok_inv run
          refine ⟨c, mssRead, .afterSyn below before synAcked lowered, ?_⟩
          rw [← Library.ok_inj run]
          unfold TcpEffect.pathWritten
          simp only [← hs]
        · rw [ite_eq_right synAcked] at run
          refine ⟨_, mssRead, .afterData below before synAcked, ?_⟩
          rw [← Library.ok_inj run]
          unfold TcpEffect.pathWritten
          simp only [← hs]
  · rw [ite_eq_right below] at run
    refine ⟨_, mssRead, .kept below, ?_⟩
    rw [← Library.ok_inj run]
    rfl

/-- `limit_segment` with `Limit::Segment cap`: a limit leaving fewer than
`MIN_DEVICE_MSS` (28) octets leaves the row; any other is `lower_send_mss` of
`cap - 20` with the options every segment of the row carries. -/
theorem limit_segment_eq (self : conn.Conn B E) (cap : U32) (total header : U16) :
    ∃ raw : U64, raw.val = cap.val - 20 ∧
      icmp.Conn.limit_segment iR iM eR eM self (.Segment cap) total header =
        if cap.val - 20 < 28 then ok self
        else icmp.Conn.lower_send_mss iR iM eR eM self raw (segmentOptions self) := by
  have rawVal : (core.num.U64.saturating_sub (core.convert.num.FromU64U32.from cap) 20#u64).val =
      cap.val - 20 := by
    rw [Library.u64_saturating_sub_val, core.convert.num.FromU64U32.from_val_eq]; rfl
  unfold icmp.Conn.limit_segment segmentOptions
  simp only [lift, bind_ok]
  generalize core.num.U64.saturating_sub (core.convert.num.FromU64U32.from cap) 20#u64 = raw at rawVal ⊢
  refine ⟨raw, rawVal, ?_⟩
  have floor : raw < icmp.MIN_DEVICE_MSS ↔ cap.val - 20 < 28 := by
    have := icmp.MIN_DEVICE_MSS_val; scalar_tac
  simp only [floor]
  split
  · rfl
  · cases stamps : self.incarnation.agreed.stamps <;> simp only [bind_ok, uncurry_apply_pair] <;>
      exact congrArg (icmp.Conn.lower_send_mss iR iM eR eM · raw _) (by rw [← stamps])

/-- A run of `limit_segment` with `Limit::Segment cap` is a `SegmentLimitRun`. -/
theorem limit_segment_effect (self : conn.Conn B E) (cap : U32) (total header : U16)
    (after : conn.Conn B E)
    (run : icmp.Conn.limit_segment iR iM eR eM self (.Segment cap) total header = ok after) :
    SegmentLimitRun self cap after := by
  obtain ⟨raw, rawVal, eq⟩ := limit_segment_eq iR iM eR eM self cap total header
  rw [eq] at run
  split at run
  next small => exact Library.ok_inj run ▸ .small small
  next atLeast =>
    have options := segmentOptions_val self
    obtain ⟨mss, c, mssVal, window, rfl⟩ := lower_send_mss_effect iR iM eR eM self raw _ after
      (by split at options <;> omega) run
    exact .written (by omega) rawVal mssVal window

end TcpLayerSizeRefusal

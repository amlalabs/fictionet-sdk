import TcpLayer.Effect.Alive.ResendUntil
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersEmitSent

/-- The zero-window probe mark after `Conn::sent_cold` (`sent_zwp`, output.rs): with the cold
tail live (not the initial-window early return), one octet sent at SND.UNA with no SYN into a zero send
window marks a probe seen; otherwise the mark is kept. -/
theorem sent_cold_probe_seen {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (live : row.incarnation.send.window = 0#u64 →
      ¬ (row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
        row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8))
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.probe_seen =
      (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ TcpEffect.ProbeText row.incarnation.send plan
        then true else row.incarnation.retrans.probe_seen) := by
  have tail (before : conn.Conn B E)
      (h : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent)
      (hs : before.incarnation.send = row.incarnation.send)
      (hp : before.incarnation.retrans.probe_seen = row.incarnation.retrans.probe_seen) :
      sent.incarnation.retrans.probe_seen =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧ TcpEffect.ProbeText row.incarnation.send plan
          then true else row.incarnation.retrans.probe_seen) := by
    obtain ⟨r', h', facts⟩ :=
      sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    obtain rfl := ok_inj (h.symm.trans h')
    rw [facts.probe_seen, hs, hp]
  obtain ⟨_, hcnt⟩ := sent_cold_counted bR bM eR eM run
  rw [sent_cold_eq bR bM eR eM row plan prevMax endSeq now hcnt] at run
  split at run
  · split at run
    · rename_i h1 h2
      obtain rfl := ok_inj run
      by_cases hw : row.incarnation.send.window = 0#u64
      · exact absurd ⟨bne_iff_ne.mp h1, h2⟩ (live hw)
      · simp [hw]
    · exact tail _ run rfl rfl
  · exact tail _ run rfl rfl

/-- The cold send starts the zero-window probe clock at `now` exactly when the window is zero,
the segment carries no SYN, covers SND.UNA, and the clock was off (`sent_zwp`). -/
theorem sent_cold_probe_since {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (live : row.incarnation.send.window = 0#u64 →
      ¬ (row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
        row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8))
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.probe_since =
      (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
          plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
          row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
        then now else row.incarnation.retrans.probe_since) := by
  have tail (before : conn.Conn B E)
      (h : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent)
      (hw : before.incarnation.send.window = row.incarnation.send.window)
      (hu : before.incarnation.send.una = row.incarnation.send.una)
      (hp : before.incarnation.retrans.probe_since = row.incarnation.retrans.probe_since) :
      sent.incarnation.retrans.probe_since =
        (if row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
            plan.seq.val < endSeq.val ∧ plan.seq.val ≤ row.incarnation.send.una.val ∧
            row.incarnation.send.una.val < endSeq.val ∧ row.incarnation.retrans.probe_since = seq.FAR
          then now else row.incarnation.retrans.probe_since) := by
    obtain ⟨r', h', facts⟩ :=
      sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    obtain rfl := ok_inj (h.symm.trans h')
    rw [facts.probe_since_eq, hw, hu, hp]
  obtain ⟨_, hcnt⟩ := sent_cold_counted bR bM eR eM run
  rw [sent_cold_eq bR bM eR eM row plan prevMax endSeq now hcnt] at run
  split at run
  · split at run
    · rename_i h1 h2
      obtain rfl := ok_inj run
      by_cases hw : row.incarnation.send.window = 0#u64
      · exact absurd ⟨bne_iff_ne.mp h1, h2⟩ (live hw)
      · simp [hw]
    · exact tail _ run rfl rfl rfl
  · exact tail _ run rfl rfl rfl

/-- Cold send bookkeeping preserves both timer origins and the last send clock. -/
theorem sent_cold_history_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∧
      sent.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions ∧
      sent.incarnation.last_send = row.incarnation.last_send ∧
      sent.incarnation.retrans.una_since = row.incarnation.retrans.una_since := by
  have tailKeeps (before : conn.Conn B E)
      (tail : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent) :
      sent.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since ∧
        sent.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions ∧
        sent.incarnation.last_send = before.incarnation.last_send ∧
        sent.incarnation.retrans.una_since = before.incarnation.retrans.una_since := by
    obtain ⟨actual, executed, facts⟩ :=
      sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    rw [tail] at executed
    obtain rfl := Result.ok_injective executed
    exact ⟨congrArg Prod.snd facts.kept.retrans_clocks, facts.kept.retransmissions,
      facts.kept.last_send, congrArg Prod.fst facts.kept.retrans_clocks⟩
  obtain ⟨_, hcnt⟩ := sent_cold_counted bR bM eR eM run
  rw [sent_cold_eq bR bM eR eM row plan prevMax endSeq now hcnt] at run
  split at run
  · split at run
    · obtain rfl := Result.ok_injective run
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have kept := tailKeeps _ run
      exact kept
  · have kept := tailKeeps _ run
    exact kept

/-- The cold send keeps the count of retransmissions and the R2 time of the SYN. -/
theorem sent_cold_resend_limits {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    TcpEffect.resendLimits sent.incarnation.retrans = TcpEffect.resendLimits row.incarnation.retrans := by
  have tailKeeps (before : conn.Conn B E)
      (tail : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent) :
      TcpEffect.resendLimits sent.incarnation.retrans =
        TcpEffect.resendLimits before.incarnation.retrans := by
    obtain ⟨actual, executed, facts⟩ :=
      sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    rw [tail] at executed
    obtain rfl := Result.ok_injective executed
    exact Prod.ext facts.kept.retransmissions
      (Prod.ext (congrArg Prod.snd facts.kept.retrans_clocks) facts.kept.r2_syn_ms)
  obtain ⟨_, hcnt⟩ := sent_cold_counted bR bM eR eM run
  rw [sent_cold_eq bR bM eR eM row plan prevMax endSeq now hcnt] at run
  split at run
  · split at run
    · obtain rfl := Result.ok_injective run
      rfl
    · have kept := tailKeeps _ run
      exact kept
  · have kept := tailKeeps _ run
    exact kept

/-- The cold send keeps the R1 reported mark. -/
theorem sent_cold_r1_advised {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised := by
  have tailKeeps (before : conn.Conn B E)
      (tail : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent) :
      sent.incarnation.retrans.r1_advised = before.incarnation.retrans.r1_advised := by
    obtain ⟨actual, executed, facts⟩ :=
      sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    rw [tail] at executed
    obtain rfl := Result.ok_injective executed
    exact facts.kept.r1_advised
  obtain ⟨_, hcnt⟩ := sent_cold_counted bR bM eR eM run
  rw [sent_cold_eq bR bM eR eM row plan prevMax endSeq now hcnt] at run
  split at run
  · split at run
    · obtain rfl := Result.ok_injective run
      rfl
    · have kept := tailKeeps _ run
      exact kept
  · have kept := tailKeeps _ run
    exact kept

/-- The cold send starts the probe clock only from `FAR`, at its own time, and only answers a probe with `No`. -/
theorem sent_cold_probe {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    (sent.incarnation.retrans.probe_since = row.incarnation.retrans.probe_since ∨
      row.incarnation.retrans.probe_since = seq.FAR ∧ sent.incarnation.retrans.probe_since = now) ∧
    (sent.incarnation.probe_answered = .Yes → row.incarnation.probe_answered = .Yes) := by
  have tailKeeps (before : conn.Conn B E)
      (tail : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent) :
      (sent.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since ∨
        before.incarnation.retrans.probe_since = seq.FAR ∧ sent.incarnation.retrans.probe_since = now) ∧
      (sent.incarnation.probe_answered = .Yes → before.incarnation.probe_answered = .Yes) := by
    obtain ⟨actual, executed, hrest⟩ :=
      sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    rw [tail] at executed
    obtain rfl := Result.ok_injective executed
    refine ⟨by rw [hrest.probe_since_eq]; grind, fun yes => ?_⟩
    rw [hrest.probe_answered] at yes
    split_ifs at yes with hc
    · exact yes
  obtain ⟨_, hcnt⟩ := sent_cold_counted bR bM eR eM run
  rw [sent_cold_eq bR bM eR eM row plan prevMax endSeq now hcnt] at run
  split at run
  · split at run
    · obtain rfl := Result.ok_injective run
      exact ⟨.inl rfl, id⟩
    · have kept := tailKeeps _ run
      exact kept
  · have kept := tailKeeps _ run
    exact kept

/-- The cold send keeps the retry clock and count. -/
theorem sent_cold_retry_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∧
      sent.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions := by
  obtain ⟨clock, count, _⟩ := sent_cold_history_fields bR bM eR eM row sent plan prevMax endSeq now run
  exact ⟨clock, count⟩

/-- Cold send bookkeeping leaves the last text-send clock alone. -/
theorem sent_cold_last_send {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.last_send = row.incarnation.last_send :=
  (sent_cold_history_fields bR bM eR eM row sent plan prevMax endSeq now run).2.2.1

/-- The cold send records a persist probe position only through `sent_zwp`: on a non-SYN send
into a zero send window, `probe_at` becomes `probeAtAfter`; otherwise it is kept. -/
theorem sent_cold_probe_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.retrans.probe_at = row.incarnation.retrans.probe_at ∨
      (row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
        sent.incarnation.retrans.probe_at = probeAtAfter row.incarnation plan prevMax) := by
  have tail (before : conn.Conn B E)
      (h : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent)
      (hw : before.incarnation.send.window = row.incarnation.send.window)
      (hp : before.incarnation.retrans.probe_at = row.incarnation.retrans.probe_at)
      (hpa : probeAtAfter before.incarnation plan prevMax = probeAtAfter row.incarnation plan prevMax) :
      sent.incarnation.retrans.probe_at = row.incarnation.retrans.probe_at ∨
        (row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
          sent.incarnation.retrans.probe_at = probeAtAfter row.incarnation plan prevMax) := by
    obtain ⟨r', h', hrest⟩ := sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    obtain rfl := ok_inj (h.symm.trans h')
    rw [hrest.probe_at, hw, hp, hpa]
    by_cases hc : row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8
    · rw [ite_eq_left hc]; exact Or.inr ⟨hc.1, hc.2, rfl⟩
    · rw [ite_eq_right hc]; exact Or.inl rfl
  obtain ⟨_, hcnt⟩ := sent_cold_counted bR bM eR eM run
  rw [sent_cold_eq bR bM eR eM row plan prevMax endSeq now hcnt] at run
  split at run
  · split at run
    · obtain rfl := ok_inj run
      exact Or.inl rfl
    · exact tail _ run rfl rfl rfl
  · exact tail _ run rfl rfl rfl

theorem sent_cold_probe_at_exact {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (hcms : ColdMaskSound row)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent)
    (hw : row.incarnation.send.window = 0#u64)
    (hst : (match row.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) = true)
    (hs : (plan.flags &&& arrive.SYN) = 0#u8) :
    sent.incarnation.retrans.probe_at = probeAtAfter row.incarnation plan prevMax := by
  have hctx : (row.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true := by
    have hct : coldTx row = true := by
      unfold coldTx
      simp [conn.Conn.send, conn.Conn.state, hw]
      exact Or.inl (Or.inl (Or.inr hst))
    have hnz : row.cold_mask.val &&& conn.COLD_TX.val ≠ 0 := hcms.1 hct
    refine bne_iff_ne.mpr (fun e => hnz ?_)
    have hv := congrArg UScalar.val e
    rw [UScalar.val_and] at hv
    exact hv
  have tail (before : conn.Conn B E)
      (h : sentColdTail bR bM eR eM before plan prevMax endSeq now = ok sent)
      (hw' : before.incarnation.send.window = row.incarnation.send.window)
      (hpa : probeAtAfter before.incarnation plan prevMax = probeAtAfter row.incarnation plan prevMax) :
      sent.incarnation.retrans.probe_at = probeAtAfter row.incarnation plan prevMax := by
    obtain ⟨r', h', hrest⟩ := sent_cold_tail_spec bR bM eR eM before plan prevMax endSeq now
    obtain rfl := ok_inj (h.symm.trans h')
    rw [hrest.probe_at, hw', hpa, ite_eq_left ⟨hw, hs⟩]
  obtain ⟨_, hcnt⟩ := sent_cold_counted bR bM eR eM run
  rw [sent_cold_eq bR bM eR eM row plan prevMax endSeq now hcnt] at run
  split at run
  · split at run
    · rename_i hzero
      have h0 : (row.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = false :=
        bne_eq_false_iff_eq.mpr hzero
      exact absurd (hctx.symm.trans h0) (by decide)
    · exact tail _ run rfl rfl
  · exact tail _ run rfl rfl

#print axioms sent_cold_last_send
#print axioms sent_cold_probe_at_exact
end TcpLayerTopTimersEmitSent

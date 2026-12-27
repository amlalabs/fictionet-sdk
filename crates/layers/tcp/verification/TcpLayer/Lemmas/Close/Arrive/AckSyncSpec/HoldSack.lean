import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Core
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Conn.TimersNone

/-! # TcpLayerTopCloseArriveAckSyncSpec: the SACK hold through the ACK stage -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSyncSpec

section SyncAck
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `after_ack` keeps the ECN state and the SACK scoreboard, and keeps the retransmission
deadline or stops it (CLOSING to TIME-WAIT, LAST-ACK to CLOSED). -/
private theorem after_ack_hold_sack {r c' : conn.Conn B E} {step : arrive.Step}
    (after : arrive.Conn.after_ack iR iM eR eM r = ok (step, c')) :
    c'.ecn = r.ecn ∧ c'.sacked = r.sacked ∧
    (c'.timers.retransmit = r.timers.retransmit ∨ c'.timers.retransmit = seq.FAR) ∧
    c'.send.window = r.send.window ∧ c'.retrans.probe_since = r.retrans.probe_since ∧
    c'.send.una = r.send.una ∧
    (c'.state = r.state ∨ ∃ at' : U64, r.send.fin = .Sent at' ∧ at'.val < r.send.una.val) := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM r
  rw [after] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match r.send.fin with | .Sent at' => r.send.una.val > at'.val | _ => false)
  · have sent : ∃ at' : U64, r.send.fin = .Sent at' ∧ at'.val < r.send.una.val := by
      revert fin
      cases hf : r.send.fin with
      | Sent at' => intro fin; exact ⟨at', rfl, fin⟩
      | _ => intro fin; simp at fin
    obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : r.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : r.idle with
      | Off => rw [off idle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, Or.inr sent⟩
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, Or.inr sent⟩
    · by_cases isClosing : r.state = .Closing
      · obtain ⟨_, tm, same, retransmit, _⟩ := closing isClosing
        rw [same]; exact ⟨rfl, rfl, Or.inr retransmit, rfl, rfl, rfl, Or.inr sent⟩
      · by_cases isLast : r.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]
          exact ⟨rfl, rfl, Or.inr (by change conn.Timers.NONE.retransmit = seq.FAR; rewrite [conn.Timers.NONE_eq]; rfl), rfl, rfl, rfl, Or.inr sent⟩
        · rw [(other isWait isClosing isLast).2]
          exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · rw [(normal fin).2]
    exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, Or.inl rfl⟩

/-- The ECN hold and the SACK scoreboard after `accept_ack` (`accept_ack_stage_core`'s last
conjunct) carried through `after_ack`, on any row the ACK stage starts from whose ECN state,
retransmission deadline, scoreboard, SND.UNA, SND.MAX and agreement are `c`'s. -/
private theorem ack_hold_sack_of_stage {c x r c' : conn.Conn B E} {step : arrive.Step}
    {seg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64}
    (ecn : x.ecn = c.ecn) (timer : x.timers.retransmit = c.timers.retransmit)
    (sacked : x.sacked = c.sacked) (una : x.send.una = c.send.una) (smax : x.send.max = c.send.max)
    (agreed : x.agreed = c.agreed) (xstate : x.state = c.state) (xfin : x.send.fin = c.send.fin)
    (rstate : r.state = x.state) (rfin : r.send.fin = x.send.fin)
    (xprobe : x.retrans.probe_since = c.retrans.probe_since)
    (probeKept : ¬ x.send.una.val < ack.val →
      r.retrans.probe_since = x.retrans.probe_since ∨ r.retrans.probe_since = seq.FAR)
    (stage : (x.ecn.timer_hold = true → r.ecn.timer_hold = true) ∧
      (r.send.window = 0#u64 → r.retrans.probe_since = seq.FAR) ∧
      (¬ x.send.una.val < ack.val →
        r.timers.retransmit = x.timers.retransmit ∨ r.ecn.timer_hold = true) ∧
      (x.send.una.val < ack.val → ack = x.send.max → r.ecn.timer_hold = false →
        r.timers.retransmit = seq.FAR) ∧
      (∃ (mw : U64) (sk1 : assemble.Runs E),
        mw.val = max x.send.max_window.val (TcpEffect.offeredWindow x.agreed.send_shift seg) ∧
        ((((sack_len > 0#u8) && (match x.agreed.sack with | .Off => false | .On => true)) = false ∧
            sk1 = x.sacked) ∨
          (((sack_len > 0#u8) && (match x.agreed.sack with | .Off => false | .On => true)) = true ∧
            ∃ (learned : Bool) (c1 : conn.Conn B E),
              arrive.Conn.ingest_sack_blocks iR iM eR eM
                ({ x with incarnation.send := { x.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
                sack sack_len
                (((x.send.una ≤ ack) && (ack ≤ x.send.max)) &&
                  ((!(match x.congestion.recovery with | .Fast => true | _ => false)) ||
                    (ack > x.congestion.recover))) ack =
                ok (learned, c1) ∧ sk1 = c1.sacked)) ∧
        (¬ x.send.una.val < ack.val → r.sacked = sk1) ∧
        (x.send.una.val < ack.val →
          assemble.Runs.prune_below eR eM sk1 ack = ok r.sacked ∨
            (r.sacked = sk1 ∧ sk1.len.val = 0))))
    (after : arrive.Conn.after_ack iR iM eR eM r = ok (step, c')) :
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR) ∧
    (c'.state = c.state ∨ ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val < c'.send.una.val) ∧
    (¬ c.send.una.val < ack.val → c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit = seq.FAR ∨ c'.ecn.timer_hold = true) ∧
    (c.send.una.val < ack.val → ack = c.send.max → c'.ecn.timer_hold = false →
      c'.timers.retransmit = seq.FAR) ∧
    (¬ c.send.una.val < ack.val →
      c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
    (∃ (row : conn.Conn B E) (sk1 : assemble.Runs E),
      row.sacked = c.sacked ∧ row.send.una = c.send.una ∧ row.send.max = c.send.max ∧
      ((((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = false ∧
          sk1 = c.sacked) ∨
        (((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = true ∧
          ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
            arrive.Conn.ingest_sack_blocks iR iM eR eM row sack sack_len inspect ack =
              ok (learned, c1) ∧ sk1 = c1.sacked)) ∧
      (¬ c.send.una.val < ack.val → c'.sacked = sk1) ∧
      (c.send.una.val < ack.val →
        assemble.Runs.prune_below eR eM sk1 ack = ok c'.sacked ∨
          (c'.sacked = sk1 ∧ sk1.len.val = 0))) := by
  obtain ⟨sameEcn, sameSack, sameTimer, sameWindow, sameProbe, sameUna, sameState⟩ :=
    after_ack_hold_sack iR iM eR eM after
  have probeAfter : ¬ c.send.una.val < ack.val →
      c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR := by
    intro notAdv
    rcases probeKept (by rw [una]; exact notAdv) with kept | far
    · exact Or.inl (sameProbe.trans (kept.trans xprobe))
    · exact Or.inr (sameProbe.trans far)
  obtain ⟨mono, probe, rearm, stop, mw, sk1, -, source, keep, prune⟩ := stage
  have hold : c'.ecn.timer_hold = r.ecn.timer_hold := congrArg conn.EcnState.timer_hold sameEcn
  rw [ecn] at mono
  rw [una, timer] at rearm
  rw [una, smax] at stop
  rw [una] at keep prune
  refine ⟨fun held => hold.trans (mono held),
    fun zero => sameProbe.trans (probe (sameWindow.symm.trans zero)), ?_, fun notAdv => ?_,
    fun adv full free => ?_, probeAfter,
    ⟨{ x with incarnation.send := { x.send with max_window := mw }, recovery_exit := none }, sk1, sacked, una, smax,
      ?_, fun notAdv => sameSack.trans (keep notAdv), fun adv => ?_⟩⟩
  · rcases sameState with same | ⟨at', sent, above⟩
    · exact Or.inl (same.trans (rstate.trans xstate))
    · exact Or.inr ⟨at', xfin.symm.trans (rfin.symm.trans sent), by rw [sameUna]; exact above⟩
  · rcases rearm notAdv with same | held
    · rcases sameTimer with kept | far
      · exact Or.inl (kept.trans same)
      · exact Or.inr (Or.inl far)
    · exact Or.inr (Or.inr (hold.trans held))
  · rcases sameTimer with kept | far
    · exact kept.trans (stop adv full (hold.symm.trans free))
    · exact far
  · have flag : ((sack_len > 0#u8) && (match x.agreed.sack with | .Off => false | .On => true)) =
        ((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) := by
      rw [agreed]
    exact source.imp (fun ⟨off, eq⟩ => ⟨flag.symm.trans off, eq.trans sacked⟩)
      (fun ⟨on, learned, c1, run, eq⟩ => ⟨flag.symm.trans on, _, learned, c1, run, eq⟩)
  · rw [sameSack]; exact prune adv

/-- **The ECN hold and the SACK scoreboard after an in-range ACK** (arrive.rs `accept_ack`,
`handle_ece`, `advance_una_inner`, `advance_una_cold`, `after_ack`). The RFC 3168 hold is never
lowered. An ACK that acknowledges nothing new keeps the retransmission deadline, stops it, or
holds it (`handle_ece` re-arms it only while setting the hold), and keeps the probe clock or
clears it (`zwp_acked`). A full ACK without the hold
stops it. The scoreboard is the old one or the one `ingest_sack_blocks` leaves on a row with
the old SND.UNA, SND.MAX and scoreboard (`sk1`); a non-advancing ACK keeps `sk1`, an advancing
one prunes it below the new SND.UNA (`prune_below`), or keeps it when it is empty (the hot
path). -/
theorem arrive_ack_with_hold_sack
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (inRange : TcpEffect.AckInside c ack)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    {step : arrive.Step} {c' : conn.Conn B E}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c')) :
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR) ∧
    (c'.state = c.state ∨ ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val < c'.send.una.val) ∧
    (¬ c.send.una.val < ack.val → c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit = seq.FAR ∨ c'.ecn.timer_hold = true) ∧
    (c.send.una.val < ack.val → ack = c.send.max → c'.ecn.timer_hold = false →
      c'.timers.retransmit = seq.FAR) ∧
    (¬ c.send.una.val < ack.val →
      c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
    (∃ (row : conn.Conn B E) (sk1 : assemble.Runs E),
      row.sacked = c.sacked ∧ row.send.una = c.send.una ∧ row.send.max = c.send.max ∧
      ((((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = false ∧
          sk1 = c.sacked) ∨
        (((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = true ∧
          ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
            arrive.Conn.ingest_sack_blocks iR iM eR eM row sack sack_len inspect ack =
              ok (learned, c1) ∧ sk1 = c1.sacked)) ∧
      (¬ c.send.una.val < ack.val → c'.sacked = sk1) ∧
      (c.send.una.val < ack.val →
        assemble.Runs.prune_below eR eM sk1 ack = ok c'.sacked ∨
          (c'.sacked = sk1 ∧ sk1.len.val = 0))) := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have inside := inRange
  have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨Nat.le_trans (TcpEffect.window_low_le_ackLow c) inRange.low, inRange.high⟩
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack lifted inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpEffect.offered_by_val iR iM eR eM c seg hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1
      omega
    obtain ⟨step', c'', r, ⟨acc, rstate, -, -, -, -, rfin, -, -, -, -, nonadv, -⟩, after, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, stage, -⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.send wnd pos ack with max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf ⟨flightWf.bounds, flightWf.beforeSyn⟩ hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans (hrun.trans acc)))
    exact ack_hold_sack_of_stage iR iM eR eM
      (x := { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.send wnd pos ack with max_window := mw } })
      rfl rfl rfl rfl rfl rfl rfl rfl rstate rfin rfl (fun a => (nonadv a).2.2.2.2.2.1) stage after
  · obtain ⟨step', c'', r, ⟨acc, rstate, -, -, -, -, rfin, -, -, -, -, nonadv, -⟩, after, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, stage, -⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans ((wrapper synAck).trans acc)))
    exact ack_hold_sack_of_stage iR iM eR eM (x := c) rfl rfl rfl rfl rfl rfl rfl rfl rstate rfin rfl
      (fun a => (nonadv a).2.2.2.2.2.1) stage after

#print axioms arrive_ack_with_hold_sack

/-- **An ACK leaving a zero window clears the probe clock, and a full ACK leaves the
retransmission timer off unless the ECN timer hold keeps it** (RFC 9293 section 3.8.6.1,
RFC 6298 section 5.2; arrive.rs `zwp_acked`, `advance_una_inner`, `after_ack`), for `accept_ack`
itself: the row it is given may be the one `ack_of_syn` left a SYN-RECEIVED row in. -/
theorem accept_ack_idle_far
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    {step : arrive.Step} {c' : conn.Conn B E}
    (run : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c')) :
    (c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR) ∧
    (c.send.una.val < ack.val → ack = c.send.max → c'.ecn.timer_hold = false →
      c'.timers.retransmit = seq.FAR) := by
  obtain ⟨step', c'', r, ⟨acc, rstate, -, -, -, -, rfin, -, -, -, -, nonadv, -⟩, after, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, stage, -⟩ :=
    accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
      hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
      hvalid hbound hflight_usize
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans acc))
  have h := ack_hold_sack_of_stage iR iM eR eM (x := c) rfl rfl rfl rfl rfl rfl rfl rfl rstate rfin
    rfl (fun a => (nonadv a).2.2.2.2.2.1) stage after
  exact ⟨h.2.1, h.2.2.2.2.1⟩

#print axioms accept_ack_idle_far

end SyncAck

end TcpLayerTopCloseArriveAckSyncSpec

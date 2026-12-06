import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersEmitRow (PreparedPlanRuns)
open TcpLayerTopFrame
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (rowAtClock_result_same write_chosen_row_spec)
open TcpLayerTopTimersBurstSent (SentCursor sent_starts_wire_retry sent_keeps_armed_retry)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier)
open TcpLayerTopTimersRtoRfc (first_wire_retry_readback first_deferred_retry_readback
  armed_retry_readback_after_send)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

section ClockDomains

/-! ## Section 4: Explicit two-clock-domain split

1. **Ordinary retry clock domain (`ordinaryRtoStallSince` / `retrans.retry_since`)**:
   * Fresh wire send (`first_handoff = .None`, `timers.retransmit = seq.FAR`) -> `retry_since = now`,
     `retransmissions = 0`, matching `ordinaryRtoStallSince = some retry_since.val`.
   * First wire send after `.lowerDeferred` (`deferredRtoOrigin = some origin`,
     `first_handoff = .Deferred`) -> `output.Conn.sent` clears `first_handoff := .None` when
     `endSeq > send.max` while retaining `retry_since` at `origin.time`, matching
     `ordinaryRtoStallSince = some retry_since.val` (`first_deferred_retry_readback`).
   * Already-armed flight send -> retains `retry_since` and `retransmissions`, matching
     `ordinaryRtoStallSince = some retry_since.val` (`armed_retry_readback_after_send`).

2. **Physical wire stall clock domain (`stalledSince` / `idle_sent`'s `outstanding_since`)**:
   * When `row.idle = .On` and `(0 < text ∨ syn_fin ≠ 0) ∧ send.max = send.una`,
     `alive.Conn.idle_sent` inside `output.Conn.sent` writes `row'.outstanding_since = now`,
     matching physical `stalledSince = some now.val`.
-/

/-- **Domain A (1/3) — Fresh ordinary retry clock:** a fresh control wire send starts
`retry_since = now` and `retransmissions = 0`, matching `ordinaryRtoStallSince` and
`retransmissionTimeouts`. -/
theorem emit_row_ordinary_retry_fresh {B E Message : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (old row' : conn.Conn B E) (b : output.Built) (now : U64)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore)
    (hsent : output.Conn.sent bR bM eR eM old b now = ok row')
    (_hcore : SentCorePreserved old row')
    (hnoText : b.plan.text = 0#u64)
    (hctrl : (b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (hunarmed : old.incarnation.timers.retransmit = seq.FAR)
    (hstopped : old.incarnation.send.max = old.incarnation.send.una)
    (hfresh : old.retrans.first_handoff = .None)
    (hxt : x.t = now.val)
    (hinactive : earliestRtoPosition a tr ≠ some (UInt32.ofNat row'.send.una.val))
    (hnoDef : deferredRtoOrigin a tr = none)
    (hnoStall : stalledSince a tr (UInt32.ofNat row'.send.una.val) = none)
    (hstream : streamSend a (proj tr) x.seg = true)
    (hocc : TcpProtoSpec.occupies x.seg (UInt32.ofNat row'.send.una.val) = true)
    (holdest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat row'.send.una.val)) :
    row'.incarnation.retrans.retry_since = now ∧
    row'.incarnation.retrans.retransmissions = 0#u8 ∧
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val = min
      (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val)) U8.max := by
  obtain ⟨hclk, hcnt⟩ := sent_starts_wire_retry bR bM eR eM now old row' b hnoText hctrl hunarmed hstopped hfresh hsent
  have hrd := first_wire_retry_readback row' a tr x m hinactive hnoDef hnoStall hstream hocc holdest
    (by change row'.incarnation.retrans.retry_since.val = x.t; rw [hclk, hxt]) hcnt
  exact ⟨hclk, hcnt, hrd.1, hrd.2⟩

/-- **Domain A (2/3) — Post-deferral ordinary retry clock:** on the first wire send
after `.lowerDeferred`, `output.Conn.sent` retains `retry_since` (`= origin.time`) and
`retransmissions` (while clearing `first_handoff := .None` when `endSeq > old.send.max`),
preserving `ordinaryRtoStallSince` and `retransmissionTimeouts`. -/
theorem emit_row_ordinary_retry_deferred {B E Message : Type}
    (old row' : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore) (origin : DeferredSend)
    (hcore : SentCorePreserved old row')
    (hdef : deferredRtoOrigin a tr = some origin)
    (hpos : origin.seq = UInt32.ofNat old.send.una.val)
    (hclk_kept : row'.retrans.retry_since = old.retrans.retry_since)
    (hcnt_kept : row'.retrans.retransmissions = old.retrans.retransmissions)
    (holdest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat row'.send.una.val))
    (hclk0 : ordinaryRtoStallSince a tr (UInt32.ofNat old.send.una.val) = some old.retrans.retry_since.val)
    (hcnt0 : old.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat old.send.una.val)) U8.max) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val = min
      (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val)) U8.max :=
  first_deferred_retry_readback old row' a tr x m origin hdef hpos hcore.send_una_eq
    hclk_kept hcnt_kept holdest hclk0 hcnt0

/-- **Domain A (3/3) — Armed-flight ordinary retry clock:** a send that retains the armed
retry fields at `SND.UNA` preserves `ordinaryRtoStallSince` and `retransmissionTimeouts`. -/
theorem emit_row_ordinary_retry_armed {B E Message : Type}
    (old row' : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore)
    (hcore : SentCorePreserved old row')
    (hclk_kept : row'.retrans.retry_since = old.retrans.retry_since)
    (hcnt_kept : row'.retrans.retransmissions = old.retrans.retransmissions)
    (holdest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat row'.send.una.val))
    (hclk0 : ordinaryRtoStallSince a tr (UInt32.ofNat old.send.una.val) = some old.retrans.retry_since.val)
    (hcnt0 : old.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat old.send.una.val)) U8.max) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val = min
      (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val)) U8.max :=
  armed_retry_readback_after_send old row' a tr x m hcore.send_una_eq
    hclk_kept hcnt_kept holdest hclk0 hcnt0

/-- **Domain B — Physical wire stall clock:** `alive.Conn.idle_sent` writes
`outstanding_since := now` on the first occupied wire send (`(0 < text ∨ syn_fin ≠ 0) ∧
send.max = send.una`), matching physical `stalledSince a (tr ++ [.sent x m]) = some now.val`
even when `first_handoff = .Deferred` had an earlier deferral origin time. -/
theorem emit_row_physical_idle_sent {B E Message : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (pl : output.Plan) (now : U64)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore)
    (hidle_run : alive.Conn.idle_sent bR bM eR eM row pl now = ok after)
    (hocc_plan : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (hempty_flight : row.incarnation.send.max = row.incarnation.send.una)
    (hxt : x.t = now.val)
    (hnoStall : stalledSince a tr (UInt32.ofNat row.incarnation.send.una.val) = none)
    (hstream : streamSend a (proj tr) x.seg = true)
    (hocc_seg : TcpProtoSpec.occupies x.seg (UInt32.ofNat row.incarnation.send.una.val) = true) :
    after.incarnation.outstanding_since = now ∧
    stalledSince a (tr ++ [.sent x m]) (UInt32.ofNat row.incarnation.send.una.val) =
      some after.incarnation.outstanding_since.val := by
  rw [TcpEffect.idle_sent_eq] at hidle_run
  obtain rfl := ok_inj hidle_run
  have hcond : (decide (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
      decide (row.incarnation.send.max = row.incarnation.send.una)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hocc_plan, hempty_flight⟩
  have hout_eq : (if decide (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
        decide (row.incarnation.send.max = row.incarnation.send.una)
      then now else row.incarnation.outstanding_since) = now := by
    rw [hcond]; rfl
  refine ⟨hout_eq, ?_⟩
  rw [hout_eq, ← hxt]
  unfold stalledSince at hnoStall ⊢
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hnoStall]
  simp [hstream, hocc_seg]

end ClockDomains

#print axioms emit_row_ordinary_retry_fresh
#print axioms emit_row_ordinary_retry_deferred
#print axioms emit_row_ordinary_retry_armed
#print axioms emit_row_physical_idle_sent
end TcpLayerTopTimersRowEmit

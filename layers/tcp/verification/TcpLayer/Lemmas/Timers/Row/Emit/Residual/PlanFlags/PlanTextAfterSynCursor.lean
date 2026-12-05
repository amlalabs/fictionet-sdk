import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.Plan.ZeroWindow.PlanZeroWindowProbe
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.RoomNewTx
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree Inc.appendOwn appendOwn_log appendOwn_entries
  appendOwn_proto)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section PlanNoRst

/-- **`HeldBelow` for `output.Conn.plan`**: under the ECN timer hold a planned segment that uses
sequence space starts below SND.MAX. -/
theorem plan_held_below {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) :
    HeldBelow eR eM c pl := by
  refine ⟨?_, fun lw hiss hun hnm occ =>
    TcpLayerTopTimersOfferRow.plan_segment_occupies_una_le bR bM eR eM lw c pl hiss hun hnm h
      (by rcases occ with p | p <;> simp [p]),
    fun lw hiss hun hnm => TcpLayerTopTimersOfferRow.plan_segment_seq_ge bR bM eR eM lw c pl hiss hun hnm h,
    fun cold => plan_room_ok bR bM eR eM c pl cold h,
    fun lw hlen hw hun hnm hpos =>
      TcpLayerTopTimersPlanZeroWindow.plan_zero_window_una lw h hlen hw hun hnm hpos,
    plan_next_iss bR bM eR eM c pl h,
    fun hsr hmax huna hun hnm => by
      have hni : c.incarnation.send.next = c.incarnation.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 : c.incarnation.send.max.val = c.incarnation.send.iss.val := congrArg UScalar.val hmax
        have h2 : c.incarnation.send.una.val = c.incarnation.send.iss.val := congrArg UScalar.val huna
        omega
      rw [TcpLayerPlan.plan_of_synReceived _ _ _ _ hsr,
        TcpLayerPlanSynReceived.plan_syn_received_at_iss _ _ _ _ hni] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact or_bit_true_left syn_bit1_true,
    fun lw hiss hun hnm htext hsf =>
      TcpLayerTopTimersOfferRow.plan_segment_quiet bR bM eR eM lw c pl hiss hun hnm h htext hsf⟩
  intro hold cold issFree synUna finLt hiss_una huna_next hlost occ
  have notIss : c.incarnation.send.una ≠ c.incarnation.send.iss := fun e => by
    rw [issFree e] at hold; cases hold
  have openState : ∀ (st : conn.State), c.incarnation.state = st →
      (st = .SynSent ∨ st = .SynReceived) → False := fun st hst hs =>
    notIss (synUna (by rw [hst]; exact hs))
  cases (TcpLayerPlan.plan_effect bR bM eR eM c _).mp h with
  | ack _ ho h =>
    cases TcpLayerSegmentOrNothing.segment_or_nothing_segment.mp h
    exact (plan_ack_not_occ bR bM eR eM c _ ho occ).elim
  | syn hst _ _ => exact (openState _ hst (Or.inl rfl)).elim
  | synReceived hst _ => exact (openState _ hst (Or.inr rfl)).elim
  | opened _ h =>
    cases (TcpLayerPlanOpen.plan_open_effect bR bM eR eM c _).mp h with
    | syn hni _ _ =>
      have : c.incarnation.send.una = c.incarnation.send.iss := by
        apply UScalar.eq_of_val_eq
        have := congrArg UScalar.val hni
        omega
      exact (notIss this).elim
    | fresh _ _ h => exact held_new bR bM eR eM c pl hold cold finLt occ h
    | owed _ _ h =>
      unfold output.Conn.plan_owed at h
      obtain ⟨op, hop, h⟩ := bind_ok_inv h
      cases op with
      | none => exact held_new bR bM eR eM c pl hold cold finLt occ h
      | some p =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
          cases o1 with
          | none => cases ok_inj h
          | some a =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact (plan_ack_not_occ bR bM eR eM c _ ho1 occ).elim
        · obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact held_resend bR bM eR eM c _ finLt hlost occ hop

/-- A plan carrying text already has a send cursor beyond the SYN. -/
theorem plan_text_after_syn_cursor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (run : output.Conn.plan bR bM eR eM row = ok (.Segment plan))
    (positive : 0 < plan.text.val) :
    row.incarnation.send.next ≠ row.incarnation.send.iss := by
  intro same
  have facts := plan_flag_facts bR bM eR eM row plan run
  have impossibleOpen (openRun : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan)) : False := by
    rw [TcpLayerPlanOpen.plan_open_at_iss _ _ _ _ same] at openRun
    obtain rfl := output.Planned.Segment.inj (ok_inj openRun)
    exact Nat.lt_irrefl 0 positive
  cases (TcpLayerPlan.plan_effect bR bM eR eM row _).mp run with
  | opened _ run => exact impossibleOpen run
  | syn state _ _ =>
    have zero := facts.synSent_only state
    rw [zero.1] at positive
    exact Nat.lt_irrefl 0 positive
  | synReceived state _ =>
    have zero := facts.synRecv_no_text state
    rw [zero] at positive
    exact Nat.lt_irrefl 0 positive
  | ack _ chosenRun result =>
    cases TcpLayerSegmentOrNothing.segment_or_nothing_segment.mp result
    unfold output.Conn.plan_ack at chosenRun
    obtain ⟨_, _, chosenRun⟩ := bind_ok_inv chosenRun
    split at chosenRun
    · obtain rfl := Option.some.inj (ok_inj chosenRun)
      exact Nat.lt_irrefl 0 positive
    · cases ok_inj chosenRun

/-- **Unconditional `no_rst_bit` for `output.Conn.plan`**. -/
theorem plan_no_rst_bit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false :=
  (plan_flag_facts bR bM eR eM c pl h).no_rst

end PlanNoRst

#print axioms plan_held_below

#print axioms plan_no_rst_bit

end TcpLayerTopTimersRowEmitResidual

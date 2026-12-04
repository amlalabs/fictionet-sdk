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
      unfold output.Conn.plan at h
      rw [hsr] at h
      unfold output.Conn.plan_syn_received at h
      rw [ite_eq_left hni] at h
      simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases ok_inj h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        unfold output.Conn.plan_syn at ho
        rw [ite_eq_left hni] at ho
        obtain rfl := Option.some.inj (ok_inj ho)
        exact or_bit_true_left syn_bit1_true,
    fun lw hiss hun hnm htext hsf =>
      TcpLayerTopTimersOfferRow.plan_segment_quiet bR bM eR eM lw c pl hiss hun hnm h htext hsf⟩
  intro hold cold issFree synUna finLt hiss_una huna_next hlost occ
  have notIss : c.incarnation.send.una ≠ c.incarnation.send.iss := fun e => by
    rw [issFree e] at hold; cases hold
  have openState : ∀ (st : conn.State), c.incarnation.state = st →
      (st = .SynSent ∨ st = .SynReceived) → False := fun st hst hs =>
    notIss (synUna (by rw [hst]; exact hs))
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with
    | none => cases ok_inj h
    | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact (plan_ack_not_occ bR bM eR eM c _ ho occ).elim
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with
    | none => cases ok_inj h
    | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact (plan_ack_not_occ bR bM eR eM c _ ho occ).elim
  · exact (openState _ hst (Or.inl rfl)).elim
  · exact (openState _ hst (Or.inr rfl)).elim
  any_goals (
    unfold output.Conn.plan_open at h
    split at h
    · rename_i hni
      have : c.incarnation.send.una = c.incarnation.send.iss := by
        apply UScalar.eq_of_val_eq
        have := congrArg UScalar.val hni
        omega
      exact (notIss this).elim
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.incarnation.resend := by
        cases hr : c.incarnation.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with incarnation.resend := r_res } = c := by rw [hr_eq]
      split at h
      · rw [hc_id] at h
        exact held_new bR bM eR eM c pl hold cold finLt occ h
      · rw [hc_id] at h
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
            exact held_resend bR bM eR eM c _ finLt hlost occ hop)
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with
    | none => cases ok_inj h
    | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact (plan_ack_not_occ bR bM eR eM c _ ho occ).elim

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
    unfold output.Conn.plan_open at openRun
    simp only [same, ↓reduceIte, lift, bind_ok] at openRun
    obtain ⟨chosen, chosenRun, result⟩ := bind_ok_inv openRun
    unfold output.segment_or_nothing at result
    cases chosen with
    | none => cases ok_inj result
    | some syn =>
      obtain rfl := output.Planned.Segment.inj (ok_inj result)
      rw [output.Conn.plan_syn, ite_eq_left same] at chosenRun
      obtain rfl := Option.some.inj (ok_inj chosenRun)
      exact Nat.lt_irrefl 0 positive
  unfold output.Conn.plan at run
  cases state : row.incarnation.state <;> simp only [state] at run
  all_goals first
    | exact impossibleOpen run
    | have zero := facts.synSent_only state
      rw [zero.1] at positive
      exact Nat.lt_irrefl 0 positive
    | have zero := facts.synRecv_no_text state
      rw [zero] at positive
      exact Nat.lt_irrefl 0 positive
    | have zero := facts.tw_ack_only state
      rw [zero.1] at positive
      exact Nat.lt_irrefl 0 positive
    | obtain ⟨chosen, chosenRun, result⟩ := bind_ok_inv run
      unfold output.segment_or_nothing at result
      cases chosen with
      | none => cases ok_inj result
      | some ack =>
        obtain rfl := output.Planned.Segment.inj (ok_inj result)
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

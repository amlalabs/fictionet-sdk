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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.FinGoes

/-! # `RowEmitResidual` Discharges (`TcpLayerTopTimersRowEmitResidual`)

Discharges the residual obligations of `TcpLayerTopTimersRowEmitInputs.RowEmitStepResidual` /
`RowEmitResidual` on `TcpTopInvPlus` (`RowsInvPlus`), using only `TcpLayerTopFrame.rowMatchesInc_frame`
(zero 61-field `RowMatchesInc` constructors), zero edits to existing modules, and zero shortcuts:

1. **Section 1 (`PlanNoRst`):**
   * `plan_no_rst_bit`: every segment returned by `output.Conn.plan` has `flags.val.testBit 2 = false`.
   * `plan_row_no_rst_bit`: every segment returned by `plan_row` with `flags = 1#u8` has
     `built'.plan.flags.val.testBit 2 = false`.
   * `prepare_row_no_rst_bit`: every `Layer.prepare` step selecting `s'.prepared = .Row at_`
     produces `s'.built.plan.flags.val.testBit 2 = false` unconditionally.
   * `ready_text_no_rst_bit`: `PreparedRowReady` with `0 < built.plan.text.val` directly implies
     `built.plan.flags.val.testBit 2 = false`.

2. **Section 2 (`SentPostSpec`):**
   * `SentPost`: exact post-state readback of `output.Conn.sent` (preserving `ColdMaskSound`,
     `congestion`, `cc`, `ts_offset`, `path_mss`, `r2_syn_ms`, `ecn`, `reopen`, `fin`/`state`,
     `ack`/`edge`/`unacknowledged`/`last_ack_sent`, `persist`, `retransmit`, `idle`/`wake`,
     `owes`, `keep_alive`/`probe_answered`, `ts_bytes`/`ts_bytes_at`).
   * `sent_post_spec`: unconditional proof of `SentPost` on any prepared row execution of
     `output.Conn.sent`.

3. **Section 3 (`PostSlot`):**
   * `changedRows_after_emit`: discharge of all 17 fields of `ChangedRows`.
   * `changedNotBefore_after_emit`: discharge of all 10 fields of `ChangedNotBefore`.
   * `changedDue_after_emit`: discharge of all 9 fields of `ChangedDue`.
   * `post_slot_after_emit`: elimination of `RowEmitStepResidual.post_slot`.

4. **Section 4 (`TouchedFields`):**
   * `emitRealChangedParts_same` & `emit_obs_kept_all`: frame decomposition over `emitChangedParts`
     and all preserved observables (`live`, `obl`, `calls`, `rcv`, `sack`, `cong`, `loss`, `rto`).
   * `rto_sync_after_emit`, `last_send_rto_after_emit`, `rcv_sync_after_emit`, and
     `rowMatchesInc_after_emit_of_minimal` (discharging 45 of 62 `RowMatchesInc` fields via
     `rowMatchesInc_frame`; `retrans_sync` is `TcpLayerTopEmitRetransSync.retrans_sync_of_ctx`).

5. **Section 5 (`SynAckTsAndReopens`):**
   * `options_ts_of_syn_ack`, `outgoing_ts_of_syn_ack`, `write_syn_ack_ts_iff`: unconditional
     wire Timestamps readback on every `<SYN,ACK>` written by `output.Conn.write`.
   * `syn_ack_ts_after_emit`: discharges retransmitted `<SYN,ACK>` consistency unconditionally,
     leaving only first passive `<SYN,ACK>` agreement.
   * `reopens_ok_after_emit`: preserves `IncReopens` unconditionally on all non-reopened, resumed,
     and non-first-SYN sends, isolating only `ReopenIsnOk` on a reopened initial `<SYN>`.

6. **Section 6 (`ValidSentAndMinimalResidual`):**
   * `isnClockOk_tcp`, `valid_sent_of_minimal`, `sent_obl_of_minimal`,
     `rowEmitStepResidual_of_minimal`, `rowEmitStep_of_minimal`,
     and `recordsInv_after_emit_of_sent`.
-/

/-! The parts, each its own module:

- `TcpLayerTopTimersRowEmitResidualBits`: PlanFlagFacts and the flag-bit lemmas
- `TcpLayerTopTimersRowEmitResidualPlanFlags`: the flag facts and no_rst_bit of every plan (ACK, again, limited transmit, new, resend, SYN, open)
- `TcpLayerTopTimersRowEmitResidualRowFlags`: the flag facts of the planned row, the offer, the choose loops and prepare_row
- `TcpLayerTopTimersRowEmitResidualTos`: the TOS and ECT bits prepare_row writes
- `TcpLayerTopTimersRowEmitResidualSentPostSpec`: SentPost, the extended post-state of output.Conn.sent, and sent_post_spec (one module: the spec restates SentPost's matches)
- `TcpLayerTopTimersRowEmitResidualChangedRows`: ChangedRows after the emit
- `TcpLayerTopTimersRowEmitResidualDeadlines`: TIME-WAIT anchor, keep-alive and user-timeout deadlines, SND state and owed replies after a sent entry
- `TcpLayerTopTimersRowEmitResidualChangedNotBefore`: ChangedNotBefore after the emit
- `TcpLayerTopTimersRowEmitResidualChangedDue`: ChangedDue after the emit
- `TcpLayerTopTimersRowEmitResidualPostSlot`: the unconditional post_slot discharge
- `TcpLayerTopTimersRowEmitResidualObsKept`: the observers an emit keeps (Obs.Kept)
- `TcpLayerTopTimersRowEmitResidualRtoFields`: rtoAfter, lastSend, reopens, rto_sync and last_send_rto after the emit
- `TcpLayerTopTimersRowEmitResidualRowEcn`: the row's ECN state after the emit of a prepared row
- `TcpLayerTopTimersRowEmitResidualRcvSync`: rcv_sync and no owed RST after the emit
- `TcpLayerTopTimersRowEmitResidualTouched`: RowMatchesInc after the emit
- `TcpLayerTopTimersRowEmitResidualSynAckTs`: the SYN,ACK Timestamps readback
- `TcpLayerTopTimersRowEmitResidualReopens`: IncReopens after the emit
- `TcpLayerTopTimersRowEmitResidualMinimalDefs`: ValidTraceUntimed, SentEndpointObl and the minimal residual structures
- `TcpLayerTopTimersRowEmitResidualAssembly`: the row-emit step and RecordsInv from the minimal residual
-/

/-! # TcpLayerTopTimersRowEmitResidual: PlanFlagFacts and the flag-bit lemmas -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

















open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

/-! ## Section 1: Plan-flag & `no_rst_bit` Discharges (`PlanNoRst`) -/

section PlanNoRst

/-- A plan that includes the last queued octet pushes its text. -/
def PshOk {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  0 < pl.text.val →
  TcpLayerTopInv.textStart c + c.send_buffer.len.val ≤ pl.seq.val + pl.text.val →
    pl.flags.val.testBit 3 = true

/-- **Planner flag and origin facts** proved unconditionally for every segment returned by
`output.Conn.plan`, `plan_row` (`flags = 1#u8`), and `Layer.prepare` (`s'.prepared = .Row at_`):
1. `no_rst`: bit 2 (`RST`) is never set;
2. `syn_at_iss`: any `<SYN>` segment starts at `send.iss` with `text = 0` and no `FIN` bit;
3. `tw_ack_only`: in `TIME-WAIT`, only a pure ACK (`text = 0`, no `SYN`/`FIN`) is ever planned. -/
structure PlanFlagFacts {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop where
  no_rst : pl.flags.val.testBit 2 = false
  syn_at_iss : pl.flags.val.testBit 1 = true →
    pl.seq = c.incarnation.send.iss ∧ pl.text = 0#u64 ∧ pl.flags.val.testBit 0 = false
  tw_ack_only : c.incarnation.state = .TimeWait →
    pl.text = 0#u64 ∧ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8
  synSent_only : c.incarnation.state = .SynSent →
    pl.text = 0#u64 ∧ pl.flags.val.testBit 0 = false ∧ pl.flags.val.testBit 1 = true
  fin_queued_at_next : pl.flags.val.testBit 0 = true →
    c.incarnation.send.fin = conn.Fin.Queued →
    pl.seq = c.incarnation.send.next ∧ c.incarnation.send.next ≠ c.incarnation.send.iss
  fin_sent_at_ge : pl.flags.val.testBit 0 = true →
    ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
    pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val
  syn_recv_syn_has_ack : c.incarnation.state = .SynReceived → pl.flags.val.testBit 1 = true →
    (pl.flags &&& arrive.ACK) ≠ 0#u8
  syn_only_at_unacked : pl.flags.val.testBit 1 = true →
    c.incarnation.state = .SynSent ∨ c.incarnation.send.next = c.incarnation.send.iss
  synRecv_no_text : c.incarnation.state = .SynReceived → pl.text = 0#u64
  syn_flags : pl.flags.val.testBit 1 = true →
    pl.flags = match c.incarnation.state with
      | .SynSent => arrive.SYN
      | _ => arrive.SYN ||| arrive.ACK
  ack_unless_syn : pl.flags.val.testBit 1 = false → pl.flags.val.testBit 4 = true
  synRecv_fin_empty : c.incarnation.state = .SynReceived → pl.flags.val.testBit 0 = true →
    c.send_buffer.len = 0#usize
  fin_sent_fresh : pl.flags.val.testBit 0 = true →
    ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
    pl.seq.val + pl.text.val = at0.val ∨
      (pl.seq = c.incarnation.send.next ∧ c.incarnation.send.next ≠ c.incarnation.send.iss)
  /-- A SYN-SENT plan is the SYN at SND.NXT = ISS (`plan_syn`, output.rs): in SYN-SENT
  `plan_ack` plans nothing. -/
  synSent_next_iss : c.incarnation.state = .SynSent → c.incarnation.send.next = c.incarnation.send.iss
  /-- RFC 9293 section 3.9.1.2. Push the end of the queued text. -/
  psh_of_text : PshOk c pl

export TcpEffect (fin_goes_sent_le)

theorem ack_bit1_false : arrive.ACK.val.testBit 1 = false := by
  rewrite [arrive.ACK_eq]; decide

theorem psh_bit1_false : arrive.PSH.val.testBit 1 = false := by
  rewrite [arrive.PSH_eq]; decide

theorem fin_bit1_false : arrive.FIN.val.testBit 1 = false := by
  rewrite [arrive.FIN_eq]; decide

theorem syn_bit0_false : arrive.SYN.val.testBit 0 = false := by
  rewrite [arrive.SYN_eq]; decide

theorem ack_bit0_false : arrive.ACK.val.testBit 0 = false := by
  rewrite [arrive.ACK_eq]; decide

theorem psh_bit0_false : arrive.PSH.val.testBit 0 = false := by
  rewrite [arrive.PSH_eq]; decide

theorem or_bit_false {a b : U8} {k : Nat} (ha : a.val.testBit k = false)
    (hb : b.val.testBit k = false) : (a ||| b).val.testBit k = false := by
  rw [UScalar.val_or, Nat.testBit_or, ha, hb]; rfl

theorem ack_bit4_true : arrive.ACK.val.testBit 4 = true := by
  rewrite [arrive.ACK_eq]; decide

theorem syn_bit1_true : arrive.SYN.val.testBit 1 = true := by
  rewrite [arrive.SYN_eq]; decide

theorem fin_ack_bit4_true : (arrive.FIN ||| arrive.ACK).val.testBit 4 = true := by
  rewrite [arrive.FIN_eq, arrive.ACK_eq]; decide

theorem syn_ack_bit4_true : (arrive.SYN ||| arrive.ACK).val.testBit 4 = true := by
  rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide

theorem or_bit_true_left {a b : U8} {k : Nat} (ha : a.val.testBit k = true) :
    (a ||| b).val.testBit k = true := by
  rw [UScalar.val_or, Nat.testBit_or, ha]; rfl

theorem ack_no_syn_fin : (arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]; decide

theorem syn_bit2_false : arrive.SYN.val.testBit 2 = false := by
  rewrite [arrive.SYN_eq]; decide

theorem ack_bit2_false : arrive.ACK.val.testBit 2 = false := by
  rewrite [arrive.ACK_eq]; decide

theorem psh_bit2_false : arrive.PSH.val.testBit 2 = false := by
  rewrite [arrive.PSH_eq]; decide

theorem fin_bit2_false : arrive.FIN.val.testBit 2 = false := by
  rewrite [arrive.FIN_eq]; decide

theorem or_bit2_false {a b : U8} (ha : a.val.testBit 2 = false)
    (hb : b.val.testBit 2 = false) : (a ||| b).val.testBit 2 = false :=
  or_bit_false ha hb

/-- A flag byte without bits 0 and 1 has neither SYN nor FIN. -/
theorem no_syn_fin_of_bits (flags : U8) (b0 : flags.val.testBit 0 = false)
    (b1 : flags.val.testBit 1 = false) : (flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_or]
  have hs : arrive.SYN.val = 2 := arrive.SYN_val
  have hf : arrive.FIN.val = 1 := arrive.FIN_val
  rw [hs, hf]
  show flags.val &&& (2 ||| 1) = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  rcases i with _ | _ | i
  · simp [b0]
  · simp [b1]
  · have h3 : Nat.testBit 3 (i + 1 + 1) = false :=
      Nat.testBit_eq_false_of_lt (by
        calc 3 < 2 ^ 2 := by decide
          _ ≤ 2 ^ (i + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega))
    have h21 : (2 ||| 1 : Nat) = 3 := by decide
    simp [h21, h3]

/-- The FIN bit is clear when neither SYN nor FIN is set. -/
theorem fin_bit_of_no_syn_fin {f : U8} (h : (f &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    f.val.testBit 0 = false := by
  have hv := congrArg UScalar.val h
  rw [UScalar.val_and, UScalar.val_or] at hv
  have hs : arrive.SYN.val = 2 := arrive.SYN_val
  have hf : arrive.FIN.val = 1 := arrive.FIN_val
  rw [hs, hf] at hv
  have := congrArg (fun n => Nat.testBit n 0) hv
  simpa [Nat.testBit_and] using this

/-- The SYN bit is clear when neither SYN nor FIN is set. -/
theorem syn_bit_of_no_syn_fin {f : U8} (h : (f &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    f.val.testBit 1 = false := by
  have bit := congrArg (Nat.testBit · 1) (congrArg UScalar.val h)
  rw [UScalar.val_and, UScalar.val_or, arrive.SYN_val, arrive.FIN_val] at bit
  simpa [Nat.testBit_and, show Nat.testBit 3 1 = true from rfl] using bit

/-- The FIN bit masked alone is clear when neither SYN nor FIN is set. -/
theorem and_fin_of_no_syn_fin {f : U8} (h : (f &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    (f &&& arrive.FIN) = 0#u8 := by
  have hb := fin_bit_of_no_syn_fin h
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  have hf : arrive.FIN.val = 1 := arrive.FIN_val
  rw [hf, Nat.and_one_is_mod]
  rw [Nat.testBit_zero] at hb
  have h0 : (0#u8).val = 0 := rfl
  rw [h0]
  simp only [decide_eq_false_iff_not] at hb
  omega

theorem plan_ack_no_rst_bit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_ack bR bM eR eM c = ok (some p)) :
    p.flags.val.testBit 2 = false := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  exact ack_bit2_false

end PlanNoRst

#print axioms plan_ack_no_rst_bit

end TcpLayerTopTimersRowEmitResidual

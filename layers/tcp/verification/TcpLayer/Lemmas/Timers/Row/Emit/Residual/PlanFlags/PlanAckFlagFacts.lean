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
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.TsByteRoom
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Lemmas.Flight.Query

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersBurstSent (PlanFacts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section PlanNoRst

/-! # TcpLayerTopTimersRowEmitResidual: the flag facts and no_rst_bit of every plan (ACK, again, limited transmit, new, resend, SYN, open) -/

theorem plan_ack_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_ack bR bM eR eM c = ok (some p)) :
    PlanFlagFacts c p := by
  cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp h with
  | owed _ state =>
    exact ⟨ack_bit2_false, (fun h1 => by rw [ack_bit1_false] at h1; cases h1),
      (fun _ => ⟨rfl, ack_no_syn_fin⟩),
      (fun hss => (state (by simp [TcpEffect.BeforeSync, hss])).elim),
      (fun h0 _ => by rw [ack_bit0_false] at h0; cases h0),
      (fun h0 _ _ => by rw [ack_bit0_false] at h0; cases h0),
      (fun _ h1 => by rw [ack_bit1_false] at h1; cases h1),
      (fun h1 => by rw [ack_bit1_false] at h1; cases h1),
      (fun _ => rfl), (fun h1 => by rw [ack_bit1_false] at h1; cases h1), (fun _ => ack_bit4_true),
      (fun _ h0 => by rw [ack_bit0_false] at h0; cases h0),
      (fun h0 _ _ => by rw [ack_bit0_false] at h0; cases h0),
      (fun hss => (state (by simp [TcpEffect.BeforeSync, hss])).elim),
      (fun hpos _ => by change 0 < (0#u64 : U64).val at hpos; exact absurd hpos (by decide))⟩

private theorem plan_again_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM c start text = ok p) :
    p.flags.val.testBit 2 = false ∧ p.flags.val.testBit 1 = false ∧
    (p.flags.val.testBit 0 = true → ∃ at0, c.incarnation.send.fin = conn.Fin.Sent at0) ∧
    (p.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      p.seq.val + p.text.val = at0.val) ∧
    p.flags.val.testBit 4 = true := by
  have hbase : (TcpEffect.planAgainBaseFlags c start text).val.testBit 2 = false ∧
      (TcpEffect.planAgainBaseFlags c start text).val.testBit 1 = false ∧
      (TcpEffect.planAgainBaseFlags c start text).val.testBit 0 = false ∧
      (TcpEffect.planAgainBaseFlags c start text).val.testBit 4 = true := by
    unfold TcpEffect.planAgainBaseFlags
    split
    · exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
        or_bit_false ack_bit0_false psh_bit0_false, or_bit_true_left ack_bit4_true⟩
    · exact ⟨ack_bit2_false, ack_bit1_false, ack_bit0_false, ack_bit4_true⟩
  match (TcpEffect.plan_again_effect bR bM eR eM c start text p).mp h with
  | .not_sent .. =>
    exact ⟨hbase.1, hbase.2.1, (fun hb => by rw [hbase.2.2.1] at hb; cases hb),
      (fun hb _ _ => by rw [hbase.2.2.1] at hb; cases hb), hbase.2.2.2⟩
  | .sent (finAt := finAt) (endSeq := endSeq) (is_sent := hs) (end_ok := hend) =>
    cases hfg : (decide (endSeq = finAt) && TcpEffect.finFits c finAt) with
    | true =>
      have heq : endSeq = finAt := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hfg).1
      simp only [TcpEffect.planAgainFlags]
      have hsum : start.val + text.val = finAt.val :=
        (add_ok start text endSeq hend).symm.trans (congrArg UScalar.val heq)
      exact ⟨or_bit2_false hbase.1 fin_bit2_false, or_bit_false hbase.2.1 fin_bit1_false,
        (fun _ => ⟨finAt, hs⟩),
        (fun _ at0 hs0 => by rw [hs] at hs0; cases hs0; exact hsum),
        or_bit_true_left hbase.2.2.2⟩
    | false =>
      simp only [TcpEffect.planAgainFlags]
      exact ⟨hbase.1, hbase.2.1, (fun hb => by rw [hbase.2.2.1] at hb; cases hb),
        (fun hb _ _ => by rw [hbase.2.2.1] at hb; cases hb), hbase.2.2.2⟩

theorem plan_limited_transmit_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) :
    p.flags.val.testBit 2 = false ∧ p.flags.val.testBit 1 = false ∧
    (p.flags.val.testBit 0 = true → p.seq = c.incarnation.send.next) ∧
    (p.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      p.seq.val + p.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    p.flags.val.testBit 4 = true := by
  match (TcpEffect.plan_limited_transmit_effect bR bM eR eM c u (some p)).mp h with
  | .planned .. =>
    dsimp only
    split
    · exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
        (fun hb => absurd hb (by rw [or_bit_false ack_bit0_false psh_bit0_false]; decide)),
        (fun hb _ _ => absurd hb (by rw [or_bit_false ack_bit0_false psh_bit0_false]; decide)),
        or_bit_true_left ack_bit4_true⟩
    · exact ⟨ack_bit2_false, ack_bit1_false,
        (fun hb => absurd hb (by rw [ack_bit0_false]; decide)),
        (fun hb _ _ => absurd hb (by rw [ack_bit0_false]; decide)),
        ack_bit4_true⟩

theorem plan_new_text_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u text : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_text bR bM eR eM c u text = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  obtain ⟨out, hout, hrun⟩ : ∃ out, out = output.Planned.Segment pl ∧
      TcpEffect.PlanNewTextRun bR bM eR eM c u text out :=
    ⟨.Segment pl, rfl, (TcpEffect.plan_new_text_effect bR bM eR eM c u text (.Segment pl)).mp h⟩
  match hrun with
  | .segment (fg := fg) (fin_ok := hfg) _ =>
    obtain rfl := output.Planned.Segment.inj hout
    have hbase : (if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK).val.testBit 2 = false ∧
        (if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK).val.testBit 1 = false ∧
        (if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK).val.testBit 0 = false ∧
        (if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK).val.testBit 4 = true := by
      split
      · exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          or_bit_false ack_bit0_false psh_bit0_false, or_bit_true_left ack_bit4_true⟩
      · exact ⟨ack_bit2_false, ack_bit1_false, ack_bit0_false, ack_bit4_true⟩
    cases fg with
    | true =>
      unfold TcpEffect.planNewTextFlags
      simp only [↓reduceIte]
      exact ⟨or_bit2_false hbase.1 fin_bit2_false, or_bit_false hbase.2.1 fin_bit1_false,
        (fun _ => True.intro), (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c text u at0 hfg hs)),
        or_bit_true_left hbase.2.2.2⟩
    | false =>
      unfold TcpEffect.planNewTextFlags
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hbase.1, hbase.2.1, (fun _ => True.intro),
        (fun hb _ _ => by rw [hbase.2.2.1] at hb; cases hb), hbase.2.2.2⟩
  | .persist .. =>
    obtain rfl := output.Planned.Segment.inj hout
    exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
      (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
      or_bit_true_left ack_bit4_true⟩
  | .keep_alive .. =>
    obtain rfl := output.Planned.Segment.inj hout
    exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
      (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
  | .ack (ack_ok := ho) .. =>
    obtain rfl := output.Planned.Segment.inj hout
    obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho
    exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
      (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
  | .no_ack .. =>
    split at hout <;> cases hout

theorem plan_resend_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) :
    p.flags.val.testBit 2 = false ∧ p.flags.val.testBit 1 = false ∧
    (p.flags.val.testBit 0 = true → ∃ at0, c.incarnation.send.fin = conn.Fin.Sent at0) ∧
    (p.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      p.seq.val + p.text.val = at0.val) ∧
    p.flags.val.testBit 4 = true := by
  match (TcpEffect.plan_resend_effect bR bM eR eM c (some p)).mp h with
  | .lost (lost_ok := hlost) .. =>
    match (TcpEffect.plan_lost_effect bR bM eR eM c (some p)).mp hlost with
    | .planned (plan_ok := hp0) .. =>
      exact plan_again_flag_facts bR bM eR eM _ _ _ p hp0
  | .first (first_ok := hfirst) .. =>
    match (TcpEffect.plan_first_effect bR bM eR eM c (some p)).mp hfirst with
    | .probe .. =>
      have hb0 : (arrive.ACK ||| arrive.PSH).val.testBit 0 = false :=
        or_bit_false ack_bit0_false psh_bit0_false
      exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
        fun h0 => absurd (hb0.symm.trans h0) Bool.false_ne_true,
        fun h0 => absurd (hb0.symm.trans h0) Bool.false_ne_true, or_bit_true_left ack_bit4_true⟩
    | .planned (again_ok := hp0) .. =>
      exact plan_again_flag_facts bR bM eR eM _ _ _ p hp0

/-- The flags of a path-MTU repair: `plan_again`'s for the oversized portion (FIN cleared
unless the FIN goes again), or ACK|FIN alone at the sent FIN. -/
theorem plan_path_retry_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_path_retry bR bM eR eM c = ok (some p)) :
    p.flags.val.testBit 2 = false ∧ p.flags.val.testBit 1 = false ∧
    (p.flags.val.testBit 0 = true → ∃ at0, c.incarnation.send.fin = conn.Fin.Sent at0) ∧
    (p.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      p.seq.val + p.text.val = at0.val) ∧
    p.flags.val.testBit 4 = true := by
  obtain ⟨_, _, _, _, _, _, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure h
  cases payload with
  | @data fin raw _ again result =>
    obtain ⟨r2, r1, r0, rfs, r4⟩ := plan_again_flag_facts bR bM eR eM c _ _ raw again
    cases fin with
    | some _ =>
      simp only [TcpEffect.pathRetryDataPlan, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte] at result
      subst result
      exact ⟨r2, r1, r0, rfs, r4⟩
    | none =>
      simp only [TcpEffect.pathRetryDataPlan, Option.isNone_none, ↓reduceIte] at result
      subst result
      have nf0 : ((~~~ arrive.FIN : U8).val.testBit 0) = false := by rw [arrive.FIN_eq]; decide
      have nf4 : ((~~~ arrive.FIN : U8).val.testBit 4) = true := by rw [arrive.FIN_eq]; decide
      have bits : ∀ k, ((raw.flags &&& ~~~ arrive.FIN : U8).val.testBit k) =
          (raw.flags.val.testBit k && (~~~ arrive.FIN : U8).val.testBit k) := fun k => by
        rw [UScalar.val_and, Nat.testBit_and]
      have noFin : ((raw.flags &&& ~~~ arrive.FIN : U8).val.testBit 0) = false := by
        rw [bits, nf0, Bool.and_false]
      refine ⟨?_, ?_, fun hb => ?_, fun hb => ?_, ?_⟩
      · change ((raw.flags &&& ~~~ arrive.FIN : U8).val.testBit 2) = false
        rw [bits, r2, Bool.false_and]
      · change ((raw.flags &&& ~~~ arrive.FIN : U8).val.testBit 1) = false
        rw [bits, r1, Bool.false_and]
      · change ((raw.flags &&& ~~~ arrive.FIN : U8).val.testBit 0) = true at hb
        rw [noFin] at hb; cases hb
      · change ((raw.flags &&& ~~~ arrive.FIN : U8).val.testBit 0) = true at hb
        rw [noFin] at hb; cases hb
      · change ((raw.flags &&& ~~~ arrive.FIN : U8).val.testBit 4) = true
        rw [bits, r4, nf4]; rfl
  | fin _ _ sent empty flags _ _ _ =>
    refine ⟨?_, ?_, fun _ => ⟨_, sent⟩, fun _ at0 hs => ?_, ?_⟩
    · rw [flags]; exact or_bit2_false ack_bit2_false fin_bit2_false
    · rw [flags]; exact or_bit_false ack_bit1_false fin_bit1_false
    · rw [sent] at hs; cases hs; rw [empty]; rfl
    · rw [flags]; exact or_bit_true_left ack_bit4_true

/-! ### The Timestamps byte budget (RFC 7323 section 5.4)

`RoomOk`: with Timestamps on, a planned segment's text fits what is left of the millisecond's
byte budget (`ts_byte_room`: 2^31 - 1 octets in a millisecond, less those already sent in it).
Every `COLD_TX` planner caps new text by `ts_byte_room`, and a segment owed again that does
not fit waits (`stamp_held`); the hot planner is not taken, since Timestamps set `COLD_TX`. -/

/-- The text of `pl` fits the Timestamps byte budget left in `c`'s millisecond. -/
def RoomOk {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  c.incarnation.agreed.stamps = .On → 0 < pl.text.val →
    pl.text.val + (if c.incarnation.send_cold.ts_bytes_at.val < c.now.val then 0
      else c.incarnation.send_cold.ts_bytes.val) ≤ 2147483647

theorem roomOk_zero {B E : Type} {c : conn.Conn B E} {pl : output.Plan}
    (t : pl.text = 0#u64) : RoomOk c pl := by
  intro _ hpos
  rw [t] at hpos
  exact absurd hpos (by decide)

theorem roomOk_of_room {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (room : U64)
    (hr : output.Conn.ts_byte_room bR bM eR eM c = ok room)
    (hle : 0 < pl.text.val → pl.text.val ≤ room.val) : RoomOk c pl := by
  intro hon hpos
  have hl := hle hpos
  match (TcpEffect.ts_byte_room_effect bR bM eR eM c room).mp hr with
  | .stamps_off (off := hoff) => rw [hoff] at hon; cases hon
  | .stamps_on (sub_ok := hsub) .. =>
    have hv := TcpLayerScoreboard.sub0_val hsub
    have h2 : (2147483647#u64).val = 2147483647 := rfl
    unfold TcpEffect.tsByteUsed at hv
    split at hv
    · rename_i hgt
      have hlt : c.incarnation.send_cold.ts_bytes_at.val < c.now.val := hgt
      simp only [hlt, ↓reduceIte]
      rw [h2] at hv
      have h0 : (0#u64).val = 0 := rfl
      rw [h0] at hv
      omega
    · rename_i hng
      have hge : ¬ c.incarnation.send_cold.ts_bytes_at.val < c.now.val := hng
      simp only [hge, ↓reduceIte]
      have hb := c.incarnation.send_cold.ts_bytes.hBounds
      have hcast : (UScalar.cast UScalarTy.U64 c.incarnation.send_cold.ts_bytes).val =
          c.incarnation.send_cold.ts_bytes.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits] at hb ⊢; omega)
      rw [hcast, h2] at hv
      omega

theorem room_of_min {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (a room : U64)
    (hr : output.Conn.ts_byte_room bR bM eR eM c = ok room)
    (hm : seq.min64 a room = ok pl.text) : RoomOk c pl :=
  roomOk_of_room bR bM eR eM c pl room hr (fun _ => by
    rw [TcpEffect.min64_val hm]; exact Nat.min_le_right _ _)

theorem room_limited_transmit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) : RoomOk c p := by
  match (TcpEffect.plan_limited_transmit_effect bR bM eR eM c u (some p)).mp h with
  | .planned (ts_ok := hroom) (text_ok := htext) .. =>
    exact room_of_min bR bM eR eM c _ _ _ hroom htext

/-! ### Under the ECN timer hold no new sequence space goes (RFC 3168 section 6.1.2)

`HeldBelow`: while `ecn.timer_hold` is set, a planned segment that uses sequence space
starts below SND.MAX: `plan_ecn_hold` sends text only into `[SND.NXT, SND.MAX)` and the FIN
only once sent (`Fin::Sent(at)`, at < SND.MAX), a resend starts below SND.MAX, Limited
Transmit and the hot planner are not taken (`timer_hold` sets `COLD_TX`), and no SYN goes
(no hold while SND.UNA = ISS). -/

/-- The held planner fact, given the row invariants it reads (`ColdMaskSound`,
`RowReads.iss_guard`, `RowsInv.syn_una_iss_sync`, `RowReads.fin_past_iss`, the sequence
order and the SACK scoreboard bound), and, with `COLD_TX` set, the Timestamps byte
budget (`RoomOk`). -/
def HeldBelow {B E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (c.incarnation.ecn.timer_hold = true →
  (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 →
  (c.incarnation.send.una = c.incarnation.send.iss → c.incarnation.ecn.timer_hold = false) →
  ((c.incarnation.state = .SynSent ∨ c.incarnation.state = .SynReceived) →
    c.incarnation.send.una = c.incarnation.send.iss) →
  (∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val) →
  c.incarnation.send.iss.val ≤ c.incarnation.send.una.val →
  c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
  (c.incarnation.resend = conn.Resend.Lost →
    ∃ lw : PoolProofs.Lawful eR eM,
      TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
      ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val) →
  (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
  pl.seq.val < c.incarnation.send.max.val) ∧
  (PoolProofs.Lawful eR eM →
    c.incarnation.send.iss.val ≤ c.incarnation.send.una.val →
    c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
    c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
    (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    c.incarnation.send.una.val ≤ pl.seq.val) ∧
  (PoolProofs.Lawful eR eM →
    c.incarnation.send.iss.val ≤ c.incarnation.send.una.val →
    c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
    c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
    (c.incarnation.send.una.val ≤ pl.seq.val ∧
      (c.incarnation.send.next.val ≤ pl.seq.val ∨ 0 < pl.text.val ∨
        (pl.flags &&& arrive.FIN) ≠ 0#u8 ∨
        pl.seq = TcpEffect.emptySeqOf c.incarnation.send)) ∨
      (pl.seq.val + 1 = c.incarnation.send.next.val ∧
        c.incarnation.send.max = c.incarnation.send.una ∧
        pl.text.val = 0 ∧ pl.flags = arrive.ACK)) ∧
  ((c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 → RoomOk c pl) ∧
  (∀ lw : PoolProofs.Lawful eR eM, c.sacked.len.val ≤ (lw.view c.sacked.rows).length →
    c.incarnation.send.window.val = 0 →
    c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
    c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
    0 < pl.text.val → pl.text.val = 1 ∧ pl.seq = c.incarnation.send.una) ∧
  (c.incarnation.send.next = c.incarnation.send.iss →
    pl.flags.val.testBit 1 = true ∨ pl.seq = TcpEffect.emptySeqOf c.incarnation.send) ∧
  (c.incarnation.state = .SynReceived → c.incarnation.send.max = c.incarnation.send.iss →
    c.incarnation.send.una = c.incarnation.send.iss →
    c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
    c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
    pl.flags.val.testBit 1 = true) ∧
  (PoolProofs.Lawful eR eM →
    c.incarnation.send.iss.val ≤ c.incarnation.send.una.val →
    c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
    c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
    pl.text.val = 0 → (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 →
    (pl.seq = TcpEffect.emptySeqOf c.incarnation.send ∧ c.incarnation.ack_owed = true) ∨
      (pl.seq.val + 1 = c.incarnation.send.next.val ∧
        c.incarnation.send.max = c.incarnation.send.una))

/-- **While SND.NXT = ISS the plan is the SYN or an acknowledgment at SND.MAX**: `plan_syn`
gives the SYN (or, unseated, `plan_ack`), and every other planner runs only past ISS
(`plan_open`, `plan_syn_received`: RFC 9293 section 3.4). -/
theorem plan_next_iss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl))
    (hni : c.incarnation.send.next = c.incarnation.send.iss) :
    pl.flags.val.testBit 1 = true ∨ pl.seq = TcpEffect.emptySeqOf c.incarnation.send := by
  have ackLeaf : ∀ p, output.Conn.plan_ack bR bM eR eM c = ok (some p) →
      p.seq = TcpEffect.emptySeqOf c.incarnation.send := by
    intro p ho
    obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho
    rfl
  have ackSeg : ∀ o, output.Conn.plan_ack bR bM eR eM c = ok o →
      output.segment_or_nothing o = ok (.Segment pl) →
      pl.flags.val.testBit 1 = true ∨ pl.seq = TcpEffect.emptySeqOf c.incarnation.send := by
    intro o ho seg
    cases TcpEffect.segment_or_nothing_segment.mp seg
    exact Or.inr (ackLeaf _ ho)
  have synSeg : ∀ (fl : U8) o, fl.val.testBit 1 = true → output.Conn.plan_syn bR bM eR eM c fl = ok o →
      output.segment_or_nothing o = ok (.Segment pl) →
      pl.flags.val.testBit 1 = true ∨ pl.seq = TcpEffect.emptySeqOf c.incarnation.send := by
    intro fl o h1 ho seg
    cases TcpEffect.segment_or_nothing_segment.mp seg
    rw [TcpEffect.plan_syn_at_iss _ _ _ _ _ hni] at ho
    obtain rfl := Option.some.inj (ok_inj ho)
    exact Or.inl h1
  cases (TcpEffect.plan_effect bR bM eR eM c _).mp h with
  | ack _ ack seg => exact ackSeg _ ack seg
  | syn _ syn seg => exact synSeg _ _ syn_bit1_true syn seg
  | synReceived _ run =>
    cases (TcpEffect.plan_syn_received_effect bR bM eR eM c _).mp run with
    | syn _ syn seg => exact synSeg _ _ (or_bit_true_left syn_bit1_true) syn seg
    | fin past _ _ => exact absurd hni past
    | ack past _ _ _ => exact absurd hni past
  | opened _ run =>
    cases (TcpEffect.plan_open_effect bR bM eR eM c _).mp run with
    | syn _ syn seg => exact synSeg _ _ (or_bit_true_left syn_bit1_true) syn seg
    | owed past _ _ => exact absurd hni past
    | pathRetry past => exact absurd hni past
    | pathRetryAck past => exact absurd hni past
    | fresh past => exact absurd hni past

theorem quiet_not_occ {pl : output.Plan} (t : pl.text = 0#u64)
    (f : (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) : False := by
  rcases occ with p | p
  · rw [t] at p; exact Nat.lt_irrefl 0 p
  · exact p f

theorem syn_fin_zero_of_bits (flags : U8) (b0 : flags.val.testBit 0 = false)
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

theorem plan_ack_not_occ {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (ho : output.Conn.plan_ack bR bM eR eM c = ok (some p))
    (occ : 0 < p.text.val ∨ (p.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) : False := by
  obtain ⟨t, f⟩ := TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c p ho
  exact quiet_not_occ t f occ

/-- An owed acknowledgment uses no sequence space: `HeldBelow` holds vacuously. -/
theorem plan_ack_held_below {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (ho : output.Conn.plan_ack bR bM eR eM c = ok (some p))
    (hnsr : c.incarnation.state = .SynReceived → c.incarnation.send.max = c.incarnation.send.iss →
      c.incarnation.send.una = c.incarnation.send.iss →
      c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
      c.incarnation.send.next.val ≤ c.incarnation.send.max.val → False) :
    HeldBelow eR eM c p :=
  ⟨fun _ _ _ _ _ _ _ _ occ => (plan_ack_not_occ bR bM eR eM c p ho occ).elim,
    fun _ _ _ _ occ => (plan_ack_not_occ bR bM eR eM c p ho occ).elim,
    (fun _ _ hun hnm => by
      left
      obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho
      exact ⟨TcpEffect.una_le_emptySeqOf (hun.trans hnm), Or.inr (Or.inr (Or.inr rfl))⟩),
    fun _ => roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c p ho).1,
    fun _ _ _ _ _ hpos => absurd hpos (by
      rw [(TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c p ho).1]; decide),
    fun _ => Or.inr (by
      obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho
      rfl),
    fun hsr hmax huna hun hnm => False.elim (hnsr hsr hmax huna hun hnm),
    fun _ _ _ _ _ _ => Or.inl (by
      cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp ho with
      | owed owed _ => exact ⟨rfl, owed⟩)⟩

/-- The Timestamps byte budget only grows as the row's clock steps forward. -/
theorem roomOk_now_mono {B E : Type} {c : conn.Conn B E} {pl : output.Plan} (clk : U64)
    (hle : c.now.val ≤ clk.val) (h : RoomOk c pl) : RoomOk { c with now := clk } pl := by
  intro hon hpos
  have h0 := h hon hpos
  show pl.text.val + (if c.incarnation.send_cold.ts_bytes_at.val < clk.val then 0
    else c.incarnation.send_cold.ts_bytes.val) ≤ 2147483647
  split_ifs at h0 ⊢ <;> omega

/-- `HeldBelow` survives the plan's clock step (`plan_row`: `now := max now row.now`). -/
theorem heldBelow_now_mono {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {pl : output.Plan} (clk : U64)
    (hle : c.now.val ≤ clk.val) (h : HeldBelow eR eM c pl) : HeldBelow eR eM { c with now := clk } pl :=
  ⟨h.1, h.2.1, h.2.2.1, fun cold => roomOk_now_mono clk hle (h.2.2.2.1 cold), h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ### PSH on every plan with text (RFC 9293 section 3.9.1.2, MUST-61)

Every planner that plans text sets PSH (`ACK | PSH`, or `ACK` only when it plans no text):
`plan_again`, `plan_new_text`, the persist probe, Limited Transmit, the ECN-held text and the
first resend; the SYN, the FIN alone, the keep-alive and `plan_ack` plan no text. -/

theorem pshOk_zero {B E : Type} {c : conn.Conn B E} {pl : output.Plan} (t : pl.text = 0#u64) :
    PshOk c pl := by
  intro hpos _
  rw [t] at hpos
  exact absurd hpos (by decide)

theorem ackPsh_bit3 : (arrive.ACK ||| arrive.PSH).val.testBit 3 = true := by
  rewrite [arrive.ACK_eq, arrive.PSH_eq]; decide

theorem psh_sel {text : U64} {fl : U8}
    (hfl : (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) = (ok fl : Result U8)) :
    0 < text.val → fl.val.testBit 3 = true := by
  intro hpos
  split at hfl
  · rw [← ok_inj hfl]; exact ackPsh_bit3
  · rename_i hn; exact absurd (show text > 0#u64 from hpos) hn

private theorem psh_bit3 : arrive.PSH.val.testBit 3 = true := by rw [arrive.PSH_eq]; decide
private theorem ack_bit3 : arrive.ACK.val.testBit 3 = false := by rw [arrive.ACK_eq]; decide
private theorem fin_bit3 : arrive.FIN.val.testBit 3 = false := by rw [arrive.FIN_eq]; decide

/-- Ordinary new text pushes exactly when the segment takes the last unsent octet. -/
theorem psh_new_text_flags (unsent text : U64) (fin : Bool) :
    (TcpEffect.planNewTextFlags unsent text fin).val.testBit 3 = true ↔
      0 < text.val ∧ unsent.val ≤ text.val := by
  unfold TcpEffect.planNewTextFlags
  cases fin <;> simp only [Bool.false_eq_true, ↓reduceIte, UScalar.val_or, Nat.testBit_or,
    fin_bit3, Bool.or_false] <;> split <;>
      simp_all [psh_bit3, ack_bit3, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv]

/-- Ordinary new text in `plan_new_tx` pushes exactly when the segment takes the last unsent octet. -/
theorem psh_new_tx_flags (unsent text : U64) (fin : Bool) :
    (TcpEffect.planNewTxFlags unsent text fin).val.testBit 3 = true ↔
      0 < text.val ∧ unsent.val ≤ text.val := by
  unfold TcpEffect.planNewTxFlags
  cases fin <;> simp only [Bool.false_eq_true, ↓reduceIte, UScalar.val_or, Nat.testBit_or,
    fin_bit3, Bool.or_false] <;> split <;>
      simp_all [psh_bit3, ack_bit3, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv]

/-- A retransmission pushes exactly when its text reaches the end of the queue. -/
theorem psh_again_iff {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM c start text = ok p) :
    p.flags.val.testBit 3 = true ↔
      0 < p.text.val ∧ (TcpEffect.planAgainEnd c).val ≤ p.seq.val + p.text.val := by
  have base : (TcpEffect.planAgainBaseFlags c start text).val.testBit 3 = true ↔
      0 < text.val ∧ (TcpEffect.planAgainEnd c).val ≤ start.val + text.val := by
    unfold TcpEffect.planAgainBaseFlags
    split <;> simp_all [psh_bit3, ack_bit3, UScalar.lt_equiv]
  match (TcpEffect.plan_again_effect bR bM eR eM c start text p).mp h with
  | .not_sent .. => exact base
  | .sent (finAt := finAt) (endSeq := endSeq) .. =>
    cases (decide (endSeq = finAt) && TcpEffect.finFits c finAt) <;>
      simpa only [TcpEffect.planAgainFlags, UScalar.val_or, Nat.testBit_or, fin_bit3, Bool.or_false]
        using base

theorem psh_again {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM c start text = ok p) : PshOk c p := by
  intro pos edge
  apply (psh_again_iff bR bM eR eM c start text p h).mpr
  refine ⟨pos, le_trans ?_ edge⟩
  simp only [TcpEffect.planAgainEnd, TcpEffect.greater_val, TcpLayerTopTimersBurstSent.sat_add_val,
    Library.cast_usize_u64_val, textStart, conn.Conn.send]
  have one : (1#u64 : U64).val = 1 := rfl
  omega

/-- Limited transmit also tests the actual unsent argument. -/
theorem psh_limited_transmit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) :
    p.seq = c.incarnation.send.next ∧ (p.flags.val.testBit 3 = true ↔ u.val ≤ p.text.val) := by
  match (TcpEffect.plan_limited_transmit_effect bR bM eR eM c u (some p)).mp h with
  | .planned .. =>
    refine ⟨rfl, ?_⟩
    dsimp only
    split <;> simp_all [psh_bit3, ack_bit3, ge_iff_le, UScalar.le_equiv]

theorem psh_resend {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) : PshOk c p := by
  match (TcpEffect.plan_resend_effect bR bM eR eM c (some p)).mp h with
  | .lost (lost_ok := hlost) .. =>
    match (TcpEffect.plan_lost_effect bR bM eR eM c (some p)).mp hlost with
    | .planned (plan_ok := hp0) .. =>
      exact psh_again bR bM eR eM _ _ _ p hp0
  | .first (first_ok := hfirst) .. =>
    match (TcpEffect.plan_first_effect bR bM eR eM c (some p)).mp hfirst with
    | .probe .. => exact fun _ _ => ackPsh_bit3
    | .planned (again_ok := hp0) .. =>
      exact psh_again bR bM eR eM _ _ _ p hp0

/-- Clearing FIN on a path repair preserves the push bit. -/
theorem psh_path_retry {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_path_retry bR bM eR eM c = ok (some p)) : PshOk c p := by
  obtain ⟨_, _, _, _, _, _, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure h
  cases payload with
  | @data fin raw _ again result =>
    have hraw := psh_again bR bM eR eM c _ _ raw again
    cases fin with
    | some _ =>
      simp only [TcpEffect.pathRetryDataPlan, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte] at result
      subst result
      exact hraw
    | none =>
      simp only [TcpEffect.pathRetryDataPlan, Option.isNone_none, ↓reduceIte] at result
      subst result
      intro hpos edge
      have nf3 : ((~~~ arrive.FIN : U8).val.testBit 3) = true := by rw [arrive.FIN_eq]; decide
      change ((raw.flags &&& ~~~ arrive.FIN : U8).val.testBit 3) = true
      rw [UScalar.val_and, Nat.testBit_and, hraw hpos edge, nf3]
      rfl
  | fin _ _ _ empty _ _ _ _ => exact pshOk_zero empty

theorem syn_ack_has_ack : ((arrive.SYN ||| arrive.ACK) &&& arrive.ACK) ≠ 0#u8 := by
  rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide

/-- Every plan outside `SYN-SENT` carries `ACK` (bit 4): a non-SYN plan by `ack_unless_syn`, and a
SYN plan is `<SYN,ACK>` by `syn_flags`. -/
theorem PlanFlagFacts.ack_unless_synSent {B E : Type} {c : conn.Conn B E} {pl : output.Plan}
    (h : PlanFlagFacts c pl) (hst : c.incarnation.state ≠ .SynSent) :
    pl.flags.val.testBit 4 = true := by
  cases h1 : pl.flags.val.testBit 1 with
  | false => exact h.ack_unless_syn h1
  | true =>
    have hf := h.syn_flags h1
    have hsa : pl.flags = arrive.SYN ||| arrive.ACK := by
      rw [hf]
      cases hs : c.incarnation.state <;> first | exact absurd hs hst | rfl
    exact (congrArg (fun f : U8 => f.val.testBit 4) hsa).trans syn_ack_bit4_true

/-- A planned SYN carries ACK exactly outside SYN-SENT (`PlanFlagFacts.syn_flags`). -/
theorem emit_syn_ack_iff {B E : Type} {row : conn.Conn B E} {pl : output.Plan} {tx : Tx}
    (hff : PlanFlagFacts row pl)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hack_iff : tx.seg.header.flags.ack = true ↔ (pl.flags &&& arrive.ACK) ≠ 0#u8)
    (hsyn : tx.seg.isSyn = true) :
    tx.seg.header.flags.ack = true ↔ row.state ≠ .SynSent := by
  have hbit : pl.flags.val.testBit 1 = true := hsyn_bit.symm.trans hsyn
  rw [hack_iff, hff.syn_flags hbit, arrive.ack_mask_iff]
  change _ ↔ row.incarnation.state ≠ .SynSent
  cases row.incarnation.state <;> simp
  all_goals first
    | (rewrite [arrive.SYN_eq]; decide)
    | (rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide)

/-- A SYN planned outside SYN-SENT goes before our SYN is acknowledged
(`PlanFlagFacts.syn_only_at_unacked`, ISS <= SND.UNA <= SND.NXT). -/
theorem emit_syn_una_iss {B E : Type} {row : conn.Conn B E} {pl : output.Plan} {tx : Tx}
    (hff : PlanFlagFacts row pl)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hsyn : tx.seg.isSyn = true) (hnss : row.state ≠ .SynSent)
    (hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val) :
    row.send.una = row.send.iss := by
  have hbit : pl.flags.val.testBit 1 = true := hsyn_bit.symm.trans hsyn
  rcases hff.syn_only_at_unacked hbit with h | h
  · exact absurd h hnss
  · have hv := congrArg UScalar.val h
    apply UScalar.eq_of_val_eq
    show row.incarnation.send.una.val = row.incarnation.send.iss.val
    omega

end PlanNoRst

#print axioms plan_ack_flag_facts

end TcpLayerTopTimersRowEmitResidual

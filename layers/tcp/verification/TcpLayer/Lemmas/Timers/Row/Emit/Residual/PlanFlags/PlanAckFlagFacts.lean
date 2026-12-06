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
  unfold output.Conn.plan_ack at h
  obtain ⟨bb, hbb, h⟩ := bind_ok_inv h
  split at h
  · rename_i hcond
    obtain rfl := Option.some.inj (ok_inj h)
    exact ⟨ack_bit2_false, (fun h1 => by rw [ack_bit1_false] at h1; cases h1),
      (fun _ => ⟨rfl, ack_no_syn_fin⟩),
      (fun hss => by
        exfalso
        simp only [hss] at hbb
        simp_all),
      (fun h0 _ => by rw [ack_bit0_false] at h0; cases h0),
      (fun h0 _ _ => by rw [ack_bit0_false] at h0; cases h0),
      (fun _ h1 => by rw [ack_bit1_false] at h1; cases h1),
      (fun h1 => by rw [ack_bit1_false] at h1; cases h1),
      (fun _ => rfl), (fun h1 => by rw [ack_bit1_false] at h1; cases h1), (fun _ => ack_bit4_true),
      (fun _ h0 => by rw [ack_bit0_false] at h0; cases h0),
      (fun h0 _ _ => by rw [ack_bit0_false] at h0; cases h0),
      (fun hss => by
        exfalso
        simp only [hss] at hbb
        simp_all),
      (fun hpos => by change 0 < (0#u64 : U64).val at hpos; exact absurd hpos (by decide))⟩
  · cases ok_inj h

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
  unfold output.Conn.plan_again at h
  obtain ⟨fin, hfin_m, h⟩ := bind_ok_inv h
  have hfin_q : c.incarnation.send.fin = conn.Fin.Queued → fin = false := by
    intro hq; rw [hq] at hfin_m; exact (ok_inj hfin_m).symm
  have hfin_s : fin = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      start.val + text.val = at0.val := by
    intro hft at0 hs
    rw [hs] at hfin_m
    obtain ⟨i, hi, heq⟩ := bind_ok_inv hfin_m
    have hi_val : i.val = start.val + text.val := add_ok start text i hi
    have hbe := ok_inj heq
    rw [hft] at hbe
    have : i = at0 := of_decide_eq_true hbe
    rw [← hi_val, this]
  obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
  have hfl12 : fl.val.testBit 2 = false ∧ fl.val.testBit 1 = false ∧ fl.val.testBit 0 = false ∧
      fl.val.testBit 4 = true := by
    split at hfl
    · obtain rfl := ok_inj hfl
      exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
        or_bit_false ack_bit0_false psh_bit0_false, or_bit_true_left ack_bit4_true⟩
    · obtain rfl := ok_inj hfl; exact ⟨ack_bit2_false, ack_bit1_false, ack_bit0_false, ack_bit4_true⟩
  cases fin with
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨or_bit2_false hfl12.1 fin_bit2_false, or_bit_false hfl12.2.1 fin_bit1_false,
      (fun _ => by
        cases hc : c.incarnation.send.fin with
        | None => rw [hc] at hfin_m; cases ok_inj hfin_m
        | Queued => have := hfin_q hc; cases this
        | Sent a => exact ⟨a, rfl⟩),
      (fun _ at0 hs => hfin_s rfl at0 hs), or_bit_true_left hfl12.2.2.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨hfl12.1, hfl12.2.1, (fun hb => by rw [hfl12.2.2.1] at hb; cases hb),
      (fun hb _ _ => by rw [hfl12.2.2.1] at hb; cases hb), hfl12.2.2.2⟩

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
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
        (fun hb => absurd hb (by rw [or_bit_false ack_bit0_false psh_bit0_false]; decide)),
        (fun hb _ _ => absurd hb (by rw [or_bit_false ack_bit0_false psh_bit0_false]; decide)),
        or_bit_true_left ack_bit4_true⟩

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
  unfold output.Conn.plan_new_text at h
  obtain ⟨fin, hfg, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
    have hfl12 : fl.val.testBit 2 = false ∧ fl.val.testBit 1 = false ∧ fl.val.testBit 0 = false ∧
        fl.val.testBit 4 = true := by
      split at hfl
      · obtain rfl := ok_inj hfl
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          or_bit_false ack_bit0_false psh_bit0_false, or_bit_true_left ack_bit4_true⟩
      · obtain rfl := ok_inj hfl; exact ⟨ack_bit2_false, ack_bit1_false, ack_bit0_false, ack_bit4_true⟩
    cases fin with
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact ⟨or_bit2_false hfl12.1 fin_bit2_false, or_bit_false hfl12.2.1 fin_bit1_false,
        (fun _ => rfl), (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c text u at0 hfg hs)),
        or_bit_true_left hfl12.2.2.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact ⟨hfl12.1, hfl12.2.1, (fun _ => rfl),
        (fun hb _ _ => by rw [hfl12.2.2.1] at hb; cases hb), hfl12.2.2.2⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
          (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_ack at ho; obtain ⟨_, _, ho⟩ := bind_ok_inv ho
          split at ho
          · obtain rfl := Option.some.inj (ok_inj ho)
            exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
              (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
          · cases ok_inj ho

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
  unfold output.Conn.plan_resend at h
  obtain ⟨⟨r, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  split at h
  · unfold output.Conn.plan_lost at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · cases ok_inj h
    · simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · cases ok_inj h
      · obtain ⟨p0, hp0, h⟩ := bind_ok_inv h
        obtain rfl := Option.some.inj (ok_inj h)
        exact plan_again_flag_facts bR bM eR eM _ _ _ p0 hp0
  · unfold output.Conn.plan_first at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
      have efl : fl = arrive.ACK ||| arrive.PSH := by
        simp only [lift] at hfl; exact (ok_inj hfl).symm
      obtain rfl := Option.some.inj (ok_inj h)
      subst efl
      have hb0 : (arrive.ACK ||| arrive.PSH).val.testBit 0 = false :=
        or_bit_false ack_bit0_false psh_bit0_false
      exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
        fun h0 => absurd (hb0.symm.trans h0) Bool.false_ne_true,
        fun h0 => absurd (hb0.symm.trans h0) Bool.false_ne_true, or_bit_true_left ack_bit4_true⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨p0, hp0, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact plan_again_flag_facts bR bM eR eM _ _ _ p0 hp0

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
  unfold output.Conn.ts_byte_room at hr
  rw [hon] at hr
  simp only [bind_ok, ↓reduceIte] at hr
  have h2 : (2147483647#u64).val = 2147483647 := rfl
  split at hr
  · rename_i hgt
    simp only [bind_ok] at hr
    have hv := TcpLayerScoreboard.sub0_val hr
    have hlt : c.incarnation.send_cold.ts_bytes_at.val < c.now.val := hgt
    simp only [hlt, ↓reduceIte]
    rw [h2] at hv
    have h0 : (0#u64).val = 0 := rfl
    rw [h0] at hv
    omega
  · rename_i hng
    simp only [bind_ok] at hr
    have hv := TcpLayerScoreboard.sub0_val hr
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
    rw [TcpLayerScoreboard.min64_val hm]; exact Nat.min_le_right _ _)

theorem room_limited_transmit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) : RoomOk c p := by
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact room_of_min bR bM eR eM c _ _ room hroom htext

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
        (pl.flags &&& arrive.FIN) ≠ 0#u8)) ∨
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
    pl.flags.val.testBit 1 = true ∨ pl.seq = c.incarnation.send.max) ∧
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
    (pl.seq = c.incarnation.send.max ∧ c.incarnation.ack_owed = true) ∨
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
    pl.flags.val.testBit 1 = true ∨ pl.seq = c.incarnation.send.max := by
  have ackLeaf : ∀ p, output.Conn.plan_ack bR bM eR eM c = ok (some p) →
      p.seq = c.incarnation.send.max := by
    intro p ho
    unfold output.Conn.plan_ack at ho
    obtain ⟨_, _, ho⟩ := bind_ok_inv ho
    split at ho
    · obtain rfl := Option.some.inj (ok_inj ho); rfl
    · cases ok_inj ho
  have ackSeg : ∀ o, output.Conn.plan_ack bR bM eR eM c = ok o →
      output.segment_or_nothing o = ok (.Segment pl) →
      pl.flags.val.testBit 1 = true ∨ pl.seq = c.incarnation.send.max := by
    intro o ho seg
    cases TcpLayerSegmentOrNothing.segment_or_nothing_segment.mp seg
    exact Or.inr (ackLeaf _ ho)
  have synSeg : ∀ (fl : U8) o, fl.val.testBit 1 = true → output.Conn.plan_syn bR bM eR eM c fl = ok o →
      output.segment_or_nothing o = ok (.Segment pl) →
      pl.flags.val.testBit 1 = true ∨ pl.seq = c.incarnation.send.max := by
    intro fl o h1 ho seg
    cases TcpLayerSegmentOrNothing.segment_or_nothing_segment.mp seg
    rw [TcpLayerPlanSyn.plan_syn_at_iss _ _ _ _ _ hni] at ho
    obtain rfl := Option.some.inj (ok_inj ho)
    exact Or.inl h1
  cases (TcpLayerPlan.plan_effect bR bM eR eM c _).mp h with
  | ack _ ack seg => exact ackSeg _ ack seg
  | syn _ syn seg => exact synSeg _ _ syn_bit1_true syn seg
  | synReceived _ run =>
    cases (TcpLayerPlanSynReceived.plan_syn_received_effect bR bM eR eM c _).mp run with
    | syn _ syn seg => exact synSeg _ _ (or_bit_true_left syn_bit1_true) syn seg
    | fin past _ _ => exact absurd hni past
    | ack past _ _ _ => exact absurd hni past
  | opened _ run =>
    cases (TcpLayerPlanOpen.plan_open_effect bR bM eR eM c _).mp run with
    | syn _ syn seg => exact synSeg _ _ (or_bit_true_left syn_bit1_true) syn seg
    | owed past _ _ => exact absurd hni past
    | fresh past _ _ => exact absurd hni past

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
      unfold output.Conn.plan_ack at ho
      obtain ⟨_, _, ho⟩ := bind_ok_inv ho
      split at ho
      · obtain rfl := Option.some.inj (ok_inj ho)
        dsimp only; exact ⟨by omega, Or.inl hnm⟩
      · cases ok_inj ho),
    fun _ => roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c p ho).1,
    fun _ _ _ _ _ hpos => absurd hpos (by
      rw [(TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c p ho).1]; decide),
    fun _ => Or.inr (by
      unfold output.Conn.plan_ack at ho
      obtain ⟨_, _, ho⟩ := bind_ok_inv ho
      split at ho
      · obtain rfl := Option.some.inj (ok_inj ho); rfl
      · cases ok_inj ho),
    fun hsr hmax huna hun hnm => False.elim (hnsr hsr hmax huna hun hnm),
    fun _ _ _ _ _ _ => Or.inl (by
      unfold output.Conn.plan_ack at ho
      obtain ⟨_, _, ho⟩ := bind_ok_inv ho
      split at ho
      · rename_i hc
        obtain rfl := Option.some.inj (ok_inj ho)
        simp only [Bool.and_eq_true] at hc
        exact ⟨rfl, hc.1⟩
      · cases ok_inj ho)⟩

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

/-- A plan with text has PSH. -/
def PshOk (pl : output.Plan) : Prop := 0 < pl.text.val → pl.flags.val.testBit 3 = true

theorem pshOk_zero {pl : output.Plan} (t : pl.text = 0#u64) : PshOk pl := by
  intro hpos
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

private theorem psh_again {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM c start text = ok p) : PshOk p := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
  have hsel := psh_sel hfl
  cases fin with
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at h
    obtain rfl := ok_inj h
    exact fun hp => or_bit_true_left (hsel hp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact fun hp => hsel hp

theorem psh_limited_transmit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) : PshOk p := by
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact fun _ => ackPsh_bit3

theorem psh_resend {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) : PshOk p := by
  unfold output.Conn.plan_resend at h
  obtain ⟨⟨r, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  split at h
  · unfold output.Conn.plan_lost at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · cases ok_inj h
    · simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · cases ok_inj h
      · obtain ⟨p0, hp0, h⟩ := bind_ok_inv h
        obtain rfl := Option.some.inj (ok_inj h)
        exact psh_again bR bM eR eM _ _ _ p0 hp0
  · unfold output.Conn.plan_first at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
      have efl : fl = arrive.ACK ||| arrive.PSH := by
        simp only [lift] at hfl; exact (ok_inj hfl).symm
      obtain rfl := Option.some.inj (ok_inj h)
      subst efl
      exact fun _ => ackPsh_bit3
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨p0, hp0, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact psh_again bR bM eR eM _ _ _ p0 hp0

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

end PlanNoRst

#print axioms plan_ack_flag_facts

end TcpLayerTopTimersRowEmitResidual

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
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.RoomNewTx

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

private theorem plan_new_tx_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  have hpersist : ∀ (c1 : conn.Conn B E) (s : conn.Sending) (mss ts_room : U64) (cond : Bool),
      s.next = c.incarnation.send.next →
      (do
        let b1 ← seq.reached c.incarnation.timers.persist c.now
        if ((((cond && b1) && (s.max = s.una)) && (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64) then do
          let i ← output.Conn.fits bR bM eR eM c1 u mss
          let fits ← seq.min64 i ts_room
          let i1 ← lift (arrive.ACK ||| arrive.PSH)
          if fits > 0#u64 then
            ok (output.Planned.Segment { seq := s.next, text := fits, flags := i1 })
          else
            ok (output.Planned.Segment { seq := s.next, text := 1#u64, flags := i1 })
        else do
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b2 && (s.max = s.una)) && (¬ c.incarnation.ack_owed) then do
            let i ← s.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack bR bM eR eM c1
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
      (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
      (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
        pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
      pl.flags.val.testBit 4 = true := by
    intro c1 s mss ts_room cond hsn hp
    obtain ⟨_, _, hp⟩ := bind_ok_inv hp
    split at hp
    · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      simp only [lift, bind_ok] at hp
      split at hp
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => hsn), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => hsn), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
    · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      split at hp
      · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
        obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
          (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at hp
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj hp)
          unfold output.Conn.plan_ack at ho; obtain ⟨_, _, ho⟩ := bind_ok_inv ho
          split at ho
          · obtain rfl := Option.some.inj (ok_inj ho)
            exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
              (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
          · cases ok_inj ho
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact plan_ecn_hold_flag_facts bR bM eR eM c u pl h
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, hs_eq_m, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hs_eq : s = c.incarnation.send := by
        split at hs_eq_m
        · obtain ⟨_, _, hs_eq_m⟩ := bind_ok_inv hs_eq_m
          obtain ⟨_, _, hs_eq_m⟩ := bind_ok_inv hs_eq_m
          obtain ⟨⟨r2, b1⟩, _, hs_eq_m⟩ := bind_ok_inv hs_eq_m
          simp only [uncurry_apply_pair] at hs_eq_m
          obtain ⟨⟨s1, i⟩, hs1, hs_eq_m⟩ := bind_ok_inv hs_eq_m
          simp only [uncurry_apply_pair] at hs_eq_m
          have hs1_eq : s1 = c.incarnation.send := by
            split at hs1
            · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              simp only [lift, bind_ok] at hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              exact (Prod.mk.inj (ok_inj hs1)).1.symm
            · exact (Prod.mk.inj (ok_inj hs1)).1.symm
          exact ((Prod.mk.inj (ok_inj hs_eq_m)).1.symm).trans hs1_eq
        · exact (Prod.mk.inj (ok_inj hs_eq_m)).1.symm
      have hs_nxt : s.next = c.incarnation.send.next := congrArg conn.Sending.next hs_eq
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
            (fun _ => hs_nxt),
            (fun _ at0 hs => Or.inr (by
              have hle := fin_goes_sent_le bR bM eR eM _ text u at0 hfg (by dsimp only; rw [hs_eq]; exact hs)
              dsimp only at hle; rw [hs_nxt] at hle; exact hle)), or_bit_true_left hfl12.2.2.2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact ⟨hfl12.1, hfl12.2.1, (fun _ => hs_nxt),
            (fun hb _ _ => by rw [hfl12.2.2.1] at hb; cases hb), hfl12.2.2.2⟩
      · exact hpersist _ s mss ts_room _ hs_nxt h
    · exact hpersist _ c.incarnation.send mss ts_room _ rfl h

private theorem plan_new_cold_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    exact plan_limited_transmit_flag_facts bR bM eR eM c u p ho
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact plan_new_tx_flag_facts bR bM eR eM c u true pl h
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hr := plan_new_text_flag_facts bR bM eR eM _ u text pl h
        exact hr
    · exact plan_new_tx_flag_facts bR bM eR eM c u false pl h

private theorem plan_new_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_new bR bM eR eM c = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨ka, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases ok_inj h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        unfold output.Conn.plan_ack at ho; obtain ⟨_, _, ho⟩ := bind_ok_inv ho
        split at ho
        · obtain rfl := Option.some.inj (ok_inj ho)
          exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
            (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
        · cases ok_inj ho
    · simp only [lift, bind_ok] at h
      have hf_eq : f = c.incarnation.send.fin := by
        cases h0 : c.incarnation.send.fin <;> simp_all
      split at h
      · have hr := plan_new_cold_flag_facts bR bM eR eM _ u pl h
        exact ⟨hr.1, hr.2.1, hr.2.2.1, fun hb at0 hs => hr.2.2.2.1 hb at0 (by dsimp only; rw [hf_eq]; exact hs),
          hr.2.2.2.2⟩
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hr := plan_new_text_flag_facts bR bM eR eM _ u text pl h
        exact ⟨hr.1, hr.2.1, hr.2.2.1, fun hb at0 hs => hr.2.2.2.1 hb at0 (by dsimp only; rw [hf_eq]; exact hs),
          hr.2.2.2.2⟩
  · simp only [lift, bind_ok] at h
    split at h
    · exact plan_new_cold_flag_facts bR bM eR eM _ u pl h
    · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr := plan_new_text_flag_facts bR bM eR eM _ u text pl h
      exact hr

private theorem plan_open_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_open bR bM eR eM c = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧
    (pl.flags.val.testBit 1 = true → pl.seq = c.incarnation.send.iss ∧ pl.text = 0#u64 ∧ pl.flags.val.testBit 0 = false) ∧
    (pl.flags.val.testBit 0 = true → c.incarnation.send.fin = conn.Fin.Queued →
      pl.seq = c.incarnation.send.next ∧ c.incarnation.send.next ≠ c.incarnation.send.iss) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    (pl.flags.val.testBit 1 = true → c.incarnation.send.next = c.incarnation.send.iss) ∧
    (pl.flags.val.testBit 1 = true → pl.flags = arrive.SYN ||| arrive.ACK) ∧
    (pl.flags.val.testBit 1 = false → pl.flags.val.testBit 4 = true) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨
        (pl.seq = c.incarnation.send.next ∧ c.incarnation.send.next ≠ c.incarnation.send.iss)) := by
  unfold output.Conn.plan_open at h
  split at h
  · rename_i heq_ni
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases ok_inj h
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      obtain ⟨h2, hs, _, hf0, synFlags, h4, -⟩ := plan_syn_flag_facts bR bM eR eM c _ p
        (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) ho
      exact ⟨h2, hs, (fun h0 _ => by rw [hf0] at h0; cases h0),
        (fun h0 _ _ => by rw [hf0] at h0; cases h0), (fun _ => heq_ni), synFlags, h4,
        (fun h0 _ _ => by rw [hf0] at h0; cases h0)⟩
  · rename_i hne_ni
    obtain ⟨⟨r, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_new_flag_facts bR bM eR eM _ pl h
      exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht), (fun hb _ => ⟨h0 hb, hne_ni⟩), hfs,
        (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4),
        (fun hb _ _ => Or.inr ⟨h0 hb, hne_ni⟩)⟩
    · unfold output.Conn.plan_owed at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      cases o with
      | none =>
        obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_new_flag_facts bR bM eR eM _ pl h
        exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht), (fun hb _ => ⟨h0 hb, hne_ni⟩), hfs,
          (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4),
          (fun hb _ _ => Or.inr ⟨h0 hb, hne_ni⟩)⟩
      | some p =>
        obtain ⟨sh, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
          cases o1 with
          | none => cases ok_inj h
          | some a =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            have hf := plan_ack_flag_facts bR bM eR eM _ a ho1
            have noSyn : a.flags.val.testBit 1 = false := by
              unfold output.Conn.plan_ack at ho1
              obtain ⟨_, _, ho1⟩ := bind_ok_inv ho1
              split at ho1
              · obtain rfl := Option.some.inj (ok_inj ho1)
                exact ack_bit1_false
              · cases ok_inj ho1
            exact ⟨hf.no_rst, hf.syn_at_iss, hf.fin_queued_at_next, hf.fin_sent_at_ge,
              (fun ht => by rw [noSyn] at ht; cases ht), (fun ht => by rw [noSyn] at ht; cases ht),
              hf.ack_unless_syn, hf.fin_sent_fresh⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj h)
          obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_resend_flag_facts bR bM eR eM _ p ho
          exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht),
            (fun hb hq => by obtain ⟨a, ha⟩ := h0 hb; rw [hq] at ha; cases ha),
            (fun hb at0 hs => Or.inl (hfs hb at0 hs)),
            (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4),
            (fun hb at0 hs => Or.inl (hfs hb at0 hs))⟩

private theorem room_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl))
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0) : RoomOk c pl := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    exact room_limited_transmit bR bM eR eM c u p ho
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · rename_i hiw
      unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact room_new_tx bR bM eR eM c u true pl h
      · rename_i htx
        have hz : c.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := by
          by_contra hne; exact htx (bne_iff_ne.mpr hne)
        exact (tail.2 ⟨bne_iff_ne.mp hiw, hz⟩).elim
    · exact room_new_tx bR bM eR eM c u false pl h

private theorem room_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (h : output.Conn.plan_new bR bM eR eM c = ok (.Segment pl)) : RoomOk c pl := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨ka, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases ok_inj h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ _ ho).1
    · simp only [lift, bind_ok] at h
      split at h
      · have hr := room_new_cold bR bM eR eM _ u pl h cold
        exact hr
      · rename_i hnc; exact (hnc tail.1).elim
  · simp only [lift, bind_ok] at h
    split at h
    · have hr := room_new_cold bR bM eR eM _ u pl h cold
      exact hr
    · rename_i hnc; exact (hnc tail.1).elim

/-- **`RoomOk` for `output.Conn.plan`** with `COLD_TX` set. -/
theorem plan_room_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) : RoomOk c pl := by
  have ackTail : ∀ (c1 : conn.Conn B E), (do
      let o ← output.Conn.plan_ack bR bM eR eM c1
      output.segment_or_nothing o) = ok (.Segment pl) → RoomOk c pl := by
    intro c1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c1 _ ho).1
  have synTail : ∀ (fl : U8), fl.val.testBit 2 = false → fl.val.testBit 0 = false →
      fl.val.testBit 1 = true → (do
      let o ← output.Conn.plan_syn bR bM eR eM c fl
      output.segment_or_nothing o) = ok (.Segment pl) → RoomOk c pl := by
    intro fl h2 h0 h1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact roomOk_zero (plan_syn_flag_facts bR bM eR eM c fl p h2 h0 h1 ho).2.2.1
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · exact ackTail c h
  · exact ackTail c h
  · exact synTail _ syn_bit2_false syn_bit0_false syn_bit1_true h
  · unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) h
    · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact roomOk_zero rfl
        · exact ackTail _ h
      · exact ackTail _ h
  any_goals (
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) h
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.incarnation.resend := by
        cases hr : c.incarnation.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with incarnation.resend := r_res } = c := by rw [hr_eq]
      split at h
      · rw [hc_id] at h
        exact room_new bR bM eR eM c pl cold h
      · rw [hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none => exact room_new bR bM eR eM c pl cold h
        | some p =>
          obtain ⟨sh, hsh, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho1).1
          · rename_i hns
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            unfold output.Conn.stamp_held at hsh
            obtain ⟨room, hroom, hsh⟩ := bind_ok_inv hsh
            obtain rfl := ok_inj hsh
            refine roomOk_of_room bR bM eR eM c p room hroom (fun hpos => ?_)
            have hp0 : p.text > 0#u64 := hpos
            have hnot : ¬ p.text > room := fun hg => hns (by simp [hp0, hg])
            have : ¬ room.val < p.text.val := hnot
            omega)
  all_goals exact ackTail c h

theorem held_resend {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (occ : 0 < p.text.val ∨ (p.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) :
    p.seq.val < c.incarnation.send.max.val := by
  obtain ⟨_, b1, finSent, finAt, _⟩ := plan_resend_flag_facts bR bM eR eM c p h
  by_cases tp : 0 < p.text.val
  · unfold output.Conn.plan_resend at h
    obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · rename_i hbt
      have lost : c.incarnation.resend = conn.Resend.Lost := by
        cases hc : c.incarnation.resend <;> rw [hc] at hrb <;>
          obtain ⟨_, hbv⟩ := Prod.mk.inj (ok_inj hrb) <;> simp_all
      obtain ⟨lw, hap, hle⟩ := hlost lost
      have hpl := TcpLayerSackRecovery.plan_lost_within bR bM eR eM lw _ p h hap hle
      try simp only [conn.Conn.send] at hpl
      omega
    · have hok := TcpLayerSegmentOut.plan_first_ok bR bM eR eM _ p h
      have := hok.2.1
      try dsimp only at this
      omega
  · have t0 : p.text = 0#u64 := by
      apply UScalar.eq_of_val_eq; show p.text.val = 0; omega
    by_cases f0 : p.flags.val.testBit 0 = true
    · obtain ⟨at0, hs⟩ := finSent f0
      have e := finAt f0 at0 hs
      have lt := finLt at0 hs
      omega
    · exact (quiet_not_occ t0 (syn_fin_zero_of_bits p.flags (by simpa using f0) b1) occ).elim

/-- **PSH on every plan with text** (`output.Conn.plan`). -/
theorem plan_psh {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) : PshOk pl := by
  have ackTail : ∀ (c1 : conn.Conn B E), (do
      let o ← output.Conn.plan_ack bR bM eR eM c1
      output.segment_or_nothing o) = ok (.Segment pl) → PshOk pl := by
    intro c1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c1 _ ho).1
  have synTail : ∀ (fl : U8), fl.val.testBit 2 = false → fl.val.testBit 0 = false →
      fl.val.testBit 1 = true → (do
      let o ← output.Conn.plan_syn bR bM eR eM c fl
      output.segment_or_nothing o) = ok (.Segment pl) → PshOk pl := by
    intro fl h2 h0 h1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact pshOk_zero (plan_syn_flag_facts bR bM eR eM c fl p h2 h0 h1 ho).2.2.1
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · exact ackTail c h
  · exact ackTail c h
  · exact synTail _ syn_bit2_false syn_bit0_false syn_bit1_true h
  · unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) h
    · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact pshOk_zero rfl
        · exact ackTail _ h
      · exact ackTail _ h
  any_goals (
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) h
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · exact psh_new bR bM eR eM _ pl h
      · unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none => exact psh_new bR bM eR eM _ pl h
        | some p =>
          obtain ⟨sh, hsh, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ _ ho1).1
          · obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact psh_resend bR bM eR eM _ p hop)
  all_goals exact ackTail c h

/-- **Unconditional `PlanFlagFacts` for `output.Conn.plan`**. -/
theorem plan_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) :
    PlanFlagFacts c pl := by
  have hpsh := plan_psh bR bM eR eM c pl h
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact plan_ack_flag_facts bR bM eR eM c p ho
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact plan_ack_flag_facts bR bM eR eM c p ho
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      obtain ⟨h2, hs, ht0, hf0, synFlags, h4, hss1, hnx⟩ := plan_syn_flag_facts bR bM eR eM c arrive.SYN p syn_bit2_false syn_bit0_false
        syn_bit1_true ho
      exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => ⟨ht0, hf0, hss1 hss⟩),
        (fun h0 _ => by rw [hf0] at h0; cases h0), (fun h0 _ _ => by rw [hf0] at h0; cases h0),
        (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun _ => Or.inl hst),
        (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
        (fun hsr => by rw [hst] at hsr; cases hsr), (fun h0 _ _ => by rw [hf0] at h0; cases h0), hnx, hpsh⟩
  · unfold output.Conn.plan_syn_received at h
    split at h
    · rename_i heq_ni
      simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
      cases o with | none => cases ok_inj h | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        obtain ⟨h2, hs, ht0, hf0, synFlags, h4, -⟩ := plan_syn_flag_facts bR bM eR eM c _ p
          (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
          (or_bit_true_left syn_bit1_true) ho
        have hsa : p.flags.val.testBit 1 = true → (p.flags &&& arrive.ACK) ≠ 0#u8 := by
          intro _
          rw [output.Conn.plan_syn, ite_eq_left heq_ni] at ho
          obtain rfl := Option.some.inj (ok_inj ho)
          exact syn_ack_has_ack
        exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss),
          (fun h0 _ => by rw [hf0] at h0; cases h0), (fun h0 _ _ => by rw [hf0] at h0; cases h0),
          (fun _ h1 => hsa h1), (fun _ => Or.inr heq_ni),
          (fun _ => ht0), (fun hs => by rw [hst]; exact synFlags hs), h4,
          (fun _ h0 => by rw [hf0] at h0; cases h0), (fun h0 _ _ => by rw [hf0] at h0; cases h0),
          (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
    · rename_i hne_ni
      obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hfb_eq : f = c.incarnation.send.fin ∧ (b = true → c.incarnation.send.fin = conn.Fin.Queued) := by
        cases h0 : c.incarnation.send.fin <;> simp_all
      split at h
      · rename_i hb_t
        have hq := hfb_eq.2 hb_t
        split at h
        · rename_i hlen0
          simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact ⟨or_bit2_false fin_bit2_false ack_bit2_false,
            (fun h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
            (fun htw => by rw [hst] at htw; cases htw),
            (fun hss => by rw [hst] at hss; cases hss),
            (fun _ _ => ⟨rfl, hne_ni⟩),
            (fun _ _ hs => by rw [hq] at hs; cases hs),
            (fun _ h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
            (fun h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
            (fun _ => rfl), (fun h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
            (fun _ => fin_ack_bit4_true), (fun _ _ => hlen0),
            (fun _ _ hs => by rw [hq] at hs; cases hs), (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
          cases o with | none => cases ok_inj h | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            have hf := plan_ack_flag_facts bR bM eR eM _ p ho
            exact ⟨hf.no_rst, hf.syn_at_iss, (fun htw => by rw [hst] at htw; cases htw),
              (fun hss => by rw [hst] at hss; cases hss),
              (fun h0 hq0 => hf.fin_queued_at_next h0 (by dsimp only; rw [hfb_eq.1]; exact hq0)),
              (fun h0 at0 hs0 => hf.fin_sent_at_ge h0 at0 (by dsimp only; rw [hfb_eq.1]; exact hs0)),
              (fun hsr h1 => hf.syn_recv_syn_has_ack hsr h1),
              (fun h1 => hf.syn_only_at_unacked h1), hf.synRecv_no_text, hf.syn_flags,
              hf.ack_unless_syn, (fun hsr h0 => hf.synRecv_fin_empty hsr h0),
              (fun h0 at0 hs0 => hf.fin_sent_fresh h0 at0 (by dsimp only; rw [hfb_eq.1]; exact hs0)),
            (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
        cases o with | none => cases ok_inj h | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have hf := plan_ack_flag_facts bR bM eR eM _ p ho
          exact ⟨hf.no_rst, hf.syn_at_iss, (fun htw => by rw [hst] at htw; cases htw),
            (fun hss => by rw [hst] at hss; cases hss),
            (fun h0 hq0 => hf.fin_queued_at_next h0 (by dsimp only; rw [hfb_eq.1]; exact hq0)),
            (fun h0 at0 hs0 => hf.fin_sent_at_ge h0 at0 (by dsimp only; rw [hfb_eq.1]; exact hs0)),
            (fun hsr h1 => hf.syn_recv_syn_has_ack hsr h1),
            (fun h1 => hf.syn_only_at_unacked h1), hf.synRecv_no_text, hf.syn_flags,
            hf.ack_unless_syn, (fun hsr h0 => hf.synRecv_fin_empty hsr h0),
            (fun h0 at0 hs0 => hf.fin_sent_fresh h0 at0 (by dsimp only; rw [hfb_eq.1]; exact hs0)),
            (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact plan_ack_flag_facts bR bM eR eM c p ho

end PlanNoRst

#print axioms plan_flag_facts

end TcpLayerTopTimersRowEmitResidual

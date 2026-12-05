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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn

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

theorem plan_ecn_hold_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  have htail :
      (do
        let b ← output.Conn.fin_goes bR bM eR eM c 0#u64 u
        if TcpLayerTopTimersPlan.finSent c && b then do
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i2 })
        else do
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b2 && (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.incarnation.ack_owed) then do
            let i2 ← c.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i2, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack bR bM eR eM c
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
      (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
      (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
        pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
      pl.flags.val.testBit 4 = true := by
    intro ht
    obtain ⟨bf, hfg, ht⟩ := bind_ok_inv ht
    split at ht
    · rename_i hsb
      obtain rfl : bf = true := ((Bool.and_eq_true _ _).mp hsb).2
      simp only [lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact ⟨or_bit2_false ack_bit2_false fin_bit2_false, or_bit_false ack_bit1_false fin_bit1_false,
        (fun _ => rfl), (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c 0#u64 u at0 hfg hs)),
        or_bit_true_left ack_bit4_true⟩
    · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain rfl := output.Planned.Segment.inj (ok_inj ht)
        exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
          (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
      · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at ht
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj ht)
          unfold output.Conn.plan_ack at ho; obtain ⟨_, _, ho⟩ := bind_ok_inv ho
          split at ho
          · obtain rfl := Option.some.inj (ok_inj ho)
            exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
              (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
          · cases ok_inj ho
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨fin, hfg, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · rename_i hsb
        obtain rfl : fin = true := ((Bool.and_eq_true _ _).mp hsb).2
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨or_bit2_false (or_bit2_false ack_bit2_false psh_bit2_false) fin_bit2_false,
          or_bit_false (or_bit_false ack_bit1_false psh_bit1_false) fin_bit1_false, (fun _ => rfl),
          (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c _ u at0 hfg hs)),
          or_bit_true_left (or_bit_true_left ack_bit4_true)⟩
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
    · exact htail h
  · exact htail h

theorem plan_syn_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (fl : U8) (p : output.Plan)
    (hfl2 : fl.val.testBit 2 = false) (hfl0 : fl.val.testBit 0 = false)
    (hfl1 : fl.val.testBit 1 = true)
    (h : output.Conn.plan_syn bR bM eR eM c fl = ok (some p)) :
    p.flags.val.testBit 2 = false ∧
    (p.flags.val.testBit 1 = true → p.seq = c.incarnation.send.iss ∧ p.text = 0#u64 ∧ p.flags.val.testBit 0 = false) ∧
    p.text = 0#u64 ∧ p.flags.val.testBit 0 = false ∧
    (p.flags.val.testBit 1 = true → p.flags = fl) ∧
    (p.flags.val.testBit 1 = false → p.flags.val.testBit 4 = true) ∧
    (c.incarnation.state = .SynSent → p.flags.val.testBit 1 = true) ∧
    (c.incarnation.state = .SynSent → c.incarnation.send.next = c.incarnation.send.iss) := by
  cases (TcpLayerPlanSyn.plan_syn_effect _ _ _ _ _ _ _).mp h with
  | syn hni =>
    exact ⟨hfl2, fun _ => ⟨rfl, rfl, hfl0⟩, rfl, hfl0, fun _ => rfl,
      (fun h1 => by rw [hfl1] at h1; cases h1), fun _ => hfl1, fun _ => hni⟩
  | ack _ h =>
    have hf := plan_ack_flag_facts bR bM eR eM c p h
    unfold output.Conn.plan_ack at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact ⟨hf.no_rst, hf.syn_at_iss, rfl, ack_bit0_false,
        (fun hs => by rw [ack_bit1_false] at hs; cases hs), (fun _ => ack_bit4_true),
        (fun hss => (hf.synSent_only hss).2.2), hf.synSent_next_iss⟩
    · cases ok_inj h

private theorem room_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) : RoomOk c pl := by
  have htail :
      (do
        let b ← output.Conn.fin_goes bR bM eR eM c 0#u64 u
        if TcpLayerTopTimersPlan.finSent c && b then do
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i2 })
        else do
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b2 && (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.incarnation.ack_owed) then do
            let i2 ← c.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i2, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack bR bM eR eM c
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      RoomOk c pl := by
    intro ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    split at ht
    · simp only [lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact roomOk_zero rfl
    · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain rfl := output.Planned.Segment.inj (ok_inj ht)
        exact roomOk_zero rfl
      · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at ht
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj ht)
          exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho).1
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨ts_room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;>
        (obtain rfl := output.Planned.Segment.inj (ok_inj h)
         exact room_of_min bR bM eR eM c _ _ ts_room hroom htext)
    · exact htail h
  · exact htail h

theorem room_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) : RoomOk c pl := by
  have hpersist : ∀ (c1 : conn.Conn B E) (s : conn.Sending) (mss ts_room : U64) (cond : Bool),
      output.Conn.ts_byte_room bR bM eR eM c = ok ts_room →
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
      RoomOk c pl := by
    intro c1 s mss ts_room cond hroom hp
    obtain ⟨_, _, hp⟩ := bind_ok_inv hp
    split at hp
    · rename_i hcond
      have hpos : 0 < ts_room.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.2
      obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      obtain ⟨fits, hfits, hp⟩ := bind_ok_inv hp
      simp only [lift, bind_ok] at hp
      split at hp
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact room_of_min bR bM eR eM c _ _ ts_room hroom hfits
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact roomOk_of_room bR bM eR eM c _ ts_room hroom (fun _ => by
          show (1#u64).val ≤ ts_room.val
          have h1 : (1#u64).val = 1 := rfl
          omega)
    · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      split at hp
      · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
        obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact roomOk_zero rfl
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at hp
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj hp)
          exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c1 _ ho).1
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact room_ecn_hold bR bM eR eM c u pl h
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, hroom, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, htm, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hle : text.val ≤ ts_room.val := by
        split at htm
        · obtain ⟨_, _, htm⟩ := bind_ok_inv htm
          obtain ⟨raw, hraw, htm⟩ := bind_ok_inv htm
          obtain ⟨⟨r2, b1⟩, _, htm⟩ := bind_ok_inv htm
          simp only [uncurry_apply_pair] at htm
          obtain ⟨⟨s1, i⟩, hs1, htm⟩ := bind_ok_inv htm
          simp only [uncurry_apply_pair] at htm
          have hraw_le : raw.val ≤ ts_room.val := by
            rw [TcpLayerScoreboard.min64_val hraw]; exact Nat.min_le_right _ _
          have hi : i.val ≤ raw.val := by
            split at hs1
            · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              simp only [lift, bind_ok] at hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨i3, hi3, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hs1)
              split at hi3
              · obtain rfl := ok_inj hi3; exact Nat.zero_le _
              · rw [TcpLayerScoreboard.min64_val hi3]; exact Nat.min_le_left _ _
            · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hs1); exact le_refl _
          have hti : i = text := (Prod.mk.inj (Prod.mk.inj (ok_inj htm)).2).2
          rw [← hti]; omega
        · have hti : (0#u64) = text := (Prod.mk.inj (Prod.mk.inj (ok_inj htm)).2).2
          rw [← hti]; exact Nat.zero_le _
      obtain ⟨fin, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases fin with
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact roomOk_of_room bR bM eR eM c _ ts_room hroom (fun _ => hle)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact roomOk_of_room bR bM eR eM c _ ts_room hroom (fun _ => hle)
      · exact hpersist _ s mss ts_room _ hroom h
    · exact hpersist _ c.incarnation.send mss ts_room _ hroom h

private theorem held_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) :
    pl.seq.val < c.incarnation.send.max.val := by
  have finNext : ∀ b : Bool, output.Conn.fin_goes bR bM eR eM c 0#u64 u = ok b →
      (TcpLayerTopTimersPlan.finSent c && b) = true →
      c.incarnation.send.next.val < c.incarnation.send.max.val := by
    intro b hfg hsb
    obtain ⟨hs, rfl⟩ := (Bool.and_eq_true _ _).mp hsb
    unfold TcpLayerTopTimersPlan.finSent at hs
    cases hc : c.incarnation.send.fin with
    | None => rw [hc] at hs; cases hs
    | Queued => rw [hc] at hs; cases hs
    | Sent at0 =>
      have hle := fin_goes_sent_le bR bM eR eM c 0#u64 u at0 hfg hc
      have hlt := finLt at0 hc
      omega
  have htail :
      (do
        let b ← output.Conn.fin_goes bR bM eR eM c 0#u64 u
        if TcpLayerTopTimersPlan.finSent c && b then do
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i2 })
        else do
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b2 && (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.incarnation.ack_owed) then do
            let i2 ← c.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i2, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack bR bM eR eM c
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      pl.seq.val < c.incarnation.send.max.val := by
    intro ht
    obtain ⟨bf, hfg, ht⟩ := bind_ok_inv ht
    split at ht
    · rename_i hsb
      simp only [lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact finNext bf hfg hsb
    · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain rfl := output.Planned.Segment.inj (ok_inj ht)
        exact (quiet_not_occ rfl ack_no_syn_fin occ).elim
      · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at ht
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj ht)
          exact (plan_ack_not_occ bR bM eR eM c _ ho occ).elim
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨room', hroom', hroomv⟩ :=
    ok_of_spec (TcpLayerAcceptable.sub0_spec c.incarnation.send.max c.incarnation.send.next)
  rw [hroom] at hroom'; obtain rfl := ok_inj hroom'
  split at h
  · rename_i hcond
    have hpos : 0 < room.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond.1.1.1
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;>
        (obtain rfl := output.Planned.Segment.inj (ok_inj h)
         show c.incarnation.send.next.val < c.incarnation.send.max.val
         omega)
    · exact htail h
  · exact htail h

private theorem held_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) :
    pl.seq.val < c.incarnation.send.max.val := by
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact held_ecn_hold bR bM eR eM c u pl finLt occ h
  · rename_i hnh; exact (hnh hold).elim

private theorem held_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl))
    (hold : c.incarnation.ecn.timer_hold = true)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    pl.seq.val < c.incarnation.send.max.val := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    obtain ⟨bounds, _, _⟩ := TcpLayerSegmentOut.plan_limited_transmit_bounds bR bM eR eM c u p ho
    have free : c.incarnation.ecn.timer_hold = false := bounds.2.2.1
    rw [hold] at free; cases free
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · rename_i hiw
      unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact held_new_tx bR bM eR eM c u true pl hold finLt occ h
      · rename_i htx
        have hz : c.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := by
          by_contra hne; exact htx (bne_iff_ne.mpr hne)
        exact (tail.2 ⟨bne_iff_ne.mp hiw, hz⟩).elim
    · exact held_new_tx bR bM eR eM c u false pl hold finLt occ h

theorem held_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_new bR bM eR eM c = ok (.Segment pl)) :
    pl.seq.val < c.incarnation.send.max.val := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨ka, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [TcpLayerSegmentOrNothing.segment_or_nothing_eq] at h
      cases o with
      | none => cases ok_inj h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact (plan_ack_not_occ bR bM eR eM _ _ ho occ).elim
    · simp only [lift, bind_ok] at h
      have hf_eq : f = c.incarnation.send.fin := by
        cases h0 : c.incarnation.send.fin <;> simp_all
      split at h
      · have hr := held_new_cold bR bM eR eM _ u pl h hold cold
          (fun at0 hs => finLt at0 (by rw [← hf_eq]; exact hs)) occ
        exact hr
      · rename_i hnc; exact (hnc tail.1).elim
  · simp only [lift, bind_ok] at h
    split at h
    · exact held_new_cold bR bM eR eM _ u pl h hold cold finLt occ
    · rename_i hnc; exact (hnc tail.1).elim

/-- The tail every new-data planner falls back to: the FIN alone, the keep-alive or `plan_ack`. -/
private theorem psh_quiet_tail {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (u : U64) (s : conn.Sending) (pl : output.Plan)
    (h : (do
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
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl)) : PshOk pl := by
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    exact pshOk_zero rfl
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c1 _ ho).1

private theorem psh_new_text {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u text : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_text bR bM eR eM c u text = ok (.Segment pl)) : PshOk pl := by
  unfold output.Conn.plan_new_text at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
    have hsel := psh_sel hfl
    cases fin with
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact fun hp => or_bit_true_left (hsel hp)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact fun hp => hsel hp
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact fun _ => ackPsh_bit3
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact fun _ => ackPsh_bit3
    · exact psh_quiet_tail bR bM eR eM c c u c.incarnation.send pl h

private theorem psh_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) : PshOk pl := by
  have htail :
      (do
        let b ← output.Conn.fin_goes bR bM eR eM c 0#u64 u
        if TcpLayerTopTimersPlan.finSent c && b then do
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i2 })
        else do
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b2 && (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.incarnation.ack_owed) then do
            let i2 ← c.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i2, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack bR bM eR eM c
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      PshOk pl := by
    intro ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    split at ht
    · simp only [lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact pshOk_zero rfl
    · exact psh_quiet_tail bR bM eR eM c c u c.incarnation.send pl ht
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact fun _ => or_bit_true_left ackPsh_bit3
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact fun _ => ackPsh_bit3
    · exact htail h
  · exact htail h

private theorem psh_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) : PshOk pl := by
  have hpersist : ∀ (c1 : conn.Conn B E) (s : conn.Sending) (mss ts_room : U64) (cond : Bool),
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
      PshOk pl := by
    intro c1 s mss ts_room cond hp
    obtain ⟨_, _, hp⟩ := bind_ok_inv hp
    split at hp
    · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      simp only [lift, bind_ok] at hp
      split at hp
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact fun _ => ackPsh_bit3
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact fun _ => ackPsh_bit3
    · exact psh_quiet_tail bR bM eR eM c c1 u s pl hp
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact psh_ecn_hold bR bM eR eM c u pl h
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨fin, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
        have hsel := psh_sel hfl
        cases fin with
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact fun hp => or_bit_true_left (hsel hp)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact fun hp => hsel hp
      · exact hpersist _ s mss ts_room _ h
    · exact hpersist _ c.incarnation.send mss ts_room _ h

private theorem psh_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl)) : PshOk pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    exact psh_limited_transmit bR bM eR eM c u p ho
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact psh_new_tx bR bM eR eM c u true pl h
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact psh_new_text bR bM eR eM _ u text pl h
    · exact psh_new_tx bR bM eR eM c u false pl h

theorem psh_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_new bR bM eR eM c = ok (.Segment pl)) : PshOk pl := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨ka, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [TcpLayerSegmentOrNothing.segment_or_nothing_eq] at h
      cases o with
      | none => cases ok_inj h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ _ ho).1
    · simp only [lift, bind_ok] at h
      split at h
      · exact psh_new_cold bR bM eR eM _ u pl h
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact psh_new_text bR bM eR eM _ u text pl h
  · simp only [lift, bind_ok] at h
    split at h
    · exact psh_new_cold bR bM eR eM _ u pl h
    · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      exact psh_new_text bR bM eR eM _ u text pl h

end PlanNoRst
end TcpLayerTopTimersRowEmitResidual

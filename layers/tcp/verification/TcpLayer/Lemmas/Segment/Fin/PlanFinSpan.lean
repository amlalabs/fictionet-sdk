import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import CodecMeaning.Copy
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerSegmentFin

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok min64_val)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- New text, FIN, probe, keep-alive, or ACK (`plan_new`) meets `FinOk`. -/
theorem plan_new_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho
    unfold output.segment_or_nothing at ho
    split at ho
    · simp at ho
    · have := ok_inj ho; simp only [output.Planned.Segment.injEq] at this; rw [this]
  have ite_ok : ∀ {α : Type} {P : Prop} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (a = ok r → P) → (b = ok r → P) → P := by
    intro α P p _ a b r h ha hb
    split at h
    · exact ha h
    · exact hb h
  have handle_tx : ∀ (c' : conn.Conn B E) (u : U64) (counted : Bool),
      c' = c → u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      output.Conn.plan_new_tx iR iM eR eM c' u counted = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro c' u counted hceq huv hs
    rcases hceq with rfl
    unfold output.Conn.plan_new_tx at hs
    apply ite_ok hs
    · intro hs; exact plan_ecn_hold_fin_span iR iM eR eM _ _ _ hN huv hs
    · intro hs
      obtain ⟨mss, -, hs⟩ := bind_ok_inv hs
      obtain ⟨ts_room, -, hs⟩ := bind_ok_inv hs
      obtain ⟨⟨r, in_fast⟩, hr, hs⟩ := bind_ok_inv hs
      have hr_eq : r = c'.incarnation.congestion.recovery := by
        cases hx : c'.incarnation.congestion.recovery <;> rw [hx] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
      subst hr_eq
      simp only [uncurry_apply_pair] at hs
      obtain ⟨hold, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      have handle_tail : ∀ (c1 : conn.Conn B E),
          c1.incarnation.send = c'.incarnation.send →
          (do
            let b ← seq.reached c'.timers.persist c'.now
            if ((((((¬ (in_fast && hold)) && b) &&
                (c'.incarnation.send.max = c'.incarnation.send.una)) &&
                (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64)) then
              let i0 ← output.Conn.fits iR iM eR eM c1 u mss
              let fits ← seq.min64 i0 ts_room
              let i ← lift (arrive.ACK ||| arrive.PSH)
              if fits > 0#u64 then
                ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := fits, flags := i })
              else
                ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := 1#u64, flags := i })
            else
              let b1 ← match c'.incarnation.keep_alive_owed with
                | conn.KeepAlive.No => ok false
                | conn.KeepAlive.Owed => ok true
              if (b1 && (c1.incarnation.send.max = c1.incarnation.send.una)) && (¬ c1.ack_owed) then
                let i ← c1.incarnation.send.next - 1#u64
                ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
              else
                let o ← output.Conn.plan_ack iR iM eR eM c1
                match o with
                | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
                | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → FinOk c' pl ∧ PlanTextSpan c' pl := by
        intro c1 sameSend ht
        have nextEq : c1.incarnation.send.next = c'.incarnation.send.next := by rw [sameSend]
        obtain ⟨b, -, ht⟩ := bind_ok_inv ht
        split at ht
        · rename_i guard
          have available : 0 < u.val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
            exact guard.1.1.2
          obtain ⟨raw, rawRun, ht⟩ := bind_ok_inv ht
          obtain ⟨text, textRun, ht⟩ := bind_ok_inv ht
          have rawBound := (TcpLayerSegmentOut.fits_bounds iR iM eR eM c1 u mss raw rawRun).2.2
          have textVal := min64_val _ _ _ textRun
          obtain ⟨flag, flagRun, ht⟩ := bind_ok_inv ht
          have flagEq : flag = arrive.ACK ||| arrive.PSH := by
            simp only [lift] at flagRun; exact (ok_inj flagRun).symm
          split at ht
          · obtain rfl := output.Planned.Segment.inj (ok_inj ht)
            rw [nextEq, flagEq]
            exact ⟨finOk_of_bit0 c' _ bit0_ack_psh,
              next_text_span c' u text _ hN huv (by omega) bit1_ack_psh⟩
          · obtain rfl := output.Planned.Segment.inj (ok_inj ht)
            rw [nextEq, flagEq]
            exact ⟨finOk_of_bit0 c' _ bit0_ack_psh,
              next_text_span c' u 1#u64 _ hN huv (by change 1 ≤ u.val; omega) bit1_ack_psh⟩
        · obtain ⟨_, -, ht⟩ := bind_ok_inv ht
          split at ht
          · obtain ⟨_, -, ht⟩ := bind_ok_inv ht
            have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            exact ⟨finOk_of_bit0 c' _ bit0_ack, no_text_span c' _ rfl⟩
          · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
            split at ht
            · split at ht <;> simp at ht
            · rename_i p
              have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
              unfold output.Conn.plan_ack at ho
              obtain ⟨_, -, ho⟩ := bind_ok_inv ho
              split at ho
              · obtain rfl := Option.some.inj (ok_inj ho)
                exact ⟨finOk_of_bit0 c' _ bit0_ack, no_text_span c' _ rfl⟩
              · simp at ho
      split at hs
      · obtain ⟨⟨s, r1, t⟩, htext, hs⟩ := bind_ok_inv hs
        have ⟨hs_eq, textBound⟩ : s = c'.incarnation.send ∧ t.val ≤ u.val := by
          split at htext
          · obtain ⟨sendable, sendableRun, htext⟩ := bind_ok_inv htext
            have sendableBound : sendable.val ≤ u.val := by
              split at sendableRun
              · obtain ⟨ordinary, ordinaryRun, comparison⟩ :=
                  TcpLayerSegmentOut.sendable_counted_le iR iM eR eM _ u mss sendable sendableRun
                exact comparison.trans (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
                  _ u mss ordinary ordinaryRun).2
              · exact (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
                  _ u mss sendable sendableRun).2
            obtain ⟨raw, rawRun, htext⟩ := bind_ok_inv htext
            have rawVal := min64_val _ _ _ rawRun
            obtain ⟨⟨_, _⟩, -, htext⟩ := bind_ok_inv htext
            simp only [uncurry_apply_pair] at htext
            obtain ⟨⟨s1, actual⟩, hsi, htext⟩ := bind_ok_inv htext
            have ⟨sendEq, amountBound⟩ : s1 = c'.incarnation.send ∧ actual.val ≤ u.val := by
              split at hsi
              · obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                simp only [lift, bind_ok] at hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨amount, amountRun, hsi⟩ := bind_ok_inv hsi
                have amountBound : amount.val ≤ u.val := by
                  split at amountRun
                  · rw [← ok_inj amountRun]
                    exact Nat.zero_le _
                  · have amountVal := min64_val _ _ _ amountRun
                    omega
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, amountBound⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, by omega⟩
            simp only [uncurry_apply_pair] at htext
            have written := ok_inj htext
            simp only [Prod.mk.injEq] at written
            obtain ⟨rfl, rfl, rfl⟩ := written
            exact ⟨sendEq, amountBound⟩
          · have written := ok_inj htext
            simp only [Prod.mk.injEq] at written
            obtain ⟨rfl, rfl, rfl⟩ := written
            exact ⟨rfl, Nat.zero_le _⟩
        subst hs_eq
        simp only [uncurry_apply_pair] at hs
        obtain ⟨fin, hfg, hs⟩ := bind_ok_inv hs
        split at hs
        · obtain ⟨fl, hfl, hs⟩ := bind_ok_inv hs
          have hflv : fl = arrive.ACK ∨ fl = arrive.ACK ||| arrive.PSH := by
            split at hfl
            · exact Or.inr (ok_inj hfl).symm
            · exact Or.inl (ok_inj hfl).symm
          split at hs
          · rename_i hf
            obtain ⟨fl1, hfl1, hs⟩ := bind_ok_inv hs
            have hfl1v : fl1 = fl ||| arrive.FIN := by
              simp only [lift] at hfl1; exact (ok_inj hfl1).symm
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            refine ⟨?_, ?_⟩
            · intro _
              unfold output.Conn.fin_goes at hfg
              have ⟨howed, htu⟩ : c'.incarnation.send.fin ≠ conn.Fin.None ∧ t = u := by
                cases hc : c'.incarnation.send.fin with
                | None => rw [hc] at hfg; rw [← ok_inj hfg] at hf; exact absurd hf (by simp)
                | Queued =>
                  rw [hc] at hfg; rw [← ok_inj hfg] at hf
                  exact ⟨by simp, by simpa using hf⟩
                | Sent at' =>
                  rw [hc] at hfg; rw [← ok_inj hfg] at hf
                  exact ⟨by simp, by simp at hf; exact hf.2⟩
              subst htu
              refine ⟨howed, ?_, hN, ?_, ?_⟩
              · simp only; rw [hfl1v]; exact (bits_fin fl hflv).2
              · simp only; omega
              · simp only; omega
            · exact next_text_span c' u t fl1 hN huv textBound
                (by rw [hfl1v]; exact (bits_fin fl hflv).2)
          · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            refine ⟨finOk_of_bit0 c' _ ?_, next_text_span c' u t fl hN huv textBound ?_⟩
            · simp only; rcases hflv with rfl | rfl
              · exact bit0_ack
              · exact bit0_ack_psh
            · rcases hflv with rfl | rfl
              · exact bit1_ack
              · exact bit1_ack_psh
        · exact handle_tail { c' with incarnation.congestion := { c'.incarnation.congestion with recovery := c'.incarnation.congestion.recovery, repair := r1 } } rfl hs
      · exact handle_tail { c' with incarnation.congestion := { c'.incarnation.congestion with recovery := c'.incarnation.congestion.recovery } } rfl hs
  have handle_text : ∀ (u t : U64),
      u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      t.val ≤ u.val →
      output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro u t huv textBound hs
    unfold output.Conn.plan_new_text at hs
    obtain ⟨fin, hfg, hs⟩ := bind_ok_inv hs
    split at hs
    · obtain ⟨fl, hfl, hs⟩ := bind_ok_inv hs
      have hflv : fl = arrive.ACK ∨ fl = arrive.ACK ||| arrive.PSH := by
        split at hfl
        · exact Or.inr (ok_inj hfl).symm
        · exact Or.inl (ok_inj hfl).symm
      split at hs
      · rename_i hf
        obtain ⟨fl1, hfl1, hs⟩ := bind_ok_inv hs
        have hfl1v : fl1 = fl ||| arrive.FIN := by simp only [lift] at hfl1; exact (ok_inj hfl1).symm
        have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        refine ⟨?_, ?_⟩
        · intro _
          unfold output.Conn.fin_goes at hfg
          have ⟨howed, htu⟩ : c.incarnation.send.fin ≠ conn.Fin.None ∧ t = u := by
            cases hc : c.incarnation.send.fin with
            | None => rw [hc] at hfg; rw [← ok_inj hfg] at hf; exact absurd hf (by simp)
            | Queued =>
              rw [hc] at hfg; rw [← ok_inj hfg] at hf
              exact ⟨by simp, by simpa using hf⟩
            | Sent at' =>
              rw [hc] at hfg; rw [← ok_inj hfg] at hf
              exact ⟨by simp, by simp at hf; exact hf.2⟩
          subst htu
          refine ⟨howed, ?_, hN, ?_, ?_⟩
          · simp only; rw [hfl1v]; exact (bits_fin fl hflv).2
          · simp only; omega
          · simp only; omega
        · exact next_text_span c u t fl1 hN huv textBound
            (by rw [hfl1v]; exact (bits_fin fl hflv).2)
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        refine ⟨finOk_of_bit0 c _ ?_, next_text_span c u t fl hN huv textBound ?_⟩
        · simp only; rcases hflv with rfl | rfl
          · exact bit0_ack
          · exact bit0_ack_psh
        · rcases hflv with rfl | rfl
          · exact bit1_ack
          · exact bit1_ack_psh
    · obtain ⟨_, _, hs⟩ := bind_ok_inv hs
      split at hs
      · rename_i guard
        have available : 0 < u.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
          exact guard.1.2
        obtain ⟨text, textRun, hs⟩ := bind_ok_inv hs
        have fits := (TcpLayerSegmentOut.fits_bounds iR iM eR eM c
          u c.incarnation.agreed.send_mss text textRun).2.2
        obtain ⟨flag, flagRun, hs⟩ := bind_ok_inv hs
        have flagEq : flag = arrive.ACK ||| arrive.PSH := by
          simp only [lift] at flagRun; exact (ok_inj flagRun).symm
        split at hs
        · obtain rfl := output.Planned.Segment.inj (ok_inj hs)
          rw [flagEq]
          exact ⟨finOk_of_bit0 c _ bit0_ack_psh,
            next_text_span c u text _ hN huv fits bit1_ack_psh⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj hs)
          rw [flagEq]
          exact ⟨finOk_of_bit0 c _ bit0_ack_psh,
            next_text_span c u 1#u64 _ hN huv (by change 1 ≤ u.val; omega) bit1_ack_psh⟩
      · obtain ⟨_, _, hs⟩ := bind_ok_inv hs
        split at hs
        · obtain ⟨_, _, hs⟩ := bind_ok_inv hs
          obtain rfl := output.Planned.Segment.inj (ok_inj hs)
          exact ⟨finOk_of_bit0 c _ bit0_ack, no_text_span c _ rfl⟩
        · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          split at hs
          · split at hs <;> simp at hs
          · rename_i p
            obtain rfl := output.Planned.Segment.inj (ok_inj hs)
            exact plan_ack_fin_span iR iM eR eM c p ho
  have handle_fast : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c → u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      (do
        let (a, text) ←
          if u > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM c' u c.incarnation.agreed.send_mss
            ok (c.incarnation.agreed, text1)
          else ok (c.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM { c' with incarnation.agreed := a } u text) = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro c' u hceq huv hs
    rcases hceq with rfl
    obtain ⟨⟨a, t⟩, hat, hs⟩ := bind_ok_inv hs
    simp only [uncurry_apply_pair] at hs
    have ⟨ha, textBound⟩ : a = c'.incarnation.agreed ∧ t.val ≤ u.val := by
      split at hat
      · obtain ⟨amount, amountRun, hat⟩ := bind_ok_inv hat
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
          c' u c'.incarnation.agreed.send_mss amount amountRun).2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, Nat.zero_le _⟩
    subst ha
    exact handle_text u t huv textBound hs
  have handle_cold : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c → u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      output.Conn.plan_new_cold iR iM eR eM c' u = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro c' u hceq huv hs
    rcases hceq with rfl
    unfold output.Conn.plan_new_cold at hs
    obtain ⟨limited, hlimited, hs⟩ := bind_ok_inv hs
    cases limited with
    | some p =>
      have hplan := ok_inj hs
      simp only [output.Planned.Segment.injEq] at hplan
      subst p
      obtain ⟨_, seq, flags, available⟩ :=
        TcpLayerSegmentOut.plan_limited_transmit_ok iR iM eR eM c' u pl hlimited
      refine ⟨finOk_of_bit0 _ _ (by rw [flags]; exact bit0_ack_psh), ?_⟩
      intro positive
      rw [seq, flags]
      exact ⟨hN, by omega, bit1_ack_psh⟩
    | none =>
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      apply ite_ok hs
      · intro hs
        unfold output.Conn.plan_new_initial at hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        apply ite_ok hs
        · intro hs; exact handle_tx c' u true rfl huv hs
        · intro hs
          obtain ⟨⟨a, t⟩, hat, hs⟩ := bind_ok_inv hs
          simp only [uncurry_apply_pair] at hs
          have ⟨ha, textBound⟩ : a = c'.incarnation.agreed ∧ t.val ≤ u.val := by
            split at hat
            · obtain ⟨amount, amountRun, hat⟩ := bind_ok_inv hat
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              obtain ⟨ordinary, ordinaryRun, comparison⟩ :=
                TcpLayerSegmentOut.sendable_counted_le iR iM eR eM c' u c'.incarnation.agreed.send_mss amount amountRun
              exact ⟨rfl, comparison.trans (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
                c' u c'.incarnation.agreed.send_mss ordinary ordinaryRun).2⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, Nat.zero_le _⟩
          subst ha
          exact handle_text u t huv textBound hs
      · intro hs; exact handle_tx c' u false rfl huv hs
  unfold output.Conn.plan_new at h
  obtain ⟨u, hu, h⟩ := bind_ok_inv h
  have huv : u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) :=
    unsent_val iR iM eR eM c u hu
  apply ite_ok h
  · intro hs
    obtain ⟨⟨f, b1⟩, hfb, hs⟩ := bind_ok_inv hs
    have hf : f = c.incarnation.send.fin := by
      cases hc : c.incarnation.send.fin <;> rw [hc] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
    subst hf
    simp only [uncurry_apply_pair] at hs
    obtain ⟨⟨owed, b2⟩, hob, hs⟩ := bind_ok_inv hs
    have ho : owed = c.incarnation.keep_alive_owed := by
      cases hc : c.incarnation.keep_alive_owed <;> rw [hc] at hob <;> exact (Prod.mk.inj (ok_inj hob)).1.symm
    subst ho
    simp only [uncurry_apply_pair] at hs
    apply ite_ok hs
    · intro hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      have hf := plan_ack_fin_span iR iM eR eM _ _ ho
      simpa using hf
    · intro hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      apply ite_ok hs
      · intro hs; exact handle_cold _ u rfl huv hs
      · intro hs; exact handle_fast _ u rfl huv hs
  · intro hs
    obtain ⟨_, -, hs⟩ := bind_ok_inv hs
    obtain ⟨_, -, hs⟩ := bind_ok_inv hs
    obtain ⟨_, -, hs⟩ := bind_ok_inv hs
    apply ite_ok hs
    · intro hs; exact handle_cold _ u rfl huv hs
    · intro hs; exact handle_fast _ u rfl huv hs

/-- RFC 9293 section 3.10.4: a plan with the FIN bit is owed one and follows
every queued octet (`FinOk`). Hypotheses, each a layer invariant of every
reachable row: SND.UNA ≤ `send.next`, and the place of a sent FIN not yet
acknowledged follows every queued octet (the place it was first sent at,
by this theorem, and no SEND is taken after CLOSE). -/
theorem plan_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho
    unfold output.segment_or_nothing at ho
    split at ho
    · simp at ho
    · have := ok_inj ho; simp only [output.Planned.Segment.injEq] at this; rw [this]
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro hs
    unfold output.Conn.plan_open at hs
    split at hs
    · obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      exact plan_syn_fin_span iR iM eR eM c i pl (bit0_syn_ack i (by simp only [lift] at hi; exact (ok_inj hi).symm)) ho
    · obtain ⟨⟨r, b⟩, hrb, hs⟩ := bind_ok_inv hs
      have hr : r = c.incarnation.resend := by
        cases hc : c.incarnation.resend <;> rw [hc] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      subst hr
      simp only [uncurry_apply_pair] at hs
      split at hs
      · have hf := plan_new_fin_span iR iM eR eM _ pl (by simpa using hN) hs
        simpa using hf
      · unfold output.Conn.plan_owed at hs
        obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        cases o with
        | none =>
          have hf := plan_new_fin_span iR iM eR eM _ pl (by simpa using hN) hs
          simpa using hf
        | some p =>
          obtain ⟨_, -, hs⟩ := bind_ok_inv hs
          split at hs
          · obtain ⟨o1, ho1, hs⟩ := bind_ok_inv hs
            cases o1 with
            | none => cases ok_inj hs
            | some a =>
              have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
              have hf := plan_ack_fin_span iR iM eR eM _ _ ho1
              simpa using hf
          · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            have hf := plan_resend_fin_span iR iM eR eM _ p (by simpa using finAt) ho
            simpa using hf
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro hs
    unfold output.Conn.plan_syn_received at hs
    split at hs
    · obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      exact plan_syn_fin_span iR iM eR eM c i pl
        (bit0_syn_ack i (by simp only [lift] at hi; exact (ok_inj hi).symm)) ho
    · obtain ⟨⟨f, b⟩, hfb, hs⟩ := bind_ok_inv hs
      have hfb_eq : f = c.incarnation.send.fin ∧ (b = true → c.incarnation.send.fin = conn.Fin.Queued) := by
        cases hc : c.incarnation.send.fin <;> rw [hc] at hfb <;>
          obtain ⟨h1, h2⟩ := Prod.mk.inj (ok_inj hfb) <;>
          exact ⟨h1.symm, fun hb => by subst h2; first | rfl | cases hb⟩
      rcases hfb_eq with ⟨hf, hbq⟩
      subst hf
      simp only [uncurry_apply_pair] at hs
      split at hs
      · rename_i hb
        have hfinq : c.incarnation.send.fin = conn.Fin.Queued := hbq hb
        split at hs
        · rename_i hlen0
          obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
          have hpl := output.Planned.Segment.inj (ok_inj hs)
          subst hpl
          have hi_eq : i = arrive.FIN ||| arrive.ACK := by
            simp only [lift] at hi; exact (ok_inj hi).symm
          refine ⟨?_, no_text_span c _ rfl⟩
          intro _
          refine ⟨by rw [hfinq]; simp, ?_, hN, ?_, by simp⟩
          · rw [hi_eq]; simp [arrive.FIN, arrive.ACK]; decide
          · have hlenv : c.send_buffer.len.val = 0 := by rw [hlen0]; rfl
            simp [hlenv]; omega
        · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          have := son o hs; subst this
          exact plan_ack_fin_span iR iM eR eM c pl ho
      · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        have := son o hs; subst this
        exact plan_ack_fin_span iR iM eR eM c pl ho
  unfold output.Conn.plan at h
  split at h
  all_goals first
    | exact opn h
    | exact syn_rcvd h
    | (obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       first
         | exact plan_ack_fin_span iR iM eR eM c pl ho
         | exact plan_syn_fin_span iR iM eR eM c _ pl bit0_syn ho)

end plan

end TcpLayerSegmentFin

#print axioms TcpLayerSegmentFin.plan_fin_span

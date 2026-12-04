import CodecMeaning.Copy
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok min64_val usize_lt cast_usize_u64
  cast_u64_usize)

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem data_mss_cold_le (c : conn.Conn B E) (dm : U64)
    (h : output.Conn.data_mss_cold iR iM eR eM c = ok dm) : dm.val ≤ c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss_cold at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · obtain rfl := ok_inj h; exact Nat.le_refl _
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨extra, _, h⟩ := bind_ok_inv h
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (sub0_spec c.incarnation.agreed.send_mss extra)
    rw [h] at hz; obtain rfl := ok_inj hz; omega

theorem data_mss_le (c : conn.Conn B E) (dm : U64)
    (h : output.Conn.data_mss iR iM eR eM c = ok dm) : dm.val ≤ c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain rfl := ok_inj h; exact Nat.le_refl _
  · exact data_mss_cold_le iR iM eR eM c dm h

theorem plan_limited_transmit_bounds (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_limited_transmit iR iM eR eM c u = ok (some pl)) :
    LimitedTransmitPlan c pl ∧ pl.seq = c.incarnation.send.next ∧ pl.text.val ≤ u.val := by
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
  obtain ⟨f, hf, hfv⟩ := ok_of_spec (sub0_spec c.incarnation.send.max c.incarnation.send.una)
  have hfv' : flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val := by
    rw [ok_inj (hflight.symm.trans hf)]
    exact hfv
  split at h
  · simp at h
  · rename_i hunavailable
    have hgates : c.incarnation.send_cold.limited_credit ≠ 0#u8 ∧ c.ecn.timer_hold = false ∧
        c.incarnation.send.next.val = c.incarnation.send.max.val ∧ c.incarnation.congestion.cwnd.val ≤ flight.val := by
      simpa [Bool.or_eq_true, not_or, not_lt, and_assoc] using hunavailable
    obtain ⟨mss, hmss, h⟩ := bind_ok_inv h
    obtain ⟨avail, havail, h⟩ := bind_ok_inv h
    obtain ⟨room, -, h⟩ := bind_ok_inv h
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    obtain ⟨bonus, hbonus, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨limit, hlimit, h⟩ := bind_ok_inv h
    obtain ⟨left, hleft, h⟩ := bind_ok_inv h
    split at h
    · simp at h
    · rename_i hsize
      have hsizes : text ≠ 0#u64 ∧ text.val ≤ left.val := by
        simpa [Bool.or_eq_true, not_or, not_lt] using hsize
      obtain rfl := Option.some.inj (ok_inj h)
      have hpositive : 0 < text.val := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hsizes.1 (UScalar.eq_of_val_eq hz)
      have hmss' := data_mss_cold_le iR iM eR eM c mss hmss
      have havail' := min64_val _ _ _ havail
      have htext' := min64_val _ _ _ htext
      have hlimit' := min64_val _ _ _ hlimit
      have hbonus' := mul_ok _ _ _ hbonus
      have htwo : (2#u64 : U64).val = 2 := rfl
      rw [htwo] at hbonus'
      rw [core.num.U64.saturating_add_val_eq] at hlimit'
      obtain ⟨capacity, hcapacity, hcapacityVal⟩ := ok_of_spec (sub0_spec limit flight)
      have hleft' : left.val = limit.val - flight.val := by
        rw [ok_inj (hleft.symm.trans hcapacity)]
        exact hcapacityVal
      obtain ⟨credit, unheld, nextVal, cwnd⟩ := hgates
      have next : c.incarnation.send.next = c.incarnation.send.max := UScalar.eq_of_val_eq nextVal
      refine ⟨⟨next, credit, unheld, hfv' ▸ cwnd, hpositive, by dsimp only; omega, ?_, ?_, rfl⟩,
        rfl, by dsimp only; omega⟩
      · dsimp only
        omega
      · dsimp only
        omega

theorem plan_limited_transmit_ok (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_limited_transmit iR iM eR eM c u = ok (some pl)) :
    PlanOk c pl ∧ pl.seq = c.incarnation.send.next ∧
      pl.flags = arrive.ACK ||| arrive.PSH ∧ pl.text.val ≤ u.val := by
  obtain ⟨bounds, seqAtNext, length⟩ := plan_limited_transmit_bounds iR iM eR eM c u pl h
  have flags : pl.flags = arrive.ACK ||| arrive.PSH := by
    obtain ⟨_, _, _, _, _, _, _, _, flags⟩ := bounds
    exact flags
  exact ⟨Or.inl ⟨seqAtNext, Or.inr (Or.inr (Or.inr bounds))⟩, seqAtNext, flags, length⟩

/-- A fast retransmit, or a partial acknowledgment's (`plan_first`, RFC
5681 section 3.2 step 3, RFC 6582 section 3.2 step 3): from SND.UNA or
past it, no more than is outstanding and one segment. -/
theorem plan_first_ok (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧ pl.text.val ≤ c.incarnation.send.max.val - pl.seq.val ∧
      pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
      (pl.seq = c.incarnation.send.una ∨ pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val) := by
  unfold output.Conn.plan_first at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨d0, hd0, h⟩ := bind_ok_inv h
  split at h
  · -- The zero-window probe: one octet at SND.UNA, inside the flight.
    rename_i hc
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    have hd_le := data_mss_le iR iM eR eM _ d0 hd0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨_, _⟩, hum⟩, _⟩, _⟩, hdpos⟩ := hc
    have hd1 : 0 < d0.val := hdpos
    have hum' : c.incarnation.send.una.val < c.incarnation.send.max.val := hum
    have hsm : d0.val ≤ c.incarnation.agreed.send_mss.val := hd_le
    refine ⟨Nat.le_refl _, ?_, ?_, Or.inl rfl⟩ <;> simp <;> omega
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv := min64_val _ _ _ hi
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  have hfrv := max64_val _ _ _ hfr
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  unfold assemble.Runs.first_hole at hfh
  obtain ⟨rows, -, hfh⟩ := bind_ok_inv hfh
  obtain ⟨h1, h2⟩ := first_hole_bounds _ _ _ _ _ _ hfh
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  have hsab : c.incarnation.send.una.val ≤ start.val ∧ avail.val ≤ c.incarnation.send.max.val - start.val ∧
      (start = c.incarnation.send.una ∨ start.val + avail.val ≤ c.incarnation.send.max.val) := by
    split at hsa
    · rename_i hc
      have hlt' : hs.val < he.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      have hmax := h2 hlt'
      simp only [lift, bind_ok] at hsa
      obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
      obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i3, hi3, hsa⟩ := bind_ok_inv hsa
      obtain ⟨_, hi3v⟩ := sub_ok _ _ _ hi3
      obtain ⟨i4, hi4, hsa⟩ := bind_ok_inv hsa
      have hi4v := min64_val _ _ _ hi4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      exact ⟨by omega, by omega, Or.inr (by omega)⟩
    · obtain ⟨i1, hi1, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i1', hi1', hi1v⟩ := ok_of_spec (sub0_spec c.incarnation.send.max c.incarnation.send.una)
      rw [hi1] at hi1'; obtain rfl := ok_inj hi1'
      simp only [lift, bind_ok] at hsa
      obtain ⟨i3, hi3, hsa⟩ := bind_ok_inv hsa
      have hi3v := min64_val _ _ _ hi3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      exact ⟨le_refl _, by omega, Or.inl rfl⟩
  simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨room, -, h⟩ := bind_ok_inv h
  obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
  have hdm_le := data_mss_le iR iM eR eM c dm hdm
  obtain ⟨t0, ht0, h⟩ := bind_ok_inv h
  have ht0v := min64_val _ _ _ ht0
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := min64_val _ _ _ ht
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · have hpeq := Option.some.inj (ok_inj h); subst hpeq
    obtain ⟨e1, e2⟩ := plan_again_fields iR iM eR eM _ _ _ _ hp
    rw [e1, e2]
    exact ⟨hsab.1, by omega, by omega, hsab.2.2.imp id (fun hle => by omega)⟩

theorem plan_ecn_hold_ok (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : PlanOk c pl := by
  unfold output.Conn.plan_ecn_hold at h
  obtain ⟨mss, hmss, h⟩ := bind_ok_inv h
  have hmss_le := data_mss_cold_le iR iM eR eM c mss hmss
  obtain ⟨ts_room, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨f, finSent⟩, hf, h⟩ := bind_ok_inv h
  have sameFin : f = c.incarnation.send.fin := by
    cases tag : c.incarnation.send.fin <;> rw [tag] at hf <;>
      exact (Prod.mk.inj (ok_inj hf)).1.symm
  subst f
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  have handle_fin_tail :
      (do
        let b ← output.Conn.fin_goes iR iM eR eM c 0#u64 u
        if (finSent && b) = true then
          let i ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i })
        else
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if ((b2 && decide (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.ack_owed)) = true then
            let i ← c.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else
            let o ← output.Conn.plan_ack iR iM eR eM c
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → PlanOk c pl := by
    intro ht
    obtain ⟨_, -, ht⟩ := bind_ok_inv ht
    split at ht
    · obtain ⟨_, -, ht⟩ := bind_ok_inv ht
      have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    · obtain ⟨b2, -, ht⟩ := bind_ok_inv ht
      split at ht
      · rename_i hc2
        obtain ⟨i, hi, ht⟩ := bind_ok_inv ht
        have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
        obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
        have one : (1#u64 : U64).val = 1 := rfl
        have hmu : c.incarnation.send.max = c.incarnation.send.una := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; exact hc2.1.2
        refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu, rfl⟩))
        simp only; omega
      · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
        split at ht
        · split at ht <;> simp at ht
        · rename_i p
          have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
          exact plan_ack_ok iR iM eR eM _ _ ho
  split at h
  · obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv := sendable_unsent_val iR iM eR eM c u mss i hi
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    have hi1v := min64_val _ _ _ hi1
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have htv := min64_val _ _ _ htext
    split at h
    · obtain ⟨fin, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases hiv with h0 | ⟨h1, h2⟩
        · exact Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
      · have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases hiv with h0 | ⟨h1, h2⟩
        · exact Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
    · exact handle_fin_tail h
  · exact handle_fin_tail h

/-- What `plan` chooses is one of `PlanOk`'s kinds. When the lost segments
of the scoreboard are owed (`Resend::Lost`), the segment may be the lost
one `plan_lost` gives (RFC 6675 section 4, `NextSeg` rule 1); it is a
retransmission of text sent before, `PlanOk`'s third kind, on a scoreboard
that is `Apart` with every run ending at or before the highest position
sent, under the storage law `PoolProofs.Lawful` for the scoreboard's
storage (`hlost`, which is asked for in no other state). -/
theorem plan_ok (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧ ∧
        ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.incarnation.send.max.val) :
    PlanOk c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho
    unfold output.segment_or_nothing at ho
    split at ho
    · simp at ho
    · have := ok_inj ho; simp only [output.Planned.Segment.injEq] at this; rw [this]
  have syn : ∀ f, output.Conn.plan_syn iR iM eR eM c f = ok (some pl) → PlanOk c pl := by
    intro f hs
    unfold output.Conn.plan_syn at hs
    split at hs
    · rename_i he; obtain rfl := Option.some.inj (ok_inj hs); exact Or.inl ⟨he.symm, Or.inl rfl⟩
    · exact plan_ack_ok iR iM eR eM c pl hs
  have ite_ok : ∀ {α : Type} {P : Prop} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (a = ok r → P) → (b = ok r → P) → P := by
    intro α P p _ a b r h ha hb
    split at h
    · exact ha h
    · exact hb h
  have handle_tx : ∀ (c' : conn.Conn B E) (u : U64) (counted : Bool),
      c' = c → output.Conn.plan_new_tx iR iM eR eM c' u counted = ok (.Segment pl) → PlanOk c pl := by
    intro c' u counted hceq hs
    rcases hceq with rfl
    unfold output.Conn.plan_new_tx at hs
    apply ite_ok hs
    · intro hs; exact plan_ecn_hold_ok iR iM eR eM _ _ _ hs
    · intro hs
      obtain ⟨mss, hmss, hs⟩ := bind_ok_inv hs
      have hmss_le := data_mss_cold_le iR iM eR eM c' mss hmss
      obtain ⟨ts_room, -, hs⟩ := bind_ok_inv hs
      obtain ⟨⟨r, in_fast⟩, hr, hs⟩ := bind_ok_inv hs
      have hr_eq : r = c'.incarnation.congestion.recovery := by
        cases hx : c'.incarnation.congestion.recovery <;> rw [hx] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
      subst hr_eq
      simp only [uncurry_apply_pair] at hs
      obtain ⟨hold, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      have handle_tail : ∀ (c1 : conn.Conn B E),
          c1.incarnation.send = c'.incarnation.send → c1.incarnation.congestion.cwnd = c'.incarnation.congestion.cwnd →
          c1.incarnation.agreed = c'.incarnation.agreed → c1.timers.persist = c'.timers.persist →
          c1.now = c'.now →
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
                | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → PlanOk c' pl := by
        intro c1 hs1 hcw1 ha1 hp1 hn1 ht
        obtain ⟨b, hb, ht⟩ := bind_ok_inv ht
        split at ht
        · rename_i hc
          obtain ⟨i0, hi0, ht⟩ := bind_ok_inv ht
          obtain ⟨f, hf, ht⟩ := bind_ok_inv ht
          have hfv := min64_val _ _ _ hf
          obtain ⟨_, -, ht⟩ := bind_ok_inv ht
          have hbt : b = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.1.1.2
          split at ht
          · have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            rcases fits_val iR iM eR eM c1 u mss i0 hi0 with h1 | h0
            · have hm := fits_mss iR iM eR eM c1 u mss i0 hi0
              rw [hs1, hcw1] at h1
              exact Or.inl ⟨by rw [hs1], Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
            · exact Or.inl ⟨by rw [hs1], Or.inl (by dsimp only; omega)⟩
          · have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            have hmu : c'.incarnation.send.max = c'.incarnation.send.una := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.1.2
            have hmss0 : 0 < c'.incarnation.agreed.send_mss.val := by
              have hm : 0 < mss.val := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2
              omega
            exact Or.inl ⟨by rw [hs1], Or.inr (Or.inr (Or.inl ⟨by simp, by rw [hb, hbt], hmu, hmss0⟩))⟩
        · obtain ⟨b2, -, ht⟩ := bind_ok_inv ht
          split at ht
          · rename_i hc2
            obtain ⟨i, hi, ht⟩ := bind_ok_inv ht
            have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
            have one : (1#u64 : U64).val = 1 := rfl
            have hmu : c'.incarnation.send.max = c'.incarnation.send.una := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; rw [← hs1]; exact hc2.1.2
            refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu, rfl⟩))
            simp only; rw [← hs1]; omega
          · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
            split at ht
            · split at ht <;> simp at ht
            · rename_i p
              have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
              obtain ⟨seq, text⟩ := plan_ack_fields iR iM eR eM c1 p ho
              rw [hs1] at seq
              exact Or.inr (Or.inl ⟨seq, text⟩)
      split at hs
      · obtain ⟨⟨s, r1, text⟩, htext, hs⟩ := bind_ok_inv hs
        have hst : s = c'.incarnation.send ∧ (text.val = 0 ∨
            (c'.incarnation.send.next.val + text.val ≤ c'.incarnation.send.una.val + min c'.incarnation.send.window.val c'.incarnation.congestion.cwnd.val ∧
              text.val ≤ c'.incarnation.agreed.send_mss.val)) := by
          split at htext
          · obtain ⟨i0, hi0, htext⟩ := bind_ok_inv htext
            have hi0_v := sendable_pick_val iR iM eR eM _ counted u mss i0 hi0
            obtain ⟨raw, hraw, htext⟩ := bind_ok_inv htext
            have hraw_le := min64_val _ _ _ hraw
            obtain ⟨⟨r2, b⟩, -, htext⟩ := bind_ok_inv htext
            simp only [uncurry_apply_pair] at htext
            obtain ⟨⟨s1, i⟩, hsi, htext⟩ := bind_ok_inv htext
            have hs1_i : s1 = c'.incarnation.send ∧ i.val ≤ raw.val := by
              split at hsi
              · obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                simp only [lift, bind_ok] at hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨t1, ht1, hsi⟩ := bind_ok_inv hsi
                have ht1v : t1.val ≤ raw.val := by
                  split at ht1
                  · rw [← ok_inj ht1]
                    exact Nat.zero_le _
                  · have hm := min64_val _ _ _ ht1
                    omega
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, ht1v⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, le_refl _⟩
            simp only [uncurry_apply_pair] at htext
            obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (ok_inj htext)
            refine ⟨hs1_i.1, ?_⟩
            rcases hi0_v with h0 | ⟨h1, h2⟩
            · left; omega
            · by_cases hi0z : text.val = 0
              · exact Or.inl hi0z
              · exact Or.inr ⟨by dsimp only at h1; omega, by omega⟩
          · obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (ok_inj htext)
            exact ⟨rfl, Or.inl rfl⟩
        obtain ⟨rfl, htv⟩ := hst
        simp only [uncurry_apply_pair] at hs
        obtain ⟨fin, -, hs⟩ := bind_ok_inv hs
        split at hs
        · obtain ⟨fl, -, hs⟩ := bind_ok_inv hs
          split at hs
          · obtain ⟨_, -, hs⟩ := bind_ok_inv hs
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            rcases htv with h0 | h1
            · exact Or.inl ⟨rfl, Or.inl h0⟩
            · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
          · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            rcases htv with h0 | h1
            · exact Or.inl ⟨rfl, Or.inl h0⟩
            · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
        · exact handle_tail { c' with incarnation := { c'.incarnation with congestion := { c'.incarnation.congestion with recovery := c'.incarnation.congestion.recovery, repair := r1 } } }
            rfl rfl rfl rfl rfl hs
      · exact handle_tail { c' with incarnation := { c'.incarnation with congestion := { c'.incarnation.congestion with recovery := c'.incarnation.congestion.recovery } } }
          rfl rfl rfl rfl rfl hs
  have handle_text : ∀ (u t : U64),
      (t.val = 0 ∨ (c.incarnation.send.next.val + t.val ≤
        c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val ∧
        t.val ≤ c.incarnation.agreed.send_mss.val)) →
      output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl) → PlanOk c pl := by
    intro u t htv hs
    unfold output.Conn.plan_new_text at hs
    obtain ⟨fin, -, hs⟩ := bind_ok_inv hs
    split at hs
    · obtain ⟨fl, -, hs⟩ := bind_ok_inv hs
      split at hs
      · obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases htv with h0 | h1
        · exact Or.inl ⟨rfl, Or.inl h0⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        rcases htv with h0 | h1
        · exact Or.inl ⟨rfl, Or.inl h0⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
    · obtain ⟨b, hb, hs⟩ := bind_ok_inv hs
      split at hs
      · rename_i hc
        obtain ⟨f, hf, hs⟩ := bind_ok_inv hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        have hbt : b = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.1
        split at hs
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          rcases fits_val iR iM eR eM _ _ _ _ hf with h1 | h0
          · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨h1, fits_mss iR iM eR eM _ _ _ _ hf⟩)⟩
          · exact Or.inl ⟨rfl, Or.inl h0⟩
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          have hmu : c.incarnation.send.max = c.incarnation.send.una := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.2
          have hmss0 : 0 < c.incarnation.agreed.send_mss.val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp, by rw [hb, hbt], hmu, hmss0⟩))⟩
      · obtain ⟨b2, -, hs⟩ := bind_ok_inv hs
        split at hs
        · rename_i hc2
          obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
          have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
          have one : (1#u64 : U64).val = 1 := rfl
          have hmu : c.incarnation.send.max = c.incarnation.send.una := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; exact hc2.1.2
          refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu, rfl⟩))
          simp only; omega
        · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          split at hs
          · split at hs <;> simp at hs
          · rename_i p
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            exact plan_ack_ok iR iM eR eM c p ho
  have handle_fast : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c →
      (do
        let (a, text) ←
          if u > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM c' u c.incarnation.agreed.send_mss
            ok (c.incarnation.agreed, text1)
          else ok (c.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM { c' with incarnation := { c'.incarnation with agreed := a } } u text) = ok (.Segment pl) → PlanOk c pl := by
    intro c' u hceq hs
    rcases hceq with rfl
    obtain ⟨⟨a, t⟩, hat, hs⟩ := bind_ok_inv hs
    simp only [uncurry_apply_pair] at hs
    have ha_t : a = c'.incarnation.agreed ∧ (t.val = 0 ∨
        (c'.incarnation.send.next.val + t.val ≤ c'.incarnation.send.una.val + min c'.incarnation.send.window.val c'.incarnation.congestion.cwnd.val ∧
          t.val ≤ c'.incarnation.agreed.send_mss.val)) := by
      split at hat
      · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, sendable_unsent_val iR iM eR eM c' u c'.incarnation.agreed.send_mss t1 ht1⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, Or.inl rfl⟩
    obtain ⟨rfl, htv⟩ := ha_t
    exact handle_text u t htv hs
  have handle_cold : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c → output.Conn.plan_new_cold iR iM eR eM c' u = ok (.Segment pl) → PlanOk c pl := by
    intro c' u hceq hs
    rcases hceq with rfl
    unfold output.Conn.plan_new_cold at hs
    obtain ⟨limited, hlimited, hs⟩ := bind_ok_inv hs
    cases limited with
    | some p =>
      have hplan := ok_inj hs
      simp only [output.Planned.Segment.injEq] at hplan
      subst p
      exact (plan_limited_transmit_ok iR iM eR eM c' u pl hlimited).1
    | none =>
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      apply ite_ok hs
      · intro hs
        unfold output.Conn.plan_new_initial at hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        apply ite_ok hs
        · intro hs; exact handle_tx c' u true rfl hs
        · intro hs
          obtain ⟨⟨a, t⟩, hat, hs⟩ := bind_ok_inv hs
          simp only [uncurry_apply_pair] at hs
          have ha_t : a = c'.incarnation.agreed ∧ (t.val = 0 ∨
              (c'.incarnation.send.next.val + t.val ≤ c'.incarnation.send.una.val + min c'.incarnation.send.window.val c'.incarnation.congestion.cwnd.val ∧
                t.val ≤ c'.incarnation.agreed.send_mss.val)) := by
            split at hat
            · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, sendable_counted_val iR iM eR eM c' u c'.incarnation.agreed.send_mss t1 ht1⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, Or.inl rfl⟩
          obtain ⟨rfl, htv⟩ := ha_t
          exact handle_text u t htv hs
      · intro hs; exact handle_tx c' u false rfl hs
  have nw : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl) → PlanOk c pl := by
    intro hs
    unfold output.Conn.plan_new at hs
    obtain ⟨u, -, hs⟩ := bind_ok_inv hs
    apply ite_ok hs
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
        exact plan_ack_ok iR iM eR eM _ _ ho
      · intro hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        apply ite_ok hs
        · intro hs; exact handle_cold _ u rfl hs
        · intro hs; exact handle_fast _ u rfl hs
    · intro hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      apply ite_ok hs
      · intro hs; exact handle_cold _ u rfl hs
      · intro hs; exact handle_fast _ u rfl hs
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → PlanOk c pl := by
    intro hs
    unfold output.Conn.plan_open at hs
    apply ite_ok hs
    · intro hs
      obtain ⟨i, -, hs⟩ := bind_ok_inv hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      exact syn _ ho
    · intro hs
      obtain ⟨⟨r, b⟩, hrb, hs⟩ := bind_ok_inv hs
      have hr : r = c.incarnation.resend := by
        cases hc : c.incarnation.resend <;> rw [hc] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      subst hr
      have hce : ({ c with incarnation := { c.incarnation with resend := c.incarnation.resend } } : conn.Conn B E) = c := rfl
      simp only [uncurry_apply_pair, hce] at hs
      apply ite_ok hs
      · intro hs; exact nw hs
      · intro hs
        unfold output.Conn.plan_owed at hs
        obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        cases o with
        | none => exact nw hs
        | some p =>
          obtain ⟨_, -, hs⟩ := bind_ok_inv hs
          apply ite_ok hs
          · intro hs
            obtain ⟨o1, ho1, hs⟩ := bind_ok_inv hs
            cases o1 with
            | none => cases ok_inj hs
            | some a =>
              have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
              exact plan_ack_ok iR iM eR eM _ _ ho1
          · intro hs
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            rw [TcpLayerSackEcn.plan_resend_rfc iR iM eR eM c] at ho
            have key : (c.incarnation.resend = conn.Resend.Lost ∧
                  output.Conn.plan_lost iR iM eR eM c = ok (some p)) ∨
                output.Conn.plan_first iR iM eR eM c = ok (some p) := by
              cases hr : c.incarnation.resend <;> rw [hr] at ho <;> dsimp only at ho <;>
                first | exact Or.inl ⟨rfl, ho⟩ | exact Or.inr ho
            rcases key with ⟨hr, hpl⟩ | hp
            · obtain ⟨lw, hap, hin⟩ := hlost hr
              obtain ⟨a1, a2, a3⟩ :=
                TcpLayerSackRecovery.plan_lost_within iR iM eR eM lw c _ hpl hap hin
              simp only [conn.Conn.send, conn.Conn.agreed] at a1 a2 a3
              exact Or.inr (Or.inr (Or.inl ⟨a1, by omega, a3, Or.inr (by omega)⟩))
            · obtain ⟨a1, a2, a3, a4⟩ := plan_first_ok iR iM eR eM _ _ hp
              exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, a4⟩))
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) → PlanOk c pl := by
    intro hs
    unfold output.Conn.plan_syn_received at hs
    apply ite_ok hs
    · intro hs
      obtain ⟨i, -, hs⟩ := bind_ok_inv hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      exact syn _ ho
    · intro hs
      obtain ⟨⟨f, b⟩, hfb, hs⟩ := bind_ok_inv hs
      have hf : f = c.incarnation.send.fin := by
        cases hc : c.incarnation.send.fin <;> rw [hc] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      subst hf
      simp only [uncurry_apply_pair] at hs
      apply ite_ok hs
      · intro hs
        apply ite_ok hs
        · intro hs
          obtain ⟨i, -, hs⟩ := bind_ok_inv hs
          have hpl := output.Planned.Segment.inj (ok_inj hs)
          subst hpl
          exact Or.inl ⟨rfl, Or.inl rfl⟩
        · intro hs
          obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          have := son o hs; subst this
          exact plan_ack_ok iR iM eR eM c pl ho
      · intro hs
        obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        have := son o hs; subst this
        exact plan_ack_ok iR iM eR eM c pl ho
  unfold output.Conn.plan at h
  split at h
  all_goals first
    | exact opn h
    | exact syn_rcvd h
    | (obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       first | exact plan_ack_ok iR iM eR eM c pl ho | exact syn _ ho)
    | (obtain ⟨i, -, h⟩ := bind_ok_inv h
       obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       exact syn _ ho)

end plan
end TcpLayerSegmentOut

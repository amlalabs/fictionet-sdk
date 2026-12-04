import TcpLayer.Lemmas.Timers.Burst.Host
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts
import TcpLayer.Lemmas.Timers.Tick.Row
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Send.Endpoint
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Data.Ring
import TcpLayer.Lemmas.Frame
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert
import TcpLayer.Lemmas.Handshake.Icmp.Specs.HostReads
import TcpLayer.Lemmas.Handshake.Host.Log
import TcpLayer.Lemmas.Data.Cong
import TcpLayer.Lemmas.Data.Kept
import TcpLayer.Lemmas.Timers.Progress
/-! # TcpLayerTopTimersRowUnsent: the planned text fits the unsent bytes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

/-! ## Section 4B: `prepare_row_buf_bound`, concrete `write`/`sent`/`unsent`, and relational `TcpTopRel` preservation -/

section Section4B_UnsentRel

open TcpLayerTopFrame

open TcpLayerTopFrameHost

open TcpLayerTopFrameHostRows

open TcpLayerTopFrameHostDue

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

private theorem plan_first_buf_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hpos : 0 < pl.text.val)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧
      (pl.seq.val - c.incarnation.send.una.val) + pl.text.val ≤ c.send_buffer.len.val := by
  unfold output.Conn.plan_first at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨u0, hu0, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rename_i hc
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    obtain ⟨u1, hu1, hu1v⟩ := TcpLayerTopTimersPlan.unsent_total iR iM eR eM c
    have hu0' : conn.Conn.unsent iR iM eR eM c = ok u0 := hu0
    rw [hu1] at hu0'
    obtain rfl := ok_inj hu0'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hupos : 0 < u1.val := hc.1.2
    have h1 : (1#u64 : U64).val = 1 := rfl
    dsimp only
    omega
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  have hfrv := TcpLayerSegmentOut.max64_val _ _ _ hfr
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  unfold assemble.Runs.first_hole at hfh
  obtain ⟨rows, -, hfh⟩ := bind_ok_inv hfh
  obtain ⟨h1, _⟩ := TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hfh
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  have hcast : (UScalar.cast UScalarTy.U64 c.send_buffer.len).val = c.send_buffer.len.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    have hb := c.send_buffer.len.hBounds
    simp only [UScalar.size, UScalarTy.numBits] at hb ⊢
    rcases System.Platform.numBits_eq with e | e <;> simp [e] at hb <;> omega
  have hsub : ∀ a b : U64, seq.sub0 a b = ok (core.num.U64.saturating_sub a b) := fun _ _ => rfl
  have hsab : c.incarnation.send.una.val ≤ start.val ∧
      (0 < avail.val → (start.val - c.incarnation.send.una.val) + avail.val ≤ c.send_buffer.len.val) := by
    split at hsa
    · simp only [lift, bind_ok, hsub] at hsa
      obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i4, hi4, hsa⟩ := bind_ok_inv hsa
      have hi4v := TcpLayerArrive.min64_val _ _ _ hi4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      have hheld : (core.num.U64.saturating_sub (UScalar.cast UScalarTy.U64 c.send_buffer.len)
          (core.num.U64.saturating_sub hs c.incarnation.send.una)).val =
          c.send_buffer.len.val - (hs.val - c.incarnation.send.una.val) := by
        simp [RttProofs.saturating_sub_u64_val, hcast]
      refine ⟨by omega, fun hav => by omega⟩
    · simp only [lift, bind_ok, hsub] at hsa
      obtain ⟨i3, hi3, hsa⟩ := bind_ok_inv hsa
      have hi3v := TcpLayerArrive.min64_val _ _ _ hi3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      exact ⟨le_refl _, fun _ => by omega⟩
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨room, -, h⟩ := bind_ok_inv h
  obtain ⟨dm, -, h⟩ := bind_ok_inv h
  obtain ⟨t0, ht0, h⟩ := bind_ok_inv h
  have ht0v := TcpLayerArrive.min64_val _ _ _ ht0
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := TcpLayerArrive.min64_val _ _ _ ht
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · have hpeq := Option.some.inj (ok_inj h); subst hpeq
    obtain ⟨e1, e2⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM _ _ _ _ hp
    rw [e2] at hpos
    rw [e1, e2]
    exact ⟨hsab.1, by have := hsab.2 (by omega); omega⟩

private theorem plan_lost_buf_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hpos : 0 < pl.text.val)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧
      (pl.seq.val - c.incarnation.send.una.val) + pl.text.val ≤ c.send_buffer.len.val := by
  unfold output.Conn.plan_lost at h
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  have hfrv := TcpLayerSegmentOut.max64_val _ _ _ hfr
  obtain ⟨edge, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  unfold assemble.Runs.first_hole at hfh
  obtain ⟨rows, -, hfh⟩ := bind_ok_inv hfh
  obtain ⟨h1, _⟩ := TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hfh
  simp only [uncurry_apply_pair] at h
  split at h
  · cases ok_inj h
  · have hcast : (UScalar.cast UScalarTy.U64 c.send_buffer.len).val = c.send_buffer.len.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      have hb := c.send_buffer.len.hBounds
      simp only [UScalar.size, UScalarTy.numBits] at hb ⊢
      rcases System.Platform.numBits_eq with e | e <;> simp [e] at hb <;> omega
    have hsub : ∀ a b : U64, seq.sub0 a b = ok (core.num.U64.saturating_sub a b) := fun _ _ => rfl
    simp only [lift, bind_ok, hsub] at h
    obtain ⟨i3, -, h⟩ := bind_ok_inv h
    obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
    have hi4v := TcpLayerArrive.min64_val _ _ _ hi4
    obtain ⟨dm, -, h⟩ := bind_ok_inv h
    obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
    have hi6v := TcpLayerArrive.min64_val _ _ _ hi6
    obtain ⟨text, htxt, h⟩ := bind_ok_inv h
    have htxtv := TcpLayerArrive.min64_val _ _ _ htxt
    split at h
    · cases ok_inj h
    · obtain ⟨p, hp, h⟩ := bind_ok_inv h
      have hpeq := Option.some.inj (ok_inj h); subst hpeq
      obtain ⟨e1, e2⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM _ _ _ _ hp
      rw [e2] at hpos
      rw [e1, e2]
      have hheld : (core.num.U64.saturating_sub (UScalar.cast UScalarTy.U64 c.send_buffer.len)
          (core.num.U64.saturating_sub hs c.incarnation.send.una)).val =
          c.send_buffer.len.val - (hs.val - c.incarnation.send.una.val) := by
        simp [RttProofs.saturating_sub_u64_val, hcast]
      refine ⟨by omega, by omega⟩

theorem plan_text_le_unsent {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (source : conn.Conn B E) (pl : output.Plan)
    (hpos : 0 < pl.text.val)
    (huna_next : source.incarnation.state ≠ .SynSent ∧ source.incarnation.state ≠ .SynReceived →
      source.incarnation.send.una.val ≤ source.incarnation.send.next.val)
    (hnext_max : source.incarnation.send.next.val ≤ source.incarnation.send.max.val)
    (huna_max : source.incarnation.send.una.val ≤ source.incarnation.send.max.val)
    (hp : output.Conn.plan iR iM eR eM source = ok (.Segment pl)) :
    source.incarnation.send.una.val ≤ pl.seq.val ∧
      (pl.seq.val - source.incarnation.send.una.val) + pl.text.val ≤ source.send_buffer.len.val := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho; unfold output.segment_or_nothing at ho
    cases o with
    | none => simp at ho
    | some x => cases ok_inj ho; rfl
  have hack_text0 : ∀ (c : conn.Conn B E),
      output.Conn.plan_ack iR iM eR eM c = ok (some pl) → False := by
    intro c ho
    have hq := (TcpLayerTopTimersBurstSent.plan_ack_quiet iR iM eR eM c pl ho).1
    rw [hq] at hpos; exact Nat.lt_irrefl 0 hpos
  have hsyn_text0 : ∀ (c : conn.Conn B E) (f : U8),
      output.Conn.plan_syn iR iM eR eM c f = ok (some pl) → False := by
    intro c f hs
    unfold output.Conn.plan_syn at hs
    split at hs
    · have hq := ok_inj hs; cases hq; simp at hpos
    · exact hack_text0 c hs
  have hnew_text : ∀ (u t : U64),
      u.val = source.send_buffer.len.val - (source.incarnation.send.next.val - source.incarnation.send.una.val) →
      t.val ≤ u.val →
      output.Conn.plan_new_text iR iM eR eM source u t = ok (.Segment pl) →
      pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
    intro u t _ htu hnt
    unfold output.Conn.plan_new_text at hnt
    obtain ⟨fin, -, hnt⟩ := bind_ok_inv hnt
    split at hnt
    · obtain ⟨_, -, hnt⟩ := bind_ok_inv hnt
      split at hnt
      · obtain ⟨_, -, hnt⟩ := bind_ok_inv hnt
        have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
        exact ⟨rfl, htu⟩
      · have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
        exact ⟨rfl, htu⟩
    · obtain ⟨b, hb, hnt⟩ := bind_ok_inv hnt
      split at hnt
      · rename_i hc
        obtain ⟨f, hf, hnt⟩ := bind_ok_inv hnt
        obtain ⟨_, -, hnt⟩ := bind_ok_inv hnt
        have hfb := TcpLayerSegmentOut.fits_bounds iR iM eR eM source u source.incarnation.agreed.send_mss f hf
        have hugt : 0 < u.val := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2
        split at hnt
        · have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
          exact ⟨rfl, hfb.2.2⟩
        · have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
          exact ⟨rfl, by show 1 ≤ u.val; omega⟩
      · obtain ⟨_, -, hnt⟩ := bind_ok_inv hnt
        split at hnt
        · obtain ⟨_, -, hnt⟩ := bind_ok_inv hnt
          have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
          simp at hpos
        · obtain ⟨o, ho, hnt⟩ := bind_ok_inv hnt
          split at hnt
          · split at hnt <;> simp at hnt
          · rename_i p
            have e := ok_inj hnt; simp only [output.Planned.Segment.injEq] at e; subst e
            exact (hack_text0 source ho).elim
  have hnew_tx : ∀ (u : U64) (counted : Bool),
      u.val = source.send_buffer.len.val - (source.incarnation.send.next.val - source.incarnation.send.una.val) →
      output.Conn.plan_new_tx iR iM eR eM source u counted = ok (.Segment pl) →
      pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
    intro u counted hu htx
    unfold output.Conn.plan_new_tx at htx
    split at htx
    · rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at htx
      obtain ⟨mss, -, htx⟩ := bind_ok_inv htx
      obtain ⟨ts_room, -, htx⟩ := bind_ok_inv htx
      obtain ⟨rtx, -, htx⟩ := bind_ok_inv htx
      split at htx
      · obtain ⟨i, hi, htx⟩ := bind_ok_inv htx
        have hib := TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM source u mss i hi
        obtain ⟨i1, hi1, htx⟩ := bind_ok_inv htx
        have hi1m := TcpLayerScoreboard.min64_val hi1
        obtain ⟨text, htext, htx⟩ := bind_ok_inv htx
        have htm := TcpLayerScoreboard.min64_val htext
        split at htx
        · obtain ⟨fin, -, htx⟩ := bind_ok_inv htx
          obtain ⟨_, -, htx⟩ := bind_ok_inv htx
          split at htx
          · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
            have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            have h_ti1 : text.val ≤ i1.val := htm ▸ Nat.min_le_left _ _
            have h_i1i : i1.val ≤ i.val := hi1m ▸ Nat.min_le_left _ _
            have h_iu : i.val ≤ u.val := hib.2
            exact ⟨rfl, by dsimp only; omega⟩
          · have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            have h_ti1 : text.val ≤ i1.val := htm ▸ Nat.min_le_left _ _
            have h_i1i : i1.val ≤ i.val := hi1m ▸ Nat.min_le_left _ _
            have h_iu : i.val ≤ u.val := hib.2
            exact ⟨rfl, by dsimp only; omega⟩
        · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
          split at htx
          · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
            have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            simp at hpos
          · obtain ⟨b2, -, htx⟩ := bind_ok_inv htx
            split at htx
            · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
              have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
              simp at hpos
            · obtain ⟨o, ho, htx⟩ := bind_ok_inv htx
              cases o with
              | none => dsimp only at htx; split at htx <;> cases ok_inj htx
              | some p =>
                have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
                exact (hack_text0 _ ho).elim
      · obtain ⟨fin, -, htx⟩ := bind_ok_inv htx
        split at htx
        · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
          have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
          simp at hpos
        · obtain ⟨b2, -, htx⟩ := bind_ok_inv htx
          split at htx
          · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
            have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            simp at hpos
          · obtain ⟨o, ho, htx⟩ := bind_ok_inv htx
            cases o with
            | none => dsimp only at htx; split at htx <;> cases ok_inj htx
            | some p =>
              have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
              exact (hack_text0 _ ho).elim
    · obtain ⟨mss, -, htx⟩ := bind_ok_inv htx
      obtain ⟨ts_room, -, htx⟩ := bind_ok_inv htx
      obtain ⟨⟨r, in_fast⟩, hr, htx⟩ := bind_ok_inv htx
      have hr_eq : r = source.incarnation.congestion.recovery := by
        cases hrc : source.incarnation.congestion.recovery <;> rw [hrc] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
      subst hr_eq
      simp only [uncurry_apply_pair] at htx
      obtain ⟨hold, -, htx⟩ := bind_ok_inv htx
      obtain ⟨_, -, htx⟩ := bind_ok_inv htx
      have handle_tail : ∀ (r1 : congestion.Repair),
          let c1 : conn.Conn B E := { source with incarnation := { source.incarnation with
              congestion := { source.incarnation.congestion with
                recovery := source.incarnation.congestion.recovery, repair := r1 } } }
          (do
            let b ← seq.reached source.incarnation.timers.persist source.now
            if ((((((¬ (in_fast && hold)) && b) &&
                (source.incarnation.send.max = source.incarnation.send.una)) &&
                (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64)) then
              let i0 ← output.Conn.fits iR iM eR eM c1 u mss
              let fits ← seq.min64 i0 ts_room
              let i ← lift (arrive.ACK ||| arrive.PSH)
              if fits > 0#u64 then
                ok (output.Planned.Segment { seq := source.incarnation.send.next, text := fits, flags := i })
              else
                ok (output.Planned.Segment { seq := source.incarnation.send.next, text := 1#u64, flags := i })
            else
              let b2 ← match source.incarnation.keep_alive_owed with
                | conn.KeepAlive.No => ok false
                | conn.KeepAlive.Owed => ok true
              if (b2 && (source.incarnation.send.max = source.incarnation.send.una)) && (¬ source.incarnation.ack_owed) then
                let i ← source.incarnation.send.next - 1#u64
                ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
              else
                let o ← output.Conn.plan_ack iR iM eR eM c1
                match o with
                | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
                | some p => ok (output.Planned.Segment p)) = ok (output.Planned.Segment pl) →
          pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
        intro r1 c1 htl
        obtain ⟨b, -, htl⟩ := bind_ok_inv htl
        split at htl
        · rename_i hc
          obtain ⟨i0, hi0, htl⟩ := bind_ok_inv htl
          obtain ⟨f, hf, htl⟩ := bind_ok_inv htl
          obtain ⟨_, -, htl⟩ := bind_ok_inv htl
          have hi0b := TcpLayerSegmentOut.fits_bounds iR iM eR eM c1 u mss i0 hi0
          have hfm := TcpLayerScoreboard.min64_val hf
          have hugt : 0 < u.val := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.2
          split at htl
          · have e := ok_inj htl; simp only [output.Planned.Segment.injEq] at e; subst e
            exact ⟨rfl, le_trans (by rw [hfm]; exact Nat.min_le_left _ _) hi0b.2.2⟩
          · have e := ok_inj htl; simp only [output.Planned.Segment.injEq] at e; subst e
            exact ⟨rfl, by show 1 ≤ u.val; omega⟩
        · obtain ⟨b2, -, htl⟩ := bind_ok_inv htl
          split at htl
          · obtain ⟨_, -, htl⟩ := bind_ok_inv htl
            have e := ok_inj htl; simp only [output.Planned.Segment.injEq] at e; subst e
            simp at hpos
          · obtain ⟨o, ho, htl⟩ := bind_ok_inv htl
            split at htl
            · split at htl <;> simp at htl
            · rename_i p
              have e := ok_inj htl; simp only [output.Planned.Segment.injEq] at e; subst e
              exact (hack_text0 c1 ho).elim
      split at htx
      · obtain ⟨⟨s, r1, text⟩, htext, htx⟩ := bind_ok_inv htx
        have hst : s = source.incarnation.send ∧ text.val ≤ u.val := by
          split at htext
          · obtain ⟨i0, hi0, htext⟩ := bind_ok_inv htext
            have hi0b := TcpLayerSegmentOut.sendable_pick_val iR iM eR eM _ counted u mss i0 hi0
            obtain ⟨raw, hraw, htext⟩ := bind_ok_inv htext
            have hraw_le := TcpLayerScoreboard.min64_val hraw
            obtain ⟨⟨r2, b⟩, -, htext⟩ := bind_ok_inv htext
            simp only [uncurry_apply_pair] at htext
            obtain ⟨⟨s1, i⟩, hsi, htext⟩ := bind_ok_inv htext
            have hi0_u : i0.val ≤ u.val := by
              cases counted
              · exact (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM _ u mss i0 hi0).2
              · obtain ⟨t0, ht0, htle, _⟩ := TcpLayerSegmentOut.sendable_counted_bounds iR iM eR eM _ u mss i0 hi0
                exact le_trans htle (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM _ u mss t0 ht0).2
            have hs1_i : s1 = source.incarnation.send ∧ i.val ≤ raw.val := by
              split at hsi
              · obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                simp only [lift, bind_ok] at hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨t1, ht1, hsi⟩ := bind_ok_inv hsi
                have ht1v : t1.val ≤ raw.val := by
                  split at ht1
                  · rw [← ok_inj ht1]; exact Nat.zero_le _
                  · have := TcpLayerScoreboard.min64_val ht1
                    have := Nat.min_le_right (i.val) raw.val
                    omega
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, ht1v⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, le_refl _⟩
            simp only [uncurry_apply_pair] at htext
            obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (ok_inj htext)
            exact ⟨hs1_i.1, by omega⟩
          · obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (ok_inj htext)
            exact ⟨rfl, Nat.zero_le _⟩
        obtain ⟨hse, htu⟩ := hst
        rw [hse] at htx
        simp only [uncurry_apply_pair] at htx
        obtain ⟨fin, -, htx⟩ := bind_ok_inv htx
        split at htx
        · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
          split at htx
          · obtain ⟨_, -, htx⟩ := bind_ok_inv htx
            have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            exact ⟨rfl, htu⟩
          · have e := ok_inj htx; simp only [output.Planned.Segment.injEq] at e; subst e
            exact ⟨rfl, htu⟩
        · exact handle_tail r1 htx
      · exact handle_tail source.incarnation.congestion.repair htx
  have hopen_case : source.incarnation.state ≠ .SynSent ∧ source.incarnation.state ≠ .SynReceived →
      output.Conn.plan_open iR iM eR eM source = ok (.Segment pl) →
      source.incarnation.send.una.val ≤ pl.seq.val ∧
        (pl.seq.val - source.incarnation.send.una.val) + pl.text.val ≤ source.send_buffer.len.val := by
    intro hns hopn
    have hun := huna_next hns
    have hnew_case : output.Conn.plan_new iR iM eR eM source = ok (.Segment pl) →
        pl.seq = source.incarnation.send.next ∧
        pl.text.val ≤ source.send_buffer.len.val - (source.incarnation.send.next.val - source.incarnation.send.una.val) := by
      intro hnw
      obtain ⟨u, hu, huv⟩ := TcpLayerTopTimersPlan.unsent_total iR iM eR eM source
      unfold output.Conn.plan_new at hnw
      rw [hu, bind_ok] at hnw
      have hfinish_cold_or_fast : ∀ (b_cold : Bool),
          (if b_cold then output.Conn.plan_new_cold iR iM eR eM source u
            else do
              let (a, text) ←
                if u > 0#u64 then do
                  let text1 ← output.Conn.sendable_unsent iR iM eR eM source u source.incarnation.agreed.send_mss
                  ok (source.incarnation.agreed, text1)
                else ok (source.incarnation.agreed, 0#u64)
              output.Conn.plan_new_text iR iM eR eM { source with incarnation := { source.incarnation with agreed := a } } u text) =
            ok (.Segment pl) →
          pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
        intro b_cold hcf
        cases b_cold with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcf
          obtain ⟨⟨a, t⟩, hat, hcf⟩ := bind_ok_inv hcf; simp only [uncurry_apply_pair] at hcf
          have ha_t : a = source.incarnation.agreed ∧ t.val ≤ u.val := by
            split at hat
            · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM source u _ t1 ht1).2⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, Nat.zero_le _⟩
          obtain ⟨rfl, htu⟩ := ha_t
          exact hnew_text u t huv htu hcf
        | true =>
          simp only [↓reduceIte] at hcf
          unfold output.Conn.plan_new_cold at hcf
          obtain ⟨limited, hlimited, hcf⟩ := bind_ok_inv hcf
          cases limited with
          | some p =>
            have hp0 := ok_inj hcf; simp only [output.Planned.Segment.injEq] at hp0; subst p
            obtain ⟨_, hseq, hlen⟩ := TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM source u pl hlimited
            exact ⟨hseq, hlen⟩
          | none =>
            obtain ⟨_, -, hcf⟩ := bind_ok_inv hcf
            split at hcf
            · unfold output.Conn.plan_new_initial at hcf
              obtain ⟨_, -, hcf⟩ := bind_ok_inv hcf
              split at hcf
              · exact hnew_tx u true huv hcf
              · obtain ⟨⟨a, t⟩, hat, hcf⟩ := bind_ok_inv hcf; simp only [uncurry_apply_pair] at hcf
                have ha_t : a = source.incarnation.agreed ∧ t.val ≤ u.val := by
                  split at hat
                  · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
                    obtain ⟨t0, ht0, htle, _⟩ :=
                      TcpLayerSegmentOut.sendable_counted_bounds iR iM eR eM source u _ t1 ht1
                    have hb0 := TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM source u _ t0 ht0
                    exact ⟨rfl, le_trans htle hb0.2⟩
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
                    exact ⟨rfl, Nat.zero_le _⟩
                obtain ⟨rfl, htu⟩ := ha_t
                exact hnew_text u t huv htu hcf
            · exact hnew_tx u false huv hcf
      split at hnw
      · obtain ⟨⟨f, b⟩, hf, hnw⟩ := bind_ok_inv hnw; simp only [uncurry_apply_pair] at hnw
        obtain ⟨⟨ka, b1⟩, hka_b, hnw⟩ := bind_ok_inv hnw; simp only [uncurry_apply_pair] at hnw
        have hfk : f = source.incarnation.send.fin ∧ ka = source.incarnation.keep_alive_owed := by
          have hf1 : f = source.incarnation.send.fin := by
            cases hfc : source.incarnation.send.fin <;> rw [hfc] at hf <;> exact (Prod.mk.inj (ok_inj hf)).1.symm
          have hk1 : ka = source.incarnation.keep_alive_owed := by
            cases hkc : source.incarnation.keep_alive_owed <;> rw [hkc] at hka_b <;> exact (Prod.mk.inj (ok_inj hka_b)).1.symm
          exact ⟨hf1, hk1⟩
        obtain ⟨rfl, rfl⟩ := hfk
        have hsrc_eq : ({ source with incarnation := { source.incarnation with
            keep_alive_owed := source.incarnation.keep_alive_owed,
            send := { source.incarnation.send with fin := source.incarnation.send.fin } } } :
            conn.Conn B E) = source := by
          cases source; simp
        have hsrc_ag : ∀ a, ({ source with incarnation := { source.incarnation with
            keep_alive_owed := source.incarnation.keep_alive_owed, agreed := a,
            send := { source.incarnation.send with fin := source.incarnation.send.fin } } } :
            conn.Conn B E) = { source with incarnation := { source.incarnation with agreed := a } } := by
          intro a; cases source; simp
        rw [hsrc_eq] at hnw
        split at hnw
        · obtain ⟨o, ho, hnw⟩ := bind_ok_inv hnw
          have := son o hnw; subst this
          exact (hack_text0 _ ho).elim
        · simp only [lift, bind_ok] at hnw
          split at hnw
          · have hfin := hfinish_cold_or_fast true (by simp only [↓reduceIte]; exact hnw)
            exact ⟨hfin.1, by omega⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, hsrc_ag] at hnw
            have hfin := hfinish_cold_or_fast false (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hnw)
            exact ⟨hfin.1, by omega⟩
      · simp only [lift, bind_ok] at hnw
        split at hnw
        · have hfin := hfinish_cold_or_fast true (by simp only [↓reduceIte]; exact hnw)
          exact ⟨hfin.1, by omega⟩
        · have hfin := hfinish_cold_or_fast false (by
            simp only [Bool.false_eq_true, ↓reduceIte]; exact hnw)
          exact ⟨hfin.1, by omega⟩
    unfold output.Conn.plan_open at hopn
    split at hopn
    · obtain ⟨_, -, hopn⟩ := bind_ok_inv hopn
      obtain ⟨o, ho, hopn⟩ := bind_ok_inv hopn
      exact (hsyn_text0 source _ (son o hopn ▸ ho)).elim
    · obtain ⟨⟨r, _⟩, hr, hopn⟩ := bind_ok_inv hopn
      have hr_eq : r = source.incarnation.resend := by
        cases hrc : source.incarnation.resend <;> rw [hrc] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
      subst hr_eq
      have hce : { source with incarnation := { source.incarnation with resend := source.incarnation.resend } } = source := rfl
      simp only [uncurry_apply_pair, hce] at hopn
      split at hopn
      · obtain ⟨hseq, htu⟩ := hnew_case hopn
        rw [hseq]
        have hdiff_le : source.incarnation.send.next.val - source.incarnation.send.una.val ≤
            source.send_buffer.len.val := by omega
        omega
      · unfold output.Conn.plan_owed at hopn
        obtain ⟨o, ho, hopn⟩ := bind_ok_inv hopn
        cases o with
        | none =>
          obtain ⟨hseq, htu⟩ := hnew_case hopn
          rw [hseq]
          have hdiff_le : source.incarnation.send.next.val - source.incarnation.send.una.val ≤
              source.send_buffer.len.val := by omega
          omega
        | some p =>
          obtain ⟨_, -, hopn⟩ := bind_ok_inv hopn
          split at hopn
          · obtain ⟨o1, ho1, hopn⟩ := bind_ok_inv hopn
            cases o1 with
            | none => cases ok_inj hopn
            | some a =>
              have e := ok_inj hopn; simp only [output.Planned.Segment.injEq] at e; subst e
              exact (hack_text0 _ ho1).elim
          · have e := ok_inj hopn; simp only [output.Planned.Segment.injEq] at e; subst e
            rw [TcpLayerSackEcn.plan_resend_rfc iR iM eR eM source] at ho
            cases hr2 : source.incarnation.resend
            · simp only [hr2] at ho
              exact plan_first_buf_bound iR iM eR eM source p hpos ho
            · simp only [hr2] at ho
              exact plan_first_buf_bound iR iM eR eM source p hpos ho
            · simp only [hr2] at ho
              exact plan_lost_buf_bound iR iM eR eM source p hpos ho
  unfold output.Conn.plan at hp
  cases hst : source.incarnation.state <;> simp only [hst] at hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp; exact (hack_text0 _ (son o hp ▸ ho)).elim
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp; exact (hack_text0 _ (son o hp ▸ ho)).elim
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact (hsyn_text0 _ _ (son o hp ▸ ho)).elim
  · unfold output.Conn.plan_syn_received at hp
    split at hp
    · obtain ⟨_, -, hp⟩ := bind_ok_inv hp
      obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
      exact (hsyn_text0 _ _ (son o hp ▸ ho)).elim
    · obtain ⟨⟨_, _⟩, _, hp⟩ := bind_ok_inv hp
      simp only [uncurry_apply_pair] at hp
      split at hp
      · split at hp
        · obtain ⟨_, -, hp⟩ := bind_ok_inv hp
          have e := ok_inj hp; simp only [output.Planned.Segment.injEq] at e; subst e
          simp at hpos
        · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp; exact (hack_text0 _ (son o hp ▸ ho)).elim
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp; exact (hack_text0 _ (son o hp ▸ ho)).elim
  · exact hopen_case (by simp [hst]) hp
  · exact hopen_case (by simp [hst]) hp
  · exact hopen_case (by simp [hst]) hp
  · exact hopen_case (by simp [hst]) hp
  · exact hopen_case (by simp [hst]) hp
  · exact hopen_case (by simp [hst]) hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp; exact (hack_text0 _ (son o hp ▸ ho)).elim

end Section4B_UnsentRel

end TcpLayerTopTimersRowUnsent

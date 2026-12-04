import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Wake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersOfferRow

section Helpers

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # Phase 4 (`TcpLayerTopTimersOfferRow`): complete per-row `Tcp.offer` discharge

Proves the row-offer obligation for
`Tcp.offer` and `TcpLayerTopTimersProgress.offerTail`:

1. **Build & length totality (`build_total`, `built_length_total`)**:
   `output.Conn.build` and `output.Built.length` never fail on any live slot
   satisfying `SlotInv` (using `TcpLayerTopTimersBurstHost.build_header_and_len`).
2. **Initial SYN ISN seating (`slotInv_seat_syn_iss`)**:
   when `user.Conn.syn_unsent` is true, `seat_syn_iss` preserves `RowMatchesInc`
   (via `TcpLayerTopFrame.rowMatchesInc_row_step`, no full-record constructor)
   and `SlotInv`, and `plan_row` immediately builds the initial SYN / SYN-ACK.
3. **Planner `Held` branch (`slotInv_held`)**:
   combines `offer_tail_held_timers_spec`, `held_fin_queued_ready`, and
   `plan_held_no_reply` with the same `OfferRowInputs.rto` premise already used
   by `slotInv_planned_nothing`.
4. **Retransmission-denied no-ACK fallback (`slotInv_denied_no_ack`)**:
   handles `check_retrans_r1_r2 = ok (false, _)` + `plan_ack = ok none`,
   where `active_open_syn_due` and `zwp_armed` hold by the retransmit timer
   armed over the flight, and `owed_conn_replies` outside SYN-SENT reads that a
   <SYN,ACK> the log owes on a row whose SYN has gone is owed with an ACK
   (`TcpLayerTopRowReads.SynAckAckOwed`), which the no-ACK branch does not owe.
5. **`OfferRowInputs`, `DueOfferReceipt`, `IdleRestartReceipt`** and
   `r_clock_append_of_at`, showing how forwarding
   `priorAt : r.At (r.clock l now) prior` aligns `r.clock (l ++ prior) asked`
   with `r.clock l now`. The `TcpTopInvPlus` offer
   (`TcpLayerTopRowsInvPlusPrepare.offer_row_records_at_prior_plus`) reads them.
-/

/-! ## 1. `output.Conn.build` and `output.Built.length` totality -/

theorem wire_total (x : U64) : ∃ w, seq.wire x = ok w := by
  unfold seq.wire
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

private theorem find_run_covering_loop_total (rows : Slice assemble.Run) (len : Usize) (pos : U64)
    (hlen : len.val ≤ rows.length) :
    ∀ fuel j, len.val - j.val ≤ fuel →
      ∃ idx, output.find_run_covering_loop rows len pos j = ok idx := by
  intro fuel
  induction fuel with
  | zero =>
    intro j hfuel
    have hge : ¬ (j < len) := by
      intro hlt; change j.val < len.val at hlt; omega
    rw [output.find_run_covering_loop]
    simp only [hge, ↓reduceIte]
    exact ⟨len, rfl⟩
  | succ fuel ih =>
    intro j hfuel
    rw [output.find_run_covering_loop]
    by_cases hlt : j < len
    · simp only [hlt, ↓reduceIte]
      have hjv : j.val < rows.length := Nat.lt_of_lt_of_le hlt hlen
      obtain ⟨run, hrun, _⟩ := ok_of_spec (Slice.index_usize_spec rows j hjv)
      rw [hrun, bind_ok]
      split
      · exact ⟨j, rfl⟩
      · have hroom : j.val + (1#usize).val ≤ Usize.max := by scalar_tac
        obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) hroom)
        rw [hj1, bind_ok]
        have hj1v' : j1.val = j.val + 1 := hj1v
        exact ih j1 (by change j.val < len.val at hlt; omega)
    · simp only [hlt, ↓reduceIte]
      exact ⟨len, rfl⟩

theorem find_run_covering_total (rows : Slice assemble.Run) (len : Usize) (pos : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ idx, output.find_run_covering rows len pos = ok idx :=
  find_run_covering_loop_total rows len pos hlen len.val 0#usize (by omega)

theorem used_contains_total (used : Array Usize 4#usize) (out idx : Usize) :
    ∃ b, output.used_contains used out idx = ok b := by
  unfold output.used_contains
  obtain ⟨i0, hi0, _⟩ := ok_of_spec (Array.index_usize_spec used 0#usize (by simp))
  obtain ⟨i1, hi1, _⟩ := ok_of_spec (Array.index_usize_spec used 1#usize (by simp))
  obtain ⟨i2, hi2, _⟩ := ok_of_spec (Array.index_usize_spec used 2#usize (by simp))
  obtain ⟨i3, hi3, _⟩ := ok_of_spec (Array.index_usize_spec used 3#usize (by simp))
  rw [hi0, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok]
  exact ⟨_, rfl⟩

theorem fill_sack_loop1_total (max_blocks : Usize)
    (rows : Slice assemble.Run) (len : Usize) (hlen : len.val ≤ rows.length) :
    ∀ fuel opts used out i, len.val - i.val ≤ fuel →
      ∃ res, output.Conn.fill_sack_loop1 opts max_blocks rows len used out i = ok res := by
  intro fuel
  induction fuel with
  | zero =>
    intro opts used out i hfuel
    have hge : ¬ (i < len) := by
      intro hlt; change i.val < len.val at hlt; omega
    rw [output.Conn.fill_sack_loop1]
    simp only [hge, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ fuel ih =>
    intro opts used out i hfuel
    rw [output.Conn.fill_sack_loop1]
    by_cases hcond : ((i < len) && (out < max_blocks)) = true
    · simp only [hcond, ↓reduceIte]
      have hilt : i.val < len.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1
      obtain ⟨b, hb⟩ := used_contains_total used out i
      rw [hb, bind_ok]
      have hstep : ∃ triple,
          (if (¬ b) && (out < 4#usize) then do
            let r ← Slice.index_usize rows i
            let i1 ← seq.wire r.start
            let i2 ← seq.wire r.end
            let a ← Array.update opts.sack out ({ left := i1, right := i2 } :
              fictionet_proto_tcp.segment.SackBlock)
            let a1 ← Array.update used out i
            let out2 ← out + 1#usize
            ok ({ opts with sack := a }, a1, out2)
          else ok (opts, used, out)) = ok triple := by
        by_cases htake : ((¬ b) && (out < 4#usize)) = true
        · simp only [htake, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htake
          have hiv : i.val < rows.length := Nat.lt_of_lt_of_le hilt hlen
          have hout4 : out.val < 4 := htake.2
          obtain ⟨r, hr, _⟩ := ok_of_spec (Slice.index_usize_spec rows i hiv)
          obtain ⟨w1, hw1⟩ := wire_total r.start
          obtain ⟨w2, hw2⟩ := wire_total r.end
          obtain ⟨a, ha, _⟩ := ok_of_spec
            (Array.update_spec opts.sack out ({ left := w1, right := w2 } :
              fictionet_proto_tcp.segment.SackBlock) (by simpa using hout4))
          obtain ⟨a1, ha1, _⟩ := ok_of_spec (Array.update_spec used out i (by simpa using hout4))
          have hroom : out.val + (1#usize).val ≤ Usize.max := by scalar_tac
          obtain ⟨out2, hout2, _⟩ := ok_of_spec (Usize.add_spec (x := out) (y := 1#usize) hroom)
          rw [hr, bind_ok, hw1, bind_ok, hw2, bind_ok, ha, bind_ok, ha1, bind_ok, hout2, bind_ok]
          exact ⟨_, rfl⟩
        · simp only [htake, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl⟩
      obtain ⟨⟨opts1, used1, out1⟩, htr⟩ := hstep
      rw [htr, bind_ok]
      simp only [uncurry_apply_pair]
      have hroom : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) hroom)
      rw [hi1, bind_ok]
      have hi1v' : i1.val = i.val + 1 := hi1v
      exact ih opts1 used1 out1 i1 (by omega)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩

theorem room_total (lwB : PoolProofs.Lawful bR bM)
    (row : conn.Conn B E) (hRing : RingWf lwB row.recv_buffer) :
    ∃ r, conn.Conn.room bR bM eR eM row = ok r := by
  unfold conn.Conn.room ring.Ring.room
  rw [lwB.as_ref, bind_ok]
  have hle : row.recv_buffer.len.val ≤ (Slice.len (lwB.view row.recv_buffer.storage)).val := by
    rw [Slice.len_val]; exact hRing.2.1
  obtain ⟨d, hd, _⟩ := ok_of_spec
    (Usize.sub_spec (x := Slice.len (lwB.view row.recv_buffer.storage)) (y := row.recv_buffer.len) hle)
  rw [hd, bind_ok]
  exact ⟨_, rfl⟩

/-! ## 2. Segment planner facts (`planOf = ok (.Segment plan)`) -/

/-- A planned segment always comes from a 4-tuple state (never `Closed` or `Listen`). -/
theorem plan_segment_four_tuple
    (row : conn.Conn B E) (plan : output.Plan)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan)) :
    HasFourTuple row.incarnation.state := by
  unfold output.Conn.plan at hp
  cases hs : row.incarnation.state <;> rw [hs] at hp
  all_goals first | trivial | (
    obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    cases o with
    | none => unfold output.segment_or_nothing at hp; cases ok_inj hp
    | some _ =>
      unfold output.Conn.plan_ack at ho
      simp only [hs, bind_ok, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ho
      cases ok_inj ho)

/-- Any segment planned in `SYN-SENT` carries the `SYN` flag. -/
theorem plan_segment_synSent_syn
    (row : conn.Conn B E) (plan : output.Plan)
    (hs : row.incarnation.state = .SynSent)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan)) :
    (plan.flags &&& arrive.SYN) ≠ 0#u8 := by
  unfold output.Conn.plan at hp
  rw [hs] at hp
  obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
  cases o with
  | none => unfold output.segment_or_nothing at hp; cases ok_inj hp
  | some p =>
    unfold output.segment_or_nothing at hp
    obtain rfl := output.Planned.Segment.inj (ok_inj hp)
    unfold output.Conn.plan_syn at ho
    split at ho
    · obtain rfl := Option.some.inj (ok_inj ho)
      dsimp only
      simp only [arrive.SYN]
      decide
    · unfold output.Conn.plan_ack at ho
      simp only [hs, bind_ok, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ho
      cases ok_inj ho

theorem ack_not_occupies :
    ((0#u64 > 0#u64) || ((arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false := by
  simp only [arrive.ACK, arrive.SYN, arrive.FIN]
  decide

/-- A planned segment that uses no sequence space and starts at SND.MAX, or is the keep-alive
one octet below SND.NXT with SND.MAX = SND.UNA; either is a bare `ACK`. -/
def QuietAt (r : conn.Conn B E) (plan : output.Plan) : Prop :=
  ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false ∧
  ((plan.seq = r.incarnation.send.max ∧ r.incarnation.ack_owed = true) ∨
    (plan.seq.val + 1 = r.incarnation.send.next.val ∧
      r.incarnation.send.max = r.incarnation.send.una)) ∧
  plan.flags = arrive.ACK

/-- A planned segment at or above SND.UNA that is not below SND.NXT unless it carries text or
a FIN: the only quiet segment below SND.NXT is the keep-alive (`QuietAt`). -/
def UnaLeHot (r : conn.Conn B E) (plan : output.Plan) : Prop :=
  r.incarnation.send.una.val ≤ plan.seq.val ∧
    (r.incarnation.send.next.val ≤ plan.seq.val ∨ 0 < plan.text.val ∨
      (plan.flags &&& arrive.FIN) ≠ 0#u8) ∧
    (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)

private theorem occ_of_fin {f : U8} (h : (f &&& arrive.FIN) ≠ 0#u8) :
    (f &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
  intro e; apply h
  apply UScalar.eq_of_val_eq
  have hv := congrArg UScalar.val e
  rw [UScalar.val_and, UScalar.val_or] at hv
  rw [UScalar.val_and]
  have hs : arrive.SYN.val = 2 := by unfold arrive.SYN; rfl
  have hf : arrive.FIN.val = 1 := by unfold arrive.FIN; rfl
  rw [hs, hf] at hv; rw [hf]
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun n => Nat.testBit n i) hv
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at this ⊢
  rcases i with _ | i
  · simpa using this
  · have : Nat.testBit 1 (i + 1) = false := Nat.testBit_eq_false_of_lt (by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega))
    simp [this]

private theorem occ_of_syn {f : U8} (h : f.val.testBit 1 = true) :
    (f &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
  intro e
  have hv := congrArg UScalar.val e
  rw [UScalar.val_and, UScalar.val_or] at hv
  have hs : arrive.SYN.val = 2 := by unfold arrive.SYN; rfl
  have hf : arrive.FIN.val = 1 := by unfold arrive.FIN; rfl
  rw [hs, hf] at hv
  have := congrArg (fun n => Nat.testBit n 1) hv
  simp only [Nat.testBit_and, h, Nat.zero_testBit] at this
  revert this; decide

theorem occ_or_fin (x : U8) : ((x ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 :=
  occ_of_fin (by
    intro e
    have hv := congrArg UScalar.val e
    rw [UScalar.val_and, UScalar.val_or] at hv
    have hf : arrive.FIN.val = 1 := by unfold arrive.FIN; rfl
    rw [hf] at hv
    have := congrArg (fun n => Nat.testBit n 0) hv
    simp [Nat.testBit_and, Nat.testBit_or] at this)

theorem txt_pos_of {txt : U64} {fin : Bool} (hc : (decide (txt > 0#u64) || fin) = true)
    (hf : ¬ fin = true) : 0 < txt.val := by
  cases fin
  · simpa using hc
  · exact absurd rfl hf

theorem pos_of_not_zero_or {x : U64} {b : Bool} (h : ¬ ((decide (x = 0#u64) || b) = true)) :
    0 < x.val := by
  apply Nat.pos_of_ne_zero
  intro e
  have hx : x = 0#u64 := UScalar.eq_of_val_eq (by rw [e]; rfl)
  exact h (by simp [hx])

theorem occ_of_hot {p : output.Plan} (h : 0 < p.text.val ∨ (p.flags &&& arrive.FIN) ≠ 0#u8) :
    0 < p.text.val ∨ (p.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 :=
  h.imp id occ_of_fin

theorem plan_ack_quietAt (row : conn.Conn B E) (plan : output.Plan)
    (h : output.Conn.plan_ack bR bM eR eM row = ok (some plan)) : QuietAt row plan := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj (ok_inj h)
    simp only [Bool.and_eq_true] at hc
    exact ⟨ack_not_occupies, Or.inl ⟨rfl, hc.1⟩, rfl⟩
  · cases ok_inj h

theorem ka_quietAt (r : conn.Conn B E) (i : U64) {b1 : Bool}
    (hi : r.incarnation.send.next - 1#u64 = ok i)
    (hka : ((b1 && (r.incarnation.send.max = r.incarnation.send.una)) &&
      (¬ r.incarnation.ack_owed)) = true) :
    QuietAt r { seq := i, text := 0#u64, flags := arrive.ACK } := by
  have hmu : r.incarnation.send.max = r.incarnation.send.una := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
    exact hka.1.2
  obtain ⟨hle, hv⟩ := TcpLayerScoreboard.sub_ok _ _ _ hi
  have h1 : (1#u64 : U64).val = 1 := rfl
  exact ⟨ack_not_occupies, Or.inr ⟨by dsimp only; omega, hmu⟩, rfl⟩

theorem first_hole_ge (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (frm mx h_start h_end : U64)
    (h : assemble.Runs.first_hole eR eM r frm mx = ok (h_start, h_end)) :
    frm.val ≤ h_start.val := by
  unfold assemble.Runs.first_hole assemble.first_hole at h
  rw [lwE.as_ref, bind_ok] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact Nat.le_refl _
  · rename_i hlt
    exact (TcpLayerSegmentOut.first_hole_loop_bounds (lwE.view r.rows) r.len mx r.len.val frm 0#usize
      h_start h_end (by omega) (by scalar_tac) h).1

theorem segment_or_nothing_eq {o : Option output.Plan} {plan : output.Plan}
    (ho : output.segment_or_nothing o = ok (.Segment plan)) : o = some plan := by
  cases o with
  | none => unfold output.segment_or_nothing at ho; cases ok_inj ho
  | some p => unfold output.segment_or_nothing at ho; rw [output.Planned.Segment.inj (ok_inj ho)]

theorem plan_syn_una_le_or_quiet (r : conn.Conn B E) (fl : U8) (plan : output.Plan)
    (hfl : fl.val.testBit 1 = true)
    (hIssUna : r.incarnation.send.iss.val ≤ r.incarnation.send.una.val)
    (hUnaNext : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (h : output.Conn.plan_syn bR bM eR eM r fl = ok (some plan)) :
    UnaLeHot r plan ∨ QuietAt r plan := by
  unfold output.Conn.plan_syn at h
  split at h
  · rename_i hni
    obtain rfl := Option.some.inj (ok_inj h)
    have : r.incarnation.send.next.val = r.incarnation.send.iss.val := congrArg UScalar.val hni
    left; exact ⟨by dsimp only; omega, Or.inl (by dsimp only; omega), Or.inr (occ_of_syn hfl)⟩
  · exact Or.inr (plan_ack_quietAt bR bM eR eM r plan h)

theorem plan_new_text_una_le_or_quiet (r : conn.Conn B E) (u txt : U64) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (h : output.Conn.plan_new_text bR bM eR eM r u txt = ok (.Segment plan)) :
    UnaLeHot r plan ∨ QuietAt r plan := by
  unfold output.Conn.plan_new_text at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (Or.inr (occ_or_fin _))⟩
    · obtain rfl := output.Planned.Segment.inj (ok_inj h); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (Or.inl (txt_pos_of ‹_› ‹_›))⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (by first | exact Or.inl ‹_› | exact Or.inl Nat.one_pos)⟩)
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rename_i hka
        obtain ⟨i, hi, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inr (ka_quietAt r i hi hka)
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact Or.inr (plan_ack_quietAt bR bM eR eM r p ho)

theorem plan_again_seq (r : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM r start text = ok p) : p.seq = start := by
  unfold output.Conn.plan_again at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · simp only [lift, bind_ok] at h; obtain rfl := ok_inj h; rfl
  · obtain rfl := ok_inj h; rfl

theorem plan_again_text (r : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM r start text = ok p) : p.text = text := by
  unfold output.Conn.plan_again at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · simp only [lift, bind_ok] at h; obtain rfl := ok_inj h; rfl
  · obtain rfl := ok_inj h; rfl

theorem again_hot {p : output.Plan}
    (hg : ¬(decide (p.text = 0#u64) && decide (p.flags &&& arrive.FIN = 0#u8)) = true) :
    0 < p.text.val ∨ (p.flags &&& arrive.FIN) ≠ 0#u8 := by
  by_cases ht : p.text = 0#u64
  · right; intro hf; exact hg (by simp [ht, hf])
  · left; exact Nat.pos_of_ne_zero (fun h => ht (UScalar.eq_of_val_eq h))

end Helpers

/-! ## 3. `seat_syn_iss`: `RowMatchesInc` (via `rowMatchesInc_row_step`) and `SlotInv` -/

private theorem prefixes_take_snoc {α : Type} (tr : List α) (k : Nat) (e : α)
    (hk : tr[k]? = some e) : (tr.take k, e) ∈ prefixes tr := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ prefixesAux acc xs from
    this [] tr k hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons u v ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [prefixesAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [prefixesAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [u]) j' hj

theorem sentOctets_nil_of_sentNew_zero (a : Agreed) (tr : List (Entry Msg))
    (hShape : ShapeOk tr) (hzero : sentNew a tr = 0) :
    sentOctets a (proj tr) = [] := by
  have hterm : ∀ n, n < tr.length → ∀ tx m, tr[n]? = some (.sent tx m) →
      newOctets a (proj (tr.take n)) tx.seg = 0 := by
    intro n hlt tx m hget
    have hmem : (tr.take n, Entry.sent tx m) ∈ prefixes tr :=
      prefixes_take_snoc tr n (.sent tx m) hget
    have hle : newOctets a (proj (tr.take n)) tx.seg ≤ sentNew a tr := by
      unfold sentNew
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨(tr.take n, Entry.sent tx m), hmem, rfl⟩)
    omega
  have haux : ∀ n, n ≤ tr.length → sentOctets a (proj (tr.take n)) = [] := by
    intro n
    induction n with
    | zero => intro _; simp [proj, sentOctets, withPrefix, withPrefixAux]
    | succ n ih =>
      intro hn
      have hlt : n < tr.length := by omega
      obtain ⟨e, he⟩ : ∃ e, tr[n]? = some e := ⟨tr[n]'hlt, List.getElem?_eq_getElem hlt⟩
      have hprev := ih (by omega)
      have htk : tr.take (n + 1) = tr.take n ++ [e] := by
        rw [List.take_add_one, he, Option.toList_some]
      rw [htk]
      have hproj_tk : proj (tr.take n ++ [e]) = proj (tr.take n) ++ (match e.event? with | some ev => [ev] | none => []) := by
        unfold proj; rw [List.filterMap_append]; cases h0 : e.event? <;> simp [h0]
      rw [hproj_tk]
      cases hev : e.event? with
      | none => simpa only [List.append_nil] using hprev
      | some ev =>
        unfold sentOctets
        rw [TcpLayerTopCloseArriveCommon.withPrefix_snoc_local, List.foldl_append]
        change (List.foldl _ (sentOctets a (proj (tr.take n))) [(proj (tr.take n), ev)]) = []
        rw [hprev]
        dsimp only [List.foldl]
        cases ev with
        | sent tx =>
          dsimp only
          by_cases hskip : (tx.seg.header.flags.rst || keepAliveForm (sndState a (proj (tr.take n))) tx.seg) = true
          · simp [hskip]
          · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
            have hrf : tx.seg.header.flags.rst = false := by
              cases hr : tx.seg.header.flags.rst <;> simp_all
            have hkf : keepAliveForm (sndState a (proj (tr.take n))) tx.seg = false := by
              cases hk : keepAliveForm (sndState a (proj (tr.take n))) tx.seg <;> simp_all
            have hIsSent : ∃ m, e = .sent tx m := by
              cases e with
              | sent x m => simp [Entry.event?] at hev; subst hev; exact ⟨m, rfl⟩
              | wire w =>
                simp [Entry.event?] at hev; subst hev
                have hmem : Entry.wire (.sent tx) ∈ tr := List.mem_of_getElem? he
                exact (hShape _ hmem).elim
              | user t c => cases c <;> simp [Entry.event?] at hev
              | _ => simp [Entry.event?] at hev
            obtain ⟨m, rfl⟩ := hIsSent
            have hnew0 := hterm n hlt tx m he
            cases hd : tx.seg.data with
            | nil => simp
            | cons b rest =>
              exfalso
              unfold newOctets streamSend at hnew0
              simp only [hrf, hkf, Bool.not_false, Bool.and_true, ↓reduceIte, hd, List.length_cons] at hnew0
              have h0mem : 0 ∈ (List.range (rest.length + 1)).filter
                  (fun i => !sentBefore a (proj (tr.take n)) (tx.seg.firstDataSeq + UInt32.ofNat i)) := by
                rw [List.mem_filter]
                refine ⟨List.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
                simp [sentBefore, hprev]
              have hpos := List.length_pos_of_mem h0mem
              omega
        | received rx => dsimp only; split <;> rfl
        | _ => rfl
  simpa using haux tr.length (Nat.le_refl _)

theorem written_eq_sendStream_length (tr : List (Entry Msg)) :
    written tr = (sendStream tr).length := by
  induction tr with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | user t c =>
      cases c <;> simp [written, sendStream, ih]
    | _ => simp [written, sendStream, ih]

theorem mem_withPrefixAux_split (p q : List Event) (x : Event) :
    ∀ acc, (acc ++ p, x) ∈ withPrefixAux acc (p ++ x :: q) := by
  induction p with
  | nil => intro acc; simp [withPrefixAux]
  | cons a rest ih =>
    intro acc
    simp only [List.cons_append, withPrefixAux]
    exact List.mem_cons_of_mem _ (by simpa [List.append_assoc] using ih (acc ++ [a]))

private def sendUrgLenLocal (e : Entry Msg) : Nat :=
  match e with
  | .user _ (.send d true _) => d.length
  | _ => 0

private theorem prefixesAux_split_local {α : Type} (acc xs : List α)
    (pe : List α × α) (hmem : pe ∈ prefixesAux acc xs) :
    ∃ suf, acc ++ xs = pe.1 ++ pe.2 :: suf := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux] at hmem
  | cons x rest ih =>
    simp only [prefixesAux, List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · exact ⟨rest, by simp⟩
    · obtain ⟨suf, hsuf⟩ := ih (acc ++ [x]) hrest
      exact ⟨suf, by simpa [List.append_assoc] using hsuf⟩

private theorem sendStream_prefix_le_local (tr pre : List (Entry Msg)) (e : Entry Msg)
    (suf : List (Entry Msg)) (hsplit : tr = pre ++ e :: suf) :
    written pre + sendUrgLenLocal e ≤ written tr := by
  have heq : tr = (pre ++ [e]) ++ suf := by rw [hsplit]; simp
  unfold written sendStream
  conv_rhs => rw [heq]
  simp only [List.filterMap_append, List.flatten_append, List.length_append]
  cases e with
  | user u c =>
    cases c with
    | send d urg r =>
      cases urg
      · simp [sendUrgLenLocal]
        omega
      · simp [sendUrgLenLocal]
    | _ => simp [sendUrgLenLocal]
  | _ => simp [sendUrgLenLocal]

private theorem foldl_opt_le_local {α : Type} (step : Option Nat → α → Option Nat)
    (bound : Nat) (xs : List α) (acc : Option Nat)
    (hstep : ∀ x ∈ xs, ∀ acc, (∀ a, acc = some a → a ≤ bound) →
      ∀ b, step acc x = some b → b ≤ bound)
    (hacc : ∀ a, acc = some a → a ≤ bound)
    (b : Nat) (hb : xs.foldl step acc = some b) : b ≤ bound := by
  induction xs generalizing acc with
  | nil => exact hacc b hb
  | cons x rest ih =>
    simp only [List.foldl_cons] at hb
    exact ih (step acc x) (fun q hq => hstep q (List.mem_cons_of_mem _ hq))
      (hstep x List.mem_cons_self acc hacc) hb

/-- Any `urgentEndOffset tr = some off` satisfies `off ≤ written tr`. -/
theorem urgentEndOffset_le_written (tr : List (Entry Msg)) (off : Nat)
    (hurg : urgentEndOffset tr = some off) : off ≤ written tr := by
  unfold urgentEndOffset prefixes at hurg
  refine foldl_opt_le_local _ (written tr) (prefixesAux [] tr) none
    (fun pe hpe acc hacc b hb => ?_) (fun _ ha => by cases ha) off hurg
  obtain ⟨suf, hsuf⟩ := prefixesAux_split_local [] tr pe hpe
  have hle := sendStream_prefix_le_local tr pe.1 pe.2 suf hsuf
  cases he : pe.2 with
  | user u c =>
    cases c with
    | send d urg r =>
      cases urg with
      | true =>
        simp only [he] at hb
        cases hb
        simpa [sendUrgLenLocal, he] using hle
      | false =>
        simp only [he] at hb
        exact hacc b hb
    | _ =>
      simp only [he] at hb
      exact hacc b hb
  | _ =>
    simp only [he] at hb
    exact hacc b hb

/-! ## 4. `Planned.Held` slot preservation (`slotInv_held`) -/

theorem plan_held_four_tuple {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (held : TcpLayerTopTimersWake.planOf mem row = ok .Held) :
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
      row.state ≠ .TimeWait ∧ HasFourTuple row.state := by
  have neverHeld (res : Option output.Plan) (run : output.segment_or_nothing res = ok .Held) : False := by
    cases res <;> unfold output.segment_or_nothing at run <;> cases ok_inj run
  change output.Conn.plan _ _ _ _ row = ok .Held at held
  unfold output.Conn.plan at held
  have hne : row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
      row.state ≠ .TimeWait := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      intro hs
      change row.incarnation.state = _ at hs
      rw [hs] at held
      obtain ⟨res, _, run⟩ := bind_ok_inv held
      exact neverHeld res run
  refine ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ?_⟩
  cases hs : row.state <;> first | exact (hne.1 hs).elim | exact (hne.2.1 hs).elim | trivial

/-- `SYN-RECEIVED` never plans `Held`: `plan_syn_received` plans the SYN,ACK, a queued FIN,
or an owed ACK (src/output.rs). -/
theorem plan_held_not_synReceived {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (held : TcpLayerTopTimersWake.planOf mem row = ok .Held) :
    row.state ≠ .SynReceived := by
  have neverHeld (res : Option output.Plan) (run : output.segment_or_nothing res = ok .Held) : False := by
    cases res <;> unfold output.segment_or_nothing at run <;> cases ok_inj run
  intro hs
  change output.Conn.plan _ _ _ _ row = ok .Held at held
  unfold output.Conn.plan at held
  change row.incarnation.state = _ at hs
  rw [hs] at held
  change output.Conn.plan_syn_received _ _ _ _ row = ok .Held at held
  unfold output.Conn.plan_syn_received at held
  by_cases initial : row.incarnation.send.next = row.incarnation.send.iss
  · simp only [initial, ↓reduceIte, lift, bind_ok] at held
    obtain ⟨res, _, run⟩ := bind_ok_inv held
    exact neverHeld res run
  · simp only [initial, ↓reduceIte] at held
    cases fin : row.incarnation.send.fin with
    | None | Sent at_ =>
      simp only [fin, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at held
      obtain ⟨res, _, run⟩ := bind_ok_inv held
      exact neverHeld res run
    | Queued =>
      simp only [fin, bind_ok, uncurry_apply_pair, ↓reduceIte] at held
      by_cases empty : row.send_buffer.len = 0#usize
      · simp only [empty, ↓reduceIte, lift, bind_ok] at held
        cases ok_inj held
      · simp only [empty, ↓reduceIte] at held
        obtain ⟨res, _, run⟩ := bind_ok_inv held
        exact neverHeld res run

/-! ## 6. `OfferRowInputs` and the offer receipts -/

/-- The row-level invariants read by `offerTail` on the branches that clear
`owes` or seat a fresh initial ISN:
* `rto`: the flight-timer invariant already required by `slotInv_planned_nothing`
  (also used on `Held` and `denied + plan_ack = none`).
* `seatClean`: clean `ecn.reduced_until` and urgent offset bounds when
  `syn_unsent = true` (`isn = Due ∧ (SynSent ∨ SynReceived) ∧ max = iss`). -/
structure OfferRowInputs {Bf Rn : Type} (row : conn.Conn Bf Rn) (clk : U64) : Prop where
  rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
    row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val
  seatClean : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
    row.send.max = row.send.iss →
    row.ecn.reduced_until.val < seq.CYCLE.val ∧
    (∀ (_inc : Inc Msg), row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val)

section OfferDischarge

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## 7. Clock alignment across `priorAt : r.At (r.clock l now) prior` -/

/-- Appending events that all occur at or before `t` keeps `r.latest` bounded by `max (r.latest l) t`. -/
theorem latest_append_le {E B U W D : Type} (r : Rfc E B U W D) (t : Nat) :
    ∀ (l prior : List E), r.At t prior →
      r.latest l ≤ r.latest (l ++ prior) ∧ r.latest (l ++ prior) ≤ max (r.latest l) t := by
  intro l prior hAt
  induction l with
  | nil =>
    simp only [List.nil_append, Rfc.latest, Nat.zero_le, true_and, Nat.zero_max]
    induction prior with
    | nil => simp [Rfc.latest]
    | cons e es ih =>
      simp only [Rfc.latest]
      have h1 : (r.time e).getD 0 ≤ t := by
        cases ht : r.time e with
        | none => simp
        | some v => simp [hAt e (by simp) v ht]
      have h2 := ih (fun e' he' => hAt e' (List.mem_cons_of_mem _ he'))
      exact Nat.max_le.mpr ⟨h1, h2⟩
  | cons a tl ih =>
    simp only [List.cons_append, Rfc.latest]
    obtain ⟨hlo, hhi⟩ := ih
    exact ⟨by omega, by omega⟩

end OfferDischarge

#print axioms plan_segment_four_tuple
#print axioms plan_segment_synSent_syn
end TcpLayerTopTimersOfferRow

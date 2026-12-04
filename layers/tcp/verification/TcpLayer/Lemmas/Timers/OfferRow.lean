import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Burst.Host
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Frame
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow stepped effNow_val stepped_clock)
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt slotInv_of_invs)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersOfferRow

section Helpers

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## 1. `output.Conn.build` and `output.Built.length` totality -/

private theorem wire_total (x : U64) : ∃ w, seq.wire x = ok w := by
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

private theorem find_run_covering_total (rows : Slice assemble.Run) (len : Usize) (pos : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ idx, output.find_run_covering rows len pos = ok idx :=
  find_run_covering_loop_total rows len pos hlen len.val 0#usize (by omega)

private theorem used_contains_total (used : Array Usize 4#usize) (out idx : Usize) :
    ∃ b, output.used_contains used out idx = ok b := by
  unfold output.used_contains
  obtain ⟨i0, hi0, _⟩ := ok_of_spec (Array.index_usize_spec used 0#usize (by simp))
  obtain ⟨i1, hi1, _⟩ := ok_of_spec (Array.index_usize_spec used 1#usize (by simp))
  obtain ⟨i2, hi2, _⟩ := ok_of_spec (Array.index_usize_spec used 2#usize (by simp))
  obtain ⟨i3, hi3, _⟩ := ok_of_spec (Array.index_usize_spec used 3#usize (by simp))
  rw [hi0, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok]
  exact ⟨_, rfl⟩

private theorem fill_sack_loop0_total (a : Array U64 4#usize) (max_blocks : Usize)
    (rows : Slice assemble.Run) (len rlen : Usize) (hlen : len.val ≤ rows.length) :
    ∀ fuel opts used out r, 4 - r.val ≤ fuel →
      ∃ res, output.Conn.fill_sack_loop0 a opts max_blocks rows len used out r rlen = ok res := by
  intro fuel
  induction fuel with
  | zero =>
    intro opts used out r hfuel
    have hge : ¬ (r < 4#usize) := by
      intro hlt; change r.val < 4 at hlt; omega
    rw [output.Conn.fill_sack_loop0]
    simp only [hge, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ fuel ih =>
    intro opts used out r hfuel
    rw [output.Conn.fill_sack_loop0]
    by_cases hcond : (((r < rlen) && (r < 4#usize)) && (out < max_blocks)) = true
    · simp only [hcond, ↓reduceIte]
      have hr4 : r.val < 4 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1.2
      obtain ⟨pos, hpos, _⟩ := ok_of_spec (Array.index_usize_spec a r (by simpa using hr4))
      rw [hpos, bind_ok]
      obtain ⟨j, hj⟩ := find_run_covering_total rows len pos hlen
      rw [hj, bind_ok]
      obtain ⟨b, hb⟩ := used_contains_total used out j
      rw [hb, bind_ok]
      have hstep : ∃ triple,
          (if ((j < len) && (¬ b)) && (out < 4#usize) then do
            let run ← Slice.index_usize rows j
            let i ← seq.wire run.start
            let i1 ← seq.wire run.end
            let a1 ← Array.update opts.sack out ({ left := i, right := i1 } :
              fictionet_proto_tcp.segment.SackBlock)
            let a2 ← Array.update used out j
            let out2 ← out + 1#usize
            ok ({ opts with sack := a1 }, a2, out2)
          else ok (opts, used, out)) = ok triple := by
        by_cases htake : (((j < len) && (¬ b)) && (out < 4#usize)) = true
        · simp only [htake, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htake
          have hjv : j.val < rows.length := Nat.lt_of_lt_of_le htake.1.1 hlen
          have hout4 : out.val < 4 := htake.2
          obtain ⟨run, hrun, _⟩ := ok_of_spec (Slice.index_usize_spec rows j hjv)
          obtain ⟨w1, hw1⟩ := wire_total run.start
          obtain ⟨w2, hw2⟩ := wire_total run.end
          obtain ⟨a1, ha1, _⟩ := ok_of_spec
            (Array.update_spec opts.sack out ({ left := w1, right := w2 } :
              fictionet_proto_tcp.segment.SackBlock) (by simpa using hout4))
          obtain ⟨a2, ha2, _⟩ := ok_of_spec (Array.update_spec used out j (by simpa using hout4))
          have hroom : out.val + (1#usize).val ≤ Usize.max := by scalar_tac
          obtain ⟨out2, hout2, _⟩ := ok_of_spec (Usize.add_spec (x := out) (y := 1#usize) hroom)
          rw [hrun, bind_ok, hw1, bind_ok, hw2, bind_ok, ha1, bind_ok, ha2, bind_ok, hout2, bind_ok]
          exact ⟨_, rfl⟩
        · simp only [htake, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl⟩
      obtain ⟨⟨opts1, used1, out1⟩, htr⟩ := hstep
      rw [htr, bind_ok]
      simp only [uncurry_apply_pair]
      have hroom : r.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Usize.add_spec (x := r) (y := 1#usize) hroom)
      rw [hr1, bind_ok]
      have hr1v' : r1.val = r.val + 1 := hr1v
      exact ih opts1 used1 out1 r1 (by omega)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩

private theorem fill_sack_loop1_total (max_blocks : Usize)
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

private theorem fill_sack_total (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (opts : fictionet_proto_tcp.segment.Summary) (cap : Usize)
    (hEarly : row.early.len.val ≤ (lwE.view row.early.rows).length) :
    ∃ opts', output.Conn.fill_sack bR bM eR eM row opts cap = ok opts' := by
  unfold output.Conn.fill_sack
  by_cases h0 : cap = 0#usize
  · simp only [h0, ↓reduceIte]; exact ⟨opts, rfl⟩
  · simp only [h0, ↓reduceIte, lwE.as_ref, bind_ok]
    set rows := lwE.view row.early.rows
    have hfirst : ∃ first,
        (if row.incarnation.recv_cold.early_last < row.early.len
         then ok row.incarnation.recv_cold.early_last else ok 0#usize) = ok first := by
      split <;> exact ⟨_, rfl⟩
    obtain ⟨first, hfirst⟩ := hfirst
    rw [hfirst, bind_ok]
    have hinit : ∃ triple,
        (if first < row.early.len then do
          let r ← Slice.index_usize rows first
          let i ← seq.wire r.start
          let i1 ← seq.wire r.end
          let a ← Array.update opts.sack 0#usize ({ left := i, right := i1 } :
            fictionet_proto_tcp.segment.SackBlock)
          let a1 ← Array.update (Array.repeat 4#usize row.early.len) 0#usize first
          ok ({ opts with sack := a }, a1, 1#usize)
        else ok (opts, Array.repeat 4#usize row.early.len, 0#usize)) = ok triple := by
      by_cases hf : first < row.early.len
      · simp only [hf, ↓reduceIte]
        have hfv : first.val < rows.length := Nat.lt_of_lt_of_le hf hEarly
        obtain ⟨r, hr, _⟩ := ok_of_spec (Slice.index_usize_spec rows first hfv)
        obtain ⟨w1, hw1⟩ := wire_total r.start
        obtain ⟨w2, hw2⟩ := wire_total r.end
        obtain ⟨a, ha, _⟩ := ok_of_spec
          (Array.update_spec opts.sack 0#usize ({ left := w1, right := w2 } :
            fictionet_proto_tcp.segment.SackBlock) (by simp))
        obtain ⟨a1, ha1, _⟩ := ok_of_spec
          (Array.update_spec (Array.repeat 4#usize row.early.len) 0#usize first (by simp))
        rw [hr, bind_ok, hw1, bind_ok, hw2, bind_ok, ha, bind_ok, ha1, bind_ok]
        exact ⟨_, rfl⟩
      · simp only [hf, ↓reduceIte]; exact ⟨_, rfl⟩
    obtain ⟨⟨opts1, used1, out⟩, hinit⟩ := hinit
    rw [hinit, bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨⟨opts2, used2, out1⟩, hloop0⟩ :=
      fill_sack_loop0_total row.incarnation.recv_cold.sack_recent cap rows row.early.len
        row.incarnation.recv_cold.sack_recent_len hEarly 4 opts1 used1 out 0#usize (by omega)
    rw [hloop0, bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨⟨opts3, out2⟩, hloop1⟩ :=
      fill_sack_loop1_total cap rows row.early.len hEarly row.early.len.val opts2 used2 out1 0#usize (by omega)
    rw [hloop1, bind_ok]
    simp only [uncurry_apply_pair, lift, bind_ok]
    exact ⟨_, rfl⟩

private theorem options_total (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (flags : U8) (has_text : Bool)
    (hEarly : row.early.len.val ≤ (lwE.view row.early.rows).length) :
    ∃ opts, output.Conn.options bR bM eR eM row flags has_text = ok opts := by
  unfold output.Conn.options
  have habs : ∃ o, fictionet_proto_tcp.segment.Summary.absent = ok o := by
    unfold fictionet_proto_tcp.segment.Summary.absent; exact ⟨_, rfl⟩
  obtain ⟨opts0, hopts0⟩ := habs
  rw [hopts0, bind_ok]
  have hbody : ∀ (st : conn.Stamps) (has_ts : Bool),
      let r1 : conn.Conn B E :=
        { row with incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps := st } } }
      ∃ opts,
        (do
          let b ← conn.Conn.syn_timestamp_offer bR bM eR eM r1
          let opts1 ←
            if (has_ts || ((((flags &&& arrive.SYN) != 0#u8) && ((flags &&& arrive.ACK) = 0#u8)) && b)) = true
            then do
              let i2 ← conn.Conn.tx_tsval bR bM eR eM r1
              let i3 ←
                if ((flags &&& arrive.SYN) != 0#u8) && ((flags &&& arrive.ACK) = 0#u8)
                then ok 0#u32
                else ok row.incarnation.ts_recent
              ok { opts0 with timestamps := some { value := i2, echo := i3 } }
            else ok opts0
          if ((flags &&& arrive.SYN) != 0#u8) = true then do
            let scaled ←
              match row.incarnation.agreed.scaling with
              | conn.Scaling.Off => ok false
              | conn.Scaling.On => ok true
            let o ←
              if (((flags &&& arrive.SYN) != 0#u8) && ((flags &&& arrive.ACK) = 0#u8)) || scaled
              then ok (some row.incarnation.agreed.receive_shift)
              else ok opts1.window_scale
            let sack_on ←
              match row.incarnation.agreed.sack with
              | conn.Sack.Off => ok false
              | conn.Sack.On => ok true
            if (((flags &&& arrive.SYN) != 0#u8) && ((flags &&& arrive.ACK) = 0#u8)) || sack_on
            then
              ok { opts1 with mss := some (UScalar.cast .U16 row.incarnation.agreed.receive_mss), window_scale := o, sack_permitted := fictionet_proto_tcp.segment.Permitted.Yes }
            else
              ok { opts1 with mss := some (UScalar.cast .U16 row.incarnation.agreed.receive_mss), window_scale := o, sack_permitted := fictionet_proto_tcp.segment.Permitted.No }
          else
            if (((flags &&& arrive.ACK) != 0#u8) && (row.early.len > 0#usize)) = true then do
              let cap ← output.Conn.sack_blocks_cap bR bM eR eM r1 has_text
              if cap > 0#usize then output.Conn.fill_sack bR bM eR eM r1 opts1 cap
              else ok opts1
            else ok opts1) = ok opts := by
    intro st has_ts r1
    have htsOff : ∃ b, conn.Conn.syn_timestamp_offer bR bM eR eM r1 = ok b := by
      unfold conn.Conn.syn_timestamp_offer
      cases r1.incarnation.send_cold.active_ts_offer <;> exact ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := htsOff
    rw [hb, bind_ok]
    have hopts1 : ∃ o1,
        (if (has_ts || ((((flags &&& arrive.SYN) != 0#u8) && ((flags &&& arrive.ACK) = 0#u8)) && b)) = true
         then do
           let i2 ← conn.Conn.tx_tsval bR bM eR eM r1
           let i3 ← if ((flags &&& arrive.SYN) != 0#u8) && ((flags &&& arrive.ACK) = 0#u8)
             then ok 0#u32 else ok row.incarnation.ts_recent
           ok { opts0 with timestamps := some { value := i2, echo := i3 } }
         else ok opts0) = ok o1 := by
      split
      · unfold conn.Conn.tx_tsval
        obtain ⟨w, hw⟩ := wire_total r1.now
        rw [hw, bind_ok]
        split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨opts1, hopts1⟩ := hopts1
    rw [hopts1, bind_ok]
    by_cases hsyn : ((flags &&& arrive.SYN) != 0#u8) = true
    · simp only [hsyn, ↓reduceIte, lift, bind_ok]
      cases row.incarnation.agreed.scaling <;> simp only [bind_ok]
      all_goals
        split <;> simp only [bind_ok] <;>
        (cases row.incarnation.agreed.sack <;> simp only [bind_ok] <;> split <;> exact ⟨_, rfl⟩)
    · simp only [hsyn, ↓reduceIte]
      by_cases hack : (((flags &&& arrive.ACK) != 0#u8) && (row.early.len > 0#usize)) = true
      · simp only [hack, ↓reduceIte]
        obtain ⟨cap, hcap, _⟩ := TcpLayerTopTimersPlan.sack_blocks_cap_total bR bM eR eM r1 has_text
        rw [hcap, bind_ok]
        by_cases hpos : cap > 0#usize
        · simp only [hpos, ↓reduceIte]
          exact fill_sack_total bR bM eR eM lwE r1 opts1 cap hEarly
        · simp only [hpos, ↓reduceIte]; exact ⟨opts1, rfl⟩
      · simp only [hack, ↓reduceIte]; exact ⟨opts1, rfl⟩
  cases row.incarnation.agreed.stamps <;> simp only [bind_ok, uncurry_apply_pair, lift]
  · exact hbody .Off false
  · exact hbody .On true

private theorem outgoing_total (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan) (win : U16)
    (hEarly : row.early.len.val ≤ (lwE.view row.early.rows).length) :
    ∃ outg, output.Conn.outgoing bR bM eR eM row plan win = ok outg := by
  unfold output.Conn.outgoing
  simp only [lift, bind_ok]
  have hack : ∃ p, (if (plan.flags &&& arrive.ACK) != 0#u8 then do
      let ack1 ← seq.wire row.incarnation.recv.next; ok (row, ack1)
    else ok (row, 0#u32)) = ok p := by
    split
    · obtain ⟨w, hw⟩ := wire_total row.incarnation.recv.next
      rw [hw, bind_ok]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨⟨row1, ack⟩, hack⟩ := hack
  have hrow1 : row1 = row := by
    split at hack
    · obtain ⟨w, hw⟩ := wire_total row.incarnation.recv.next
      rw [hw, bind_ok] at hack; exact (Prod.mk.inj (ok_inj hack)).1.symm
    · exact (Prod.mk.inj (ok_inj hack)).1.symm
  subst row1
  rw [hack, bind_ok]
  simp only [uncurry_apply_pair, lift, bind_ok]
  have hbody : ∀ (e e1 : conn.Ecn) (ecn_on ecn_enabled : Bool),
      ∃ outg,
        (do
          let (s, flags) ←
            if (plan.flags &&& arrive.SYN != 0#u8) = true then do
              let i3 ←
                if (decide (plan.flags &&& arrive.ACK = 0#u8) && ecn_enabled) = true then
                  ok (plan.flags ||| (arrive.ECE ||| arrive.CWR))
                else
                  if (plan.flags &&& arrive.ACK != 0#u8 && ecn_on) = true then ok (plan.flags ||| arrive.ECE)
                  else ok plan.flags
              ok (row.incarnation.send, i3)
            else
              if ecn_on = true then do
                let flags1 ←
                  if (row.incarnation.ecn.ece_owed && plan.flags &&& arrive.ACK != 0#u8) = true then
                    ok (plan.flags ||| arrive.ECE)
                  else ok plan.flags
                let i3 ←
                  if
                    (row.incarnation.ecn.cwr_owed && decide (plan.text > 0#u64) &&
                      decide (core.num.U64.saturating_add plan.seq plan.text > row.incarnation.send.max) &&
                      decide (row.incarnation.send.window > 0#u64)) = true
                  then ok (flags1 ||| arrive.CWR)
                  else ok flags1
                ok (row.incarnation.send, i3)
              else ok (row.incarnation.send, plan.flags)
          let (flags1, urgent) ←
            if
              (row.incarnation.send_cold.urgent_active && decide ¬(plan.flags &&& arrive.SYN != 0#u8) = true &&
                decide (plan.seq ≥ s.una) && decide (row.incarnation.send_cold.urgent > plan.seq)) = true
            then do
              let i2 ← row.incarnation.send_cold.urgent - plan.seq
              let i3 ← seq.min64 i2 65535#u64
              ok (flags ||| arrive.URG, UScalar.cast UScalarTy.U16 i3)
            else ok (flags, 0#u16)
          let i2 ← seq.wire plan.seq
          let s1 ←
            output.Conn.options bR bM eR eM
              { row with incarnation := { row.incarnation with
                  send := s,
                  agreed := { row.incarnation.agreed with ecn := e },
                  ecn := { row.incarnation.ecn with enabled := e1 } } }
              plan.flags (decide (plan.text > 0#u64))
          ok ({ source_port := row.incarnation.ends.local_port, destination_port := row.incarnation.ends.remote_port,
                sequence := i2, acknowledgment := ack, flags := flags1, window := win,
                urgent := urgent, options := s1 } : fictionet_proto_tcp.segment.Outgoing)) = ok outg := by
    intro e e1 ecn_on ecn_enabled
    have hflags : ∃ fl,
        (if (plan.flags &&& arrive.SYN != 0#u8) = true then do
          let i3 ←
            if (decide (plan.flags &&& arrive.ACK = 0#u8) && ecn_enabled) = true then
              ok (plan.flags ||| (arrive.ECE ||| arrive.CWR))
            else
              if (plan.flags &&& arrive.ACK != 0#u8 && ecn_on) = true then ok (plan.flags ||| arrive.ECE)
              else ok plan.flags
          ok (row.incarnation.send, i3)
        else
          if ecn_on = true then do
            let flags1 ←
              if (row.incarnation.ecn.ece_owed && plan.flags &&& arrive.ACK != 0#u8) = true then
                ok (plan.flags ||| arrive.ECE)
              else ok plan.flags
            let i3 ←
              if
                (row.incarnation.ecn.cwr_owed && decide (plan.text > 0#u64) &&
                  decide (core.num.U64.saturating_add plan.seq plan.text > row.incarnation.send.max) &&
                  decide (row.incarnation.send.window > 0#u64)) = true
              then ok (flags1 ||| arrive.CWR)
              else ok flags1
            ok (row.incarnation.send, i3)
          else ok (row.incarnation.send, plan.flags)) = ok (row.incarnation.send, fl) := by
      split
      · split
        · simp only [bind_ok]; exact ⟨_, rfl⟩
        · split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
      · split
        · have hf1 : ∃ f1, (if (row.incarnation.ecn.ece_owed && plan.flags &&& arrive.ACK != 0#u8) = true
              then ok (plan.flags ||| arrive.ECE) else ok plan.flags) = ok f1 := by
            split <;> exact ⟨_, rfl⟩
          obtain ⟨f1, hf1⟩ := hf1
          rw [hf1, bind_ok]
          split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    obtain ⟨fl, hflags⟩ := hflags
    rw [hflags, bind_ok]; simp only [uncurry_apply_pair]
    have hurg : ∃ fu,
        (if
          (row.incarnation.send_cold.urgent_active && decide ¬(plan.flags &&& arrive.SYN != 0#u8) = true &&
            decide (plan.seq ≥ row.incarnation.send.una) && decide (row.incarnation.send_cold.urgent > plan.seq)) = true
         then do
           let i2 ← row.incarnation.send_cold.urgent - plan.seq
           let i3 ← seq.min64 i2 65535#u64
           ok (fl ||| arrive.URG, UScalar.cast UScalarTy.U16 i3)
         else ok (fl, 0#u16)) = ok fu := by
      by_cases hu : (row.incarnation.send_cold.urgent_active && decide ¬(plan.flags &&& arrive.SYN != 0#u8) = true &&
          decide (plan.seq ≥ row.incarnation.send.una) && decide (row.incarnation.send_cold.urgent > plan.seq)) = true
      · simp only [hu, ↓reduceIte]
        have hgt : plan.seq.val < row.incarnation.send_cold.urgent.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
          exact hu.2
        obtain ⟨diff, hdiff, _⟩ := ok_of_spec
          (U64.sub_spec (x := row.incarnation.send_cold.urgent) (y := plan.seq) (Nat.le_of_lt hgt))
        obtain ⟨mn, hmn, _⟩ := TcpLayerTopTimersPlan.min64_exists diff 65535#u64
        rw [hdiff, bind_ok, hmn, bind_ok]
        exact ⟨_, rfl⟩
      · simp only [hu, ↓reduceIte]; exact ⟨_, rfl⟩
    obtain ⟨⟨flags1, urgent⟩, hurg⟩ := hurg
    rw [hurg, bind_ok]; simp only [uncurry_apply_pair]
    obtain ⟨wseq, hwseq⟩ := wire_total plan.seq
    rw [hwseq, bind_ok]
    obtain ⟨opts, hopts⟩ := options_total bR bM eR eM lwE
      { row with incarnation := { row.incarnation with
          agreed := { row.incarnation.agreed with ecn := e },
          ecn := { row.incarnation.ecn with enabled := e1 } } }
      plan.flags (decide (plan.text > 0#u64)) hEarly
    rw [hopts, bind_ok]
    exact ⟨_, rfl⟩
  cases row.incarnation.agreed.ecn <;> cases row.incarnation.ecn.enabled <;>
    simp only [bind_ok, uncurry_apply_pair, lift] <;> exact hbody _ _ _ _

private theorem full_header_len_total (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan) (win : U16) (text : Usize)
    (hEarly : row.early.len.val ≤ (lwE.view row.early.rows).length) :
    ∃ oh, output.Conn.full_header_len bR bM eR eM row plan win text = ok oh := by
  unfold output.Conn.full_header_len
  obtain ⟨outg, houtg⟩ := outgoing_total bR bM eR eM lwE row plan win hEarly
  rw [houtg, bind_ok]
  obtain ⟨oh, hoh, _⟩ := ok_of_spec
    (TcpSegmentRfc.header_len_spec row.incarnation.ends.network outg 0#usize text)
  exact ⟨oh, hoh⟩

private theorem room_total (lwB : PoolProofs.Lawful bR bM)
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

/-- `conn.Conn.window_offered` never errors on a row whose window is at most 2^30. -/
private theorem window_offered_total_any (lwB : PoolProofs.Lawful bR bM)
    (row : conn.Conn B E) (hRing : RingWf lwB row.recv_buffer)
    (hShift : row.incarnation.agreed.receive_shift.val ≤ 14)
    (hWnd : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824)
    (hNxt : row.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ w, conn.Conn.window_offered bR bM eR eM row = ok w := by
      unfold conn.Conn.window_offered conn.Conn.receive_window
      obtain ⟨kept, hkept, hkeptv⟩ := TcpLayerTopTimersPlan.sub0_exists
        row.incarnation.recv.edge row.incarnation.recv.next
      obtain ⟨rm, hrm⟩ := room_total bR bM eR eM lwB row hRing
      rw [hkept, bind_ok, hrm, bind_ok]
      by_cases heq : rm = kept
      · simp only [heq, ↓reduceIte]; exact ⟨kept, rfl⟩
      · simp only [heq, ↓reduceIte]
        have hstep : ∃ step, conn.Conn.update_step bR bM eR eM row = ok step ∧
            step.val ≤ 9223372036854775808 := by
          unfold conn.Conn.update_step ring.Ring.capacity
          rw [lwB.as_ref, bind_ok]
          simp only [bind_ok]
          obtain ⟨q, hq, _, hq_hi⟩ := ok_of_spec
            (core.num.Usize.div_ceil.spec_bounds (Slice.len (lwB.view row.recv_buffer.storage)) 2#usize (by decide))
          rw [hq, bind_ok]
          simp only [lift, bind_ok]
          obtain ⟨mn, hmn, hmnv⟩ := TcpLayerTopTimersPlan.min64_exists
            (UScalar.cast .U64 q) row.incarnation.agreed.send_mss
          refine ⟨mn, hmn, ?_⟩
          have hlen_lt : (Slice.len (lwB.view row.recv_buffer.storage)).val < 2 ^ 64 := by
            have hb := (Slice.len (lwB.view row.recv_buffer.storage)).hBounds
            rcases System.Platform.numBits_eq with e | e
            · change (Slice.len (lwB.view row.recv_buffer.storage)).val < 2 ^ System.Platform.numBits at hb
              rw [e] at hb; omega
            · change (Slice.len (lwB.view row.recv_buffer.storage)).val < 2 ^ System.Platform.numBits at hb
              rw [e] at hb; omega
          have h2 : (2#usize : Usize).val = 2 := by scalar_tac
          rw [h2] at hq_hi
          have hcast : (UScalar.cast .U64 q).val ≤ q.val := by
            rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
          have hmin := Nat.min_le_left (UScalar.cast .U64 q).val row.incarnation.agreed.send_mss.val
          rw [hmnv]
          omega
        obtain ⟨step, hstep, hstep_le⟩ := hstep
        rw [hstep, bind_ok]
        have hsum_ok : kept.val + step.val ≤ U64.max := by
          have : U64.max = 18446744073709551615 := by
            rw [U64.max_def]; simp [U64.numBits, UScalarTy.numBits]
          omega
        obtain ⟨sum, hsum, _⟩ := ok_of_spec (U64.add_spec (x := kept) (y := step) hsum_ok)
        rw [hsum, bind_ok]
        by_cases hge : rm >= sum
        · simp only [hge, ↓reduceIte]
          obtain ⟨sh, hsh, hshv, _⟩ := ok_of_spec
            (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64)
              (by decide) (by simp [UScalarTy.numBits]) rfl)
          rw [hsh, bind_ok]
          have hsh_le : sh.val ≤ seq.LIMIT.val := by
            have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
            have : sh.val = 2147483648 := by
              rw [hshv]; simp only [UScalar.size, UScalarTy.numBits]; decide
            omega
          obtain ⟨lim, hlim, _⟩ := ok_of_spec (U64.sub_spec (x := seq.LIMIT) (y := sh) hsh_le)
          rw [hlim, bind_ok]
          by_cases hnear : row.incarnation.recv.next >= lim
          · simp only [hnear, ↓reduceIte]
            unfold conn.Conn.window_offered_near_limit
            have hs64 : row.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
              simp only [UScalarTy.numBits]; omega
            obtain ⟨mw, hmw, _, _⟩ := ok_of_spec
              (UScalar.ShiftLeft_spec 65535#u64 row.incarnation.agreed.receive_shift (UScalar.size .U64) hs64 rfl)
            obtain ⟨mn, hmn, _⟩ := TcpLayerTopTimersPlan.min64_exists rm mw
            have h1le : (1#u64).val ≤ seq.LIMIT.val := by
              have : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
              change 1 ≤ _; omega
            obtain ⟨l1, hl1, _⟩ := ok_of_spec (U64.sub_spec (x := seq.LIMIT) (y := 1#u64) h1le)
            rw [hmw, bind_ok, hmn, bind_ok, lift, bind_ok, hl1, bind_ok]
            split
            · exact ⟨_, rfl⟩
            · have h2le : (2#u64).val ≤ seq.LIMIT.val := by
                have : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
                change 2 ≤ _; omega
              obtain ⟨l2, hl2, hl2v⟩ := ok_of_spec (U64.sub_spec (x := seq.LIMIT) (y := 2#u64) h2le)
              rw [hl2, bind_ok]
              obtain ⟨l3, hl3, _⟩ := ok_of_spec (U64.sub_spec (x := l2) (y := row.incarnation.recv.next) (by
                have h2 : (2#u64 : U64).val = 2 := rfl
                omega))
              exact ⟨l3, hl3⟩
          · simp only [hnear, ↓reduceIte]; exact ⟨rm, rfl⟩
        · simp only [hge, ↓reduceIte]; exact ⟨kept, rfl⟩

private theorem window_field_total (lwB : PoolProofs.Lawful bR bM)
    (row : conn.Conn B E) (flags : U8)
    (hRing : RingWf lwB row.recv_buffer)
    (hShift : row.incarnation.agreed.receive_shift.val ≤ 14)
    (hWnd : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824)
    (hNxt : row.incarnation.recv.next.val ≤ seq.LIMIT.val - 2)
    (hMss : (flags &&& arrive.SYN) = 0#u8 → row.incarnation.agreed.send_mss.val ≤ 1460) :
    ∃ win, output.Conn.window_field bR bM eR eM row flags = ok win := by
  unfold output.Conn.window_field
  simp only [lift, bind_ok]
  by_cases hsyn : (flags &&& arrive.SYN) != 0#u8
  · simp only [hsyn, ↓reduceIte]
    obtain ⟨w, hw⟩ := window_offered_total_any bR bM eR eM lwB row hRing hShift hWnd hNxt
    obtain ⟨mn, hmn, _⟩ := TcpLayerTopTimersPlan.min64_exists w 65535#u64
    rw [hw, bind_ok, hmn, bind_ok]
    exact ⟨_, rfl⟩
  · simp only [hsyn, Bool.false_eq_true, ↓reduceIte]
    have hnoSyn : (flags &&& arrive.SYN) = 0#u8 :=
      UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hsyn)
    have hmle := hMss hnoSyn
    have hwo : ∃ w, conn.Conn.window_offered bR bM eR eM row = ok w :=
      window_offered_total_any bR bM eR eM lwB row hRing hShift hWnd hNxt
    obtain ⟨w, hw⟩ := hwo
    rw [hw, bind_ok]
    have hs64 : row.incarnation.agreed.receive_shift.val < 64 := by omega
    obtain ⟨ws, hws, _, _⟩ := ok_of_spec
      (U64.ShiftRight_spec w row.incarnation.agreed.receive_shift hs64)
    obtain ⟨mn, hmn, _⟩ := TcpLayerTopTimersPlan.min64_exists ws 65535#u64
    rw [hws, bind_ok, hmn, bind_ok]
    exact ⟨_, rfl⟩

/-- `output.Conn.build` never errors on any well-formed live row and plan. -/
theorem build_total (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hRing : RingWf lwB row.recv_buffer)
    (hEarly : row.early.len.val ≤ (lwE.view row.early.rows).length)
    (hShift : row.incarnation.agreed.receive_shift.val ≤ 14)
    (hWnd : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824)
    (hNxt : row.incarnation.recv.next.val ≤ seq.LIMIT.val - 2)
    (hMss : (plan.flags &&& arrive.SYN) = 0#u8 → row.incarnation.agreed.send_mss.val ≤ 1460) :
    ∃ ob, output.Conn.build bR bM eR eM row plan = ok ob := by
  unfold output.Conn.build
  obtain ⟨win, hwin⟩ := window_field_total bR bM eR eM lwB row plan.flags hRing hShift hWnd hNxt hMss
  rw [hwin, bind_ok]
  simp only [lift, bind_ok]
  unfold output.Conn.needs_full_header
  simp only [lift, bind_ok]
  split
  · obtain ⟨oh, hoh⟩ := full_header_len_total bR bM eR eM lwE row plan win
      (UScalar.cast .Usize plan.text) hEarly
    rw [hoh, bind_ok]
    cases oh <;> exact ⟨_, rfl⟩
  · have hbody : ∀ (st : conn.Stamps) (hdr : Usize), hdr.val ≤ 65515 →
        ∃ ob,
          (do
            let cap ← 65515#usize - hdr
            if UScalar.cast UScalarTy.Usize plan.text <= cap then
              ok (some ({ plan := plan, header := hdr, window := win } : output.Built))
            else do
              let o ← output.Conn.full_header_len bR bM eR eM
                { row with incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps := st } } }
                plan win (UScalar.cast UScalarTy.Usize plan.text)
              match o with
              | none => ok (none : Option output.Built)
              | some h => ok (some ({ plan := plan, header := h, window := win } : output.Built))) = ok ob := by
      intro st hdr hhdr_le
      obtain ⟨cap, hcap, _⟩ := ok_of_spec (Usize.sub_spec (x := 65515#usize) (y := hdr) hhdr_le)
      rw [hcap, bind_ok]
      by_cases hfit : UScalar.cast .Usize plan.text <= cap
      · simp only [hfit, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [hfit, ↓reduceIte]
        obtain ⟨oh, hoh⟩ := full_header_len_total bR bM eR eM lwE
          { row with incarnation := { row.incarnation with agreed := { row.incarnation.agreed with stamps := st } } }
          plan win (UScalar.cast .Usize plan.text) hEarly
        rw [hoh, bind_ok]
        cases oh <;> exact ⟨_, rfl⟩
    cases row.incarnation.agreed.stamps <;> simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · exact hbody .Off 20#usize (by decide)
    · exact hbody .On 32#usize (by decide)

/-- `output.Built.length` never overflows for any segment produced by `output.Conn.build`. -/
theorem built_length_total
    (row : conn.Conn B E) (plan : output.Plan) (built : output.Built)
    (hcm : TcpLayerTopTimersBurstHost.ColdTxSound row)
    (htx : TxChecksumAndMtuOk row)
    (hbuild : output.Conn.build bR bM eR eM row plan = ok (some built)) :
    ∃ len, output.Built.length built = ok len := by
  obtain ⟨_, hsum, hmax, _, _⟩ :=
    TcpLayerTopTimersBurstHost.build_header_and_len bR bM eR eM row plan built hcm htx hbuild
  unfold output.Built.length
  simp only [lift, bind_ok]
  have hle : built.header.val + (UScalar.cast .Usize built.plan.text).val ≤ Usize.max := by
    have h65535 : 65535 ≤ Usize.max := by scalar_tac
    omega
  obtain ⟨len, hlen, _⟩ := ok_of_spec
    (Usize.add_spec (x := built.header) (y := UScalar.cast .Usize built.plan.text) hle)
  exact ⟨len, hlen⟩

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

private theorem ack_not_occupies :
    ((0#u64 > 0#u64) || ((arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false := by
  simp only [arrive.ACK, arrive.SYN, arrive.FIN]
  decide

private theorem plan_ack_not_occupies (row : conn.Conn B E) (plan : output.Plan)
    (h : output.Conn.plan_ack bR bM eR eM row = ok (some plan)) :
    ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h)
    exact ack_not_occupies
  · cases ok_inj h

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

private theorem occ_or_fin (x : U8) : ((x ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 :=
  occ_of_fin (by
    intro e
    have hv := congrArg UScalar.val e
    rw [UScalar.val_and, UScalar.val_or] at hv
    have hf : arrive.FIN.val = 1 := by unfold arrive.FIN; rfl
    rw [hf] at hv
    have := congrArg (fun n => Nat.testBit n 0) hv
    simp [Nat.testBit_and, Nat.testBit_or] at this)

private theorem txt_pos_of {txt : U64} {fin : Bool} (hc : (decide (txt > 0#u64) || fin) = true)
    (hf : ¬ fin = true) : 0 < txt.val := by
  cases fin
  · simpa using hc
  · exact absurd rfl hf

private theorem pos_of_not_zero_or {x : U64} {b : Bool} (h : ¬ ((decide (x = 0#u64) || b) = true)) :
    0 < x.val := by
  apply Nat.pos_of_ne_zero
  intro e
  have hx : x = 0#u64 := UScalar.eq_of_val_eq (by rw [e]; rfl)
  exact h (by simp [hx])

private theorem occ_of_hot {p : output.Plan} (h : 0 < p.text.val ∨ (p.flags &&& arrive.FIN) ≠ 0#u8) :
    0 < p.text.val ∨ (p.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 :=
  h.imp id occ_of_fin

private theorem plan_ack_quietAt (row : conn.Conn B E) (plan : output.Plan)
    (h : output.Conn.plan_ack bR bM eR eM row = ok (some plan)) : QuietAt row plan := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj (ok_inj h)
    simp only [Bool.and_eq_true] at hc
    exact ⟨ack_not_occupies, Or.inl ⟨rfl, hc.1⟩, rfl⟩
  · cases ok_inj h

private theorem ka_quietAt (r : conn.Conn B E) (i : U64) {b1 : Bool}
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

private theorem first_hole_ge (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (frm mx h_start h_end : U64)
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

private theorem segment_or_nothing_eq {o : Option output.Plan} {plan : output.Plan}
    (ho : output.segment_or_nothing o = ok (.Segment plan)) : o = some plan := by
  cases o with
  | none => unfold output.segment_or_nothing at ho; cases ok_inj ho
  | some p => unfold output.segment_or_nothing at ho; rw [output.Planned.Segment.inj (ok_inj ho)]

private theorem plan_syn_una_le_or_quiet (r : conn.Conn B E) (fl : U8) (plan : output.Plan)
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

private theorem tail_cold_una_le_or_quiet (r : conn.Conn B E) (unsent m ts_room : U64) (cond : Bool)
    (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (h : (if cond = true then do
        let i ← output.Conn.fits bR bM eR eM r unsent m
        let fits ← seq.min64 i ts_room
        let i1 ← lift (arrive.ACK ||| arrive.PSH)
        if fits > 0#u64 then ok (output.Planned.Segment { seq := r.incarnation.send.next, text := fits, flags := i1 })
        else ok (output.Planned.Segment { seq := r.incarnation.send.next, text := 1#u64, flags := i1 })
      else do
        let b1 ← match r.incarnation.keep_alive_owed with | .No => ok false | .Owed => ok true
        if (b1 && (r.incarnation.send.max = r.incarnation.send.una)) && (¬ r.incarnation.ack_owed) then do
          let i ← r.incarnation.send.next - 1#u64
          ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
        else do
          let o ← output.Conn.plan_ack bR bM eR eM r
          match o with
          | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
          | some p => ok (output.Planned.Segment p)) = ok (.Segment plan)) :
    UnaLeHot r plan ∨ QuietAt r plan := by
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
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
      | none => by_cases hu : unsent > 0#u64 <;> simp [hu] at h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inr (plan_ack_quietAt bR bM eR eM r p ho)

private theorem plan_new_text_una_le_or_quiet (r : conn.Conn B E) (u txt : U64) (plan : output.Plan)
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

private theorem plan_new_tx_una_le_or_quiet (r : conn.Conn B E) (u : U64) (counted : Bool) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (h : output.Conn.plan_new_tx bR bM eR eM r u counted = ok (.Segment plan)) :
    UnaLeHot r plan ∨ QuietAt r plan := by
  unfold output.Conn.plan_new_tx at h
  split at h
  · rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
    obtain ⟨m, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (Or.inl ‹_›)⟩)
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (Or.inr (by simp only [arrive.ACK, arrive.FIN, arrive.SYN]; decide))⟩
        · exact tail_cold_una_le_or_quiet bR bM eR eM r u m ts_room false plan hle
            (by rw [ite_eq_right Bool.false_ne_true]; exact h)
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (Or.inr (by simp only [arrive.ACK, arrive.FIN, arrive.SYN]; decide))⟩
      · exact tail_cold_una_le_or_quiet bR bM eR eM r u m ts_room false plan hle
          (by rw [ite_eq_right Bool.false_ne_true]; exact h)
  · obtain ⟨m, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨rec_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, txt⟩, htxt, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hs_eq : s = r.incarnation.send := by
        split at htxt
        · obtain ⟨_, _, htxt⟩ := bind_ok_inv htxt
          obtain ⟨_, _, htxt⟩ := bind_ok_inv htxt
          obtain ⟨⟨_, _⟩, _, htxt⟩ := bind_ok_inv htxt; simp only [uncurry_apply_pair] at htxt
          obtain ⟨⟨s1, _⟩, hs1, htxt⟩ := bind_ok_inv htxt; simp only [uncurry_apply_pair] at htxt
          have hs1_eq : s1 = r.incarnation.send := by
            split at hs1
            · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              simp only [lift, bind_ok] at hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              exact (Prod.mk.inj (ok_inj hs1)).1.symm
            · exact (Prod.mk.inj (ok_inj hs1)).1.symm
          rw [← (Prod.mk.inj (ok_inj htxt)).1, hs1_eq]
        · exact (Prod.mk.inj (ok_inj htxt)).1.symm
      subst hs_eq
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (Or.inr (occ_or_fin _))⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj h); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (Or.inl (txt_pos_of ‹_› ‹_›))⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        exact tail_cold_una_le_or_quiet bR bM eR eM
          { r with incarnation.congestion.recovery := rec_, incarnation.congestion.repair := r1 }
          u m ts_room _ plan hle h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact tail_cold_una_le_or_quiet bR bM eR eM
        { r with incarnation.congestion.recovery := rec_ } u m ts_room _ plan hle h

private theorem limited_una_le_or_quiet (r : conn.Conn B E) (u : U64) (next : Result output.Planned)
    (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (keep : next = ok (.Segment plan) → UnaLeHot r plan ∨ QuietAt r plan)
    (run : (do
      let offered ← output.Conn.plan_limited_transmit bR bM eR eM r u
      match offered with
      | none => next
      | some chosen => ok (.Segment chosen)) = ok (.Segment plan)) :
    UnaLeHot r plan ∨ QuietAt r plan := by
  obtain ⟨offered, limited, run⟩ := bind_ok_inv run
  cases offered with
  | none => exact keep run
  | some chosen =>
    obtain rfl := output.Planned.Segment.inj (ok_inj run)
    unfold output.Conn.plan_limited_transmit at limited
    obtain ⟨_, _, limited⟩ := bind_ok_inv limited
    split at limited
    · cases ok_inj limited
    · obtain ⟨_, _, limited⟩ := bind_ok_inv limited
      obtain ⟨_, _, limited⟩ := bind_ok_inv limited
      obtain ⟨_, _, limited⟩ := bind_ok_inv limited
      obtain ⟨_, _, limited⟩ := bind_ok_inv limited
      obtain ⟨_, _, limited⟩ := bind_ok_inv limited
      simp only [lift, bind_ok] at limited
      obtain ⟨_, _, limited⟩ := bind_ok_inv limited
      obtain ⟨_, _, limited⟩ := bind_ok_inv limited
      split at limited
      · cases ok_inj limited
      · obtain rfl := Option.some.inj (ok_inj limited); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (Or.inl (pos_of_not_zero_or ‹_›))⟩

private theorem plan_new_cold_una_le_or_quiet (r : conn.Conn B E) (u : U64) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (h : output.Conn.plan_new_cold bR bM eR eM r u = ok (.Segment plan)) :
    UnaLeHot r plan ∨ QuietAt r plan := by
  unfold output.Conn.plan_new_cold at h
  simp only [lift, bind_ok] at h
  split at h
  · unfold output.Conn.plan_new_initial at h
    simp only [lift, bind_ok] at h
    split at h
    · exact limited_una_le_or_quiet bR bM eR eM r u _ plan hle
        (plan_new_tx_una_le_or_quiet bR bM eR eM r u true plan hle) h
    · apply limited_una_le_or_quiet bR bM eR eM r u _ plan hle _ h
      intro h'
      obtain ⟨⟨a, txt⟩, _, h'⟩ := bind_ok_inv h'; simp only [uncurry_apply_pair] at h'
      exact plan_new_text_una_le_or_quiet bR bM eR eM { r with incarnation.agreed := a } u txt plan hle h'
  · exact limited_una_le_or_quiet bR bM eR eM r u _ plan hle
      (plan_new_tx_una_le_or_quiet bR bM eR eM r u false plan hle) h

private theorem plan_new_una_le_or_quiet (r : conn.Conn B E) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (h : output.Conn.plan_new bR bM eR eM r = ok (.Segment plan)) :
    UnaLeHot r plan ∨ QuietAt r plan := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨f, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨k, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    let r1 : conn.Conn B E :=
      { r with incarnation := { r.incarnation with
          keep_alive_owed := k,
          send := { r.incarnation.send with fin := f } } }
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      exact Or.inr (plan_ack_quietAt bR bM eR eM r1 plan (segment_or_nothing_eq h ▸ ho))
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · exact plan_new_cold_una_le_or_quiet bR bM eR eM r1 u plan hle h
      · obtain ⟨⟨a, txt⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact plan_new_text_una_le_or_quiet bR bM eR eM
          { r1 with incarnation := { r1.incarnation with agreed := a } } u txt plan hle h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · exact plan_new_cold_una_le_or_quiet bR bM eR eM r u plan hle h
    · obtain ⟨⟨a, txt⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      exact plan_new_text_una_le_or_quiet bR bM eR eM
        { r with incarnation := { r.incarnation with agreed := a } } u txt plan hle h

private theorem plan_again_seq (r : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM r start text = ok p) : p.seq = start := by
  unfold output.Conn.plan_again at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · simp only [lift, bind_ok] at h; obtain rfl := ok_inj h; rfl
  · obtain rfl := ok_inj h; rfl

private theorem plan_again_text (r : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM r start text = ok p) : p.text = text := by
  unfold output.Conn.plan_again at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · simp only [lift, bind_ok] at h; obtain rfl := ok_inj h; rfl
  · obtain rfl := ok_inj h; rfl

private theorem again_hot {p : output.Plan}
    (hg : ¬(decide (p.text = 0#u64) && decide (p.flags &&& arrive.FIN = 0#u8)) = true) :
    0 < p.text.val ∨ (p.flags &&& arrive.FIN) ≠ 0#u8 := by
  by_cases ht : p.text = 0#u64
  · right; intro hf; exact hg (by simp [ht, hf])
  · left; exact Nat.pos_of_ne_zero (fun h => ht (UScalar.eq_of_val_eq h))

private theorem plan_open_una_le_or_quiet (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (h : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan)) :
    UnaLeHot row plan ∨ QuietAt row plan := by
  unfold output.Conn.plan_open at h
  split at h
  · simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    exact plan_syn_una_le_or_quiet bR bM eR eM row _ plan (by simp only [arrive.SYN, arrive.ACK]; decide) hIssUna hUnaNext (segment_or_nothing_eq h ▸ ho)
  · obtain ⟨⟨r, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    let source : conn.Conn B E := { row with incarnation.resend := r }
    split at h
    · exact plan_new_una_le_or_quiet bR bM eR eM source plan hUnaNext h
    · unfold output.Conn.plan_owed at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      cases o with
      | none => exact plan_new_una_le_or_quiet bR bM eR eM source plan hUnaNext h
      | some p =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
          cases o1 with
          | none => cases ok_inj h
          | some a =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact Or.inr (plan_ack_quietAt bR bM eR eM _ a ho1)
        · obtain rfl := output.Planned.Segment.inj (ok_inj h)
          left
          unfold UnaLeHot
          unfold output.Conn.plan_resend at ho
          obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
          split at ho
          · unfold output.Conn.plan_lost at ho
            obtain ⟨frm, hfrm, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨hs, he⟩, hhole, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            split at ho
            · cases ok_inj ho
            · simp only [lift, bind_ok] at ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              split at ho
              · cases ok_inj ho
              · rename_i hg
                obtain ⟨p1, hp1, ho⟩ := bind_ok_inv ho
                obtain rfl := Option.some.inj (ok_inj ho)
                have htxt := plan_again_text bR bM eR eM _ hs _ p1 hp1
                rw [plan_again_seq bR bM eR eM _ hs _ p1 hp1]
                have hfrm_ge : row.incarnation.send.una.val ≤ frm.val := by
                  obtain ⟨v, hv, hvv⟩ := TcpLayerTopTimersPlan.max64_exists
                    row.incarnation.send.una row.incarnation.send_cold.rxt
                  rw [hv] at hfrm; obtain rfl := ok_inj hfrm
                  rw [hvv]; exact Nat.le_max_left _ _
                have hpos : 0 < p1.text.val := by
                  rw [htxt]
                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
                  exact Nat.pos_of_ne_zero (fun h => hg.1 (UScalar.eq_of_val_eq h))
                exact ⟨hfrm_ge.trans (first_hole_ge eR eM lwE _ frm _ hs he hhole), Or.inr (Or.inl hpos),
                  Or.inl hpos⟩
          · unfold output.Conn.plan_first at ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            split at ho
            · obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain rfl := Option.some.inj (ok_inj ho)
              exact ⟨Nat.le_refl _, Or.inr (Or.inl (by dsimp only; simp)), Or.inl (by dsimp only; simp)⟩
            obtain ⟨i, _, ho⟩ := bind_ok_inv ho
            obtain ⟨frm, hfrm, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨hs, he⟩, hhole, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨⟨start, _⟩, hstart, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            simp only [lift, bind_ok] at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨p1, hp1, ho⟩ := bind_ok_inv ho
            split at ho
            · cases ok_inj ho
            · rename_i hg
              have hhot := again_hot (fun hA => hg (by rw [Bool.or_eq_true]; exact Or.inl hA))
              obtain rfl := Option.some.inj (ok_inj ho)
              rw [plan_again_seq bR bM eR eM _ start _ p1 hp1]
              have hfrm_ge : row.incarnation.send.una.val ≤ frm.val := by
                obtain ⟨v, hv, hvv⟩ := TcpLayerTopTimersPlan.max64_exists row.incarnation.send.una i
                rw [hv] at hfrm; obtain rfl := ok_inj hfrm
                rw [hvv]; exact Nat.le_max_left _ _
              split at hstart
              · simp only [lift, bind_ok] at hstart
                obtain ⟨_, _, hstart⟩ := bind_ok_inv hstart
                obtain ⟨_, _, hstart⟩ := bind_ok_inv hstart
                obtain ⟨_, _, hstart⟩ := bind_ok_inv hstart
                obtain ⟨_, _, hstart⟩ := bind_ok_inv hstart
                obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hstart)
                exact ⟨hfrm_ge.trans (first_hole_ge eR eM lwE _ frm _ hs he hhole), Or.inr hhot, occ_of_hot hhot⟩
              · obtain ⟨_, _, hstart⟩ := bind_ok_inv hstart
                simp only [lift, bind_ok] at hstart
                obtain ⟨_, _, hstart⟩ := bind_ok_inv hstart
                obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hstart)
                exact ⟨Nat.le_refl _, Or.inr hhot, occ_of_hot hhot⟩

/-- Every planned segment starts at or above `SND.UNA`, or uses no sequence space and starts at
SND.MAX or is the keep-alive one below SND.NXT with SND.MAX = SND.UNA (`QuietAt`). -/
theorem plan_segment_una_le_or_quiet (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (_hNextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan)) :
    UnaLeHot row plan ∨ QuietAt row plan := by
  have hseg : ∀ o, output.segment_or_nothing o = ok (.Segment plan) → o = some plan :=
    fun _ => segment_or_nothing_eq
  have hplan_syn : ∀ (r : conn.Conn B E) fl, fl.val.testBit 1 = true →
      r.incarnation.send.iss.val ≤ r.incarnation.send.una.val →
      r.incarnation.send.una.val ≤ r.incarnation.send.next.val →
      output.Conn.plan_syn bR bM eR eM r fl = ok (some plan) →
      UnaLeHot r plan ∨ QuietAt r plan :=
    fun r fl hb hi hu h => plan_syn_una_le_or_quiet bR bM eR eM r fl plan hb hi hu h
  have hplan_open : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan) →
      UnaLeHot row plan ∨ QuietAt row plan :=
    plan_open_una_le_or_quiet bR bM eR eM lwE row plan hIssUna hUnaNext
  unfold output.Conn.plan at hp
  cases hst : row.incarnation.state <;> simp only [hst] at hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact Or.inr (plan_ack_quietAt bR bM eR eM row plan (hseg o hp ▸ ho))
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact Or.inr (plan_ack_quietAt bR bM eR eM row plan (hseg o hp ▸ ho))
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact hplan_syn row _ (by simp only [arrive.SYN]; decide) hIssUna hUnaNext (hseg o hp ▸ ho)
  · unfold output.Conn.plan_syn_received at hp
    split at hp
    · simp only [lift, bind_ok] at hp
      obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
      exact hplan_syn row _ (by simp only [arrive.SYN, arrive.ACK]; decide) hIssUna hUnaNext (hseg o hp ▸ ho)
    · obtain ⟨⟨_, _⟩, _, hp⟩ := bind_ok_inv hp; simp only [uncurry_apply_pair] at hp
      split at hp
      · split at hp
        · simp only [lift, bind_ok] at hp
          obtain rfl := output.Planned.Segment.inj (ok_inj hp)
          exact Or.inl ⟨hUnaNext, Or.inl (Nat.le_refl _), (Or.inr (by simp only [arrive.ACK, arrive.FIN, arrive.SYN]; decide))⟩
        · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
          exact Or.inr (plan_ack_quietAt bR bM eR eM _ plan (hseg o hp ▸ ho))
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
        exact Or.inr (plan_ack_quietAt bR bM eR eM _ plan (hseg o hp ▸ ho))
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact Or.inr (plan_ack_quietAt bR bM eR eM row plan (hseg o hp ▸ ho))

/-- Every planned segment that occupies sequence space (data, SYN, or FIN) starts
at or above `SND.UNA`. Therefore `plan.seq < row.send.max` implies `SND.UNA < SND.MAX`. -/
theorem plan_segment_occupies_una_le (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hNextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan))
    (hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true) :
    row.incarnation.send.una.val ≤ plan.seq.val := by
  rcases plan_segment_una_le_or_quiet bR bM eR eM lwE row plan hIssUna hUnaNext hNextMax hp with h | h
  · exact h.1
  · have hq := h.1
    rw [hocc] at hq; cases hq

/-- Every planned segment starts at or above SND.UNA, or is the keep-alive at SND.UNA - 1: one
octet below SND.NXT with SND.MAX = SND.UNA, no text, and the flags a bare `ACK`. -/
theorem plan_segment_seq_ge (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hNextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan)) :
    (row.incarnation.send.una.val ≤ plan.seq.val ∧
      (row.incarnation.send.next.val ≤ plan.seq.val ∨ 0 < plan.text.val ∨
        (plan.flags &&& arrive.FIN) ≠ 0#u8)) ∨
      (plan.seq.val + 1 = row.incarnation.send.next.val ∧
        row.incarnation.send.max = row.incarnation.send.una ∧
        plan.text.val = 0 ∧ plan.flags = arrive.ACK) := by
  rcases plan_segment_una_le_or_quiet bR bM eR eM lwE row plan hIssUna hUnaNext hNextMax hp with
    h | ⟨hq, ⟨h, -⟩ | ⟨h1, h2⟩, hf⟩
  · exact Or.inl ⟨h.1, h.2.1⟩
  · left; rw [h]; exact ⟨by omega, Or.inl hNextMax⟩
  · right
    refine ⟨h1, h2, ?_, hf⟩
    rw [Bool.or_eq_false_iff] at hq
    have h0 := hq.1
    simp only [decide_eq_false_iff_not, gt_iff_lt, not_lt] at h0
    have h0' : plan.text.val ≤ 0 := h0
    omega

/-- A planned segment with no text, SYN or FIN is an owed acknowledgment at SND.MAX
(`plan_ack`) or the keep-alive one octet below SND.NXT with SND.MAX = SND.UNA. -/
theorem plan_segment_quiet (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hNextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan))
    (htext : plan.text.val = 0)
    (hsf : (plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    (plan.seq = row.incarnation.send.max ∧ row.incarnation.ack_owed = true) ∨
      (plan.seq.val + 1 = row.incarnation.send.next.val ∧
        row.incarnation.send.max = row.incarnation.send.una) := by
  rcases plan_segment_una_le_or_quiet bR bM eR eM lwE row plan hIssUna hUnaNext hNextMax hp with
    h | ⟨_, h, _⟩
  · exfalso
    rcases h.2.2 with h | h
    · omega
    · exact h hsf
  · exact h

/-- A prepared segment that uses no sequence space while data remains in flight is the owed ACK. -/
theorem prepared_owed_ack_of_empty_with_flight (lwE : PoolProofs.Lawful eR eM)
    {row : conn.Conn B E} {built : output.Built} {len : Usize}
    (ready : TcpLayerTopTimersBurstHost.PreparedRowReady bR bM eR eM row built len)
    (unaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (flight : row.incarnation.send.una.val < row.incarnation.send.max.val)
    (text : built.plan.text = 0#u64)
    (noControl : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    built.plan.flags = arrive.ACK ∧ built.plan.seq = row.incarnation.send.max ∧
      row.incarnation.ack_owed = true := by
  rcases ready.planner_source with ⟨source, frame, -, run⟩ | ⟨_, flags, sequence, owed⟩
  · have send : source.incarnation.send = row.incarnation.send := by
      have same := congrArg (fun r : conn.Conn B E => r.incarnation.send) frame
      exact same
    have ackOwed : source.incarnation.ack_owed = row.incarnation.ack_owed := by
      have same := congrArg (fun r : conn.Conn B E => r.incarnation.ack_owed) frame
      exact same
    have issUnaSource : source.incarnation.send.iss.val ≤ source.incarnation.send.una.val := by
      rw [send]; exact ready.iss_una
    have unaNextSource : source.incarnation.send.una.val ≤ source.incarnation.send.next.val := by
      rw [send]; exact unaNext
    have nextMaxSource : source.incarnation.send.next.val ≤ source.incarnation.send.max.val := by
      rw [send]; exact ready.next_max
    rcases plan_segment_una_le_or_quiet bR bM eR eM lwE source built.plan
      issUnaSource unaNextSource nextMaxSource run with occupied | ⟨_, ⟨sequence, owed⟩ | ⟨_, idle⟩, flags⟩
    · rcases occupied.2.2 with positive | control
      · rw [text] at positive; exact (Nat.lt_irrefl 0 positive).elim
      · exact (control noControl).elim
    · exact ⟨flags, sequence.trans (congrArg conn.Sending.max send), ackOwed ▸ owed⟩
    · rw [send] at idle
      exact (Nat.ne_of_lt flight (congrArg UScalar.val idle.symm)).elim
  · exact ⟨flags, sequence, owed⟩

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

private theorem sentOctets_nil_of_sentNew_zero (a : Agreed) (tr : List (Entry Msg))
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

private theorem written_eq_sendStream_length (tr : List (Entry Msg)) :
    written tr = (sendStream tr).length := by
  induction tr with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | user t c =>
      cases c <;> simp [written, sendStream, ih]
    | _ => simp [written, sendStream, ih]

private theorem mem_withPrefixAux_split (p q : List Event) (x : Event) :
    ∀ acc, (acc ++ p, x) ∈ withPrefixAux acc (p ++ x :: q) := by
  induction p with
  | nil => intro acc; simp [withPrefixAux]
  | cons a rest ih =>
    intro acc
    simp only [List.cons_append, withPrefixAux]
    exact List.mem_cons_of_mem _ (by simpa [List.append_assoc] using ih (acc ++ [a]))

private theorem fin_not_sent_of_pre_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {cfg : LocalConfig}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hEvOk : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hMaxIss : row.send.max = row.send.iss) :
    ∀ at', row.send.fin ≠ conn.Fin.Sent at' := by
  intro at' hfin
  have four : HasFourTuple row.state := by
    rcases hState with hs | hs <;> rw [hs] <;> trivial
  have hof := (hm.fin_sent_iff four).1 at' hfin
  have hph := hm.phase_eq
  rcases hState with hs | hs
  · simp only [rowPhase, hs, hMaxIss, Nat.lt_irrefl, ↓reduceIte] at hph
    have hpsNone : (peerSyn inc.proto).isSome = false := by
      unfold phase at hph
      cases hps : (peerSyn inc.proto).isSome
      · rfl
      · exfalso
        cases hest : established inc.agreed inc.proto <;> simp [hps, hest, hof] at hph
    have hNoSyns : ourSyns inc.proto = [] :=
      (hm.unsent_syn_no_syns four (congrArg UScalar.val hMaxIss)).1
    unfold ourFinSeq at hof
    obtain ⟨tx, hfind, _⟩ := Option.map_eq_some_iff.mp hof
    have htxMem : tx ∈ txs inc.proto := List.mem_of_find?_eq_some hfind
    have htxPred := List.find?_some hfind
    have hRstF : tx.seg.header.flags.rst = false := by
      cases hr : tx.seg.header.flags.rst <;> simp_all
    have hSynF : tx.seg.header.flags.syn = false := by
      cases hsy : tx.seg.header.flags.syn with
      | false => rfl
      | true =>
        exfalso
        have hmem : tx.seg ∈ ourSyns inc.proto := by
          unfold ourSyns
          rw [List.mem_filter]
          exact ⟨List.mem_map.mpr ⟨tx, htxMem, rfl⟩, hsy⟩
        rw [hNoSyns] at hmem; cases hmem
    have hEvMem : Event.sent tx ∈ inc.proto := by
      unfold txs at htxMem
      obtain ⟨ev, hev, hEq⟩ := List.mem_filterMap.mp htxMem
      cases ev with
      | sent t => cases hEq; exact hev
      | _ => cases hEq
    obtain ⟨p, q, hSplit⟩ := List.append_of_mem hEvMem
    have hPreMem : (p, Event.sent tx) ∈ withPrefix inc.proto := by
      rw [hSplit]; unfold withPrefix
      simpa using mem_withPrefixAux_split p q (.sent tx) []
    have hSendOk := (hEvOk (p, .sent tx) hPreMem).2.2.2.2.2.2
    have hSynced : synced inc.agreed p = true :=
      (hSendOk.2.1.2.2.2.2.2.2.1 hSynF hRstF).1
    have hpsP : (peerSyn p).isSome = true := by
      unfold synced phase established at hSynced
      cases hp : (peerSyn p).isSome
      · cases he : (ourSyns p).isEmpty <;> simp [hp, he] at hSynced
      · rfl
    obtain ⟨rx, hrx⟩ := Option.isSome_iff_exists.mp hpsP
    unfold peerSyn at hrx
    have hrxMem : rx ∈ rxs p := List.mem_of_find?_eq_some hrx
    have hrxPred := List.find?_some hrx
    have hrxMemAll : rx ∈ rxs inc.proto := by
      rw [hSplit]; unfold rxs; rw [List.filterMap_append]; exact List.mem_append_left _ hrxMem
    have hpsSome : (peerSyn inc.proto).isSome = true := by
      unfold peerSyn; rw [Option.isSome_iff_ne_none]; intro hnone
      exact absurd hrxPred (by simpa using List.find?_eq_none.mp hnone rx hrxMemAll)
    rw [hpsNone] at hpsSome; cases hpsSome
  · simp only [rowPhase, hs] at hph
    unfold phase at hph
    cases hps : (peerSyn inc.proto).isSome <;> cases hest : established inc.agreed inc.proto <;>
      simp [hps, hest, hof] at hph
    split at hph <;> cases hph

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

/-- The incarnation a row matches is its record's last: every earlier one has
ended (`Linked`, `ended_of_dropLast`), and a matched one has not (`not_ended`). -/
theorem last_of_matched {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hm : RowMatchesInc lwB lwE l nm row inc) (hmem : inc ∈ cs nm) :
    (cs nm).getLast? = some inc := by
  have hlinked := (reads.1 nm hm.in_names).2.1
  have hend := TcpLayerTopTimersTickFrameLog.ended_of_dropLast none (cs nm) hlinked
  have hne : cs nm ≠ [] := List.ne_nil_of_mem hmem
  rw [← List.dropLast_append_getLast hne] at hmem
  rcases List.mem_append.1 hmem with h | h
  · have h1 := hend inc h
    rw [hm.not_ended] at h1
    cases h1
  · rw [List.mem_singleton] at h
    rw [h]
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    simp

/-- `seat_syn_iss` (plus bumping `now` to `eff`) preserves `RowMatchesInc` via
`TcpLayerTopFrame.rowMatchesInc_row_step` when the unsent SYN row has clean
`ecn.reduced_until` and a send-buffer length within `U64.max - seq.LIMIT`. -/
theorem rmi_seat_syn_iss {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row seated : conn.Conn Bf Rn} {inc : Inc Msg}
    {start eff chosenAt : U64} {net : Network} {cfg : LocalConfig}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hShape : ShapeOk (entries inc.log))
    (hEvOk : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hUnaIss : row.send.una = row.send.iss)
    (hMaxIss : row.send.max = row.send.iss)
    (hStartLo : seq.CYCLE.val ≤ start.val) (hStartHi : start.val < seq.LIMIT.val - 1)
    (hNow : row.now.val ≤ eff.val)
    (hRed : row.ecn.reduced_until.val < seq.CYCLE.val)
    (hNoRed : lastReductionOffset inc.agreed (entries inc.log) = none)
    (hBuf : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val)
    (hPassive : row.state = .SynReceived →
      row.opened = conn.Opened.Passive ∨ row.reopen.from_tw = true)
    (hEq : seated = { row with
      now := eff,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := chosenAt,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold }) :
    RowMatchesInc lwB lwE l nm seated inc := by
  subst hEq
  have four : HasFourTuple row.state := by
    rcases hState with hs | hs <;> rw [hs] <;> trivial
  have hNotEst : established inc.agreed inc.proto = false := by
    have hph := hm.phase_eq
    cases he : established inc.agreed inc.proto with
    | false => rfl
    | true =>
      have hsync : phase inc.agreed inc.proto = .synchronized := by
        unfold phase; simp [he]
      have hph := hsync.symm.trans hm.phase_eq
      rcases hState with hs | hs
      · simp only [rowPhase, hs] at hph; split at hph <;> cases hph
      · simp only [rowPhase, hs] at hph; cases hph
  have hFinNotSent := fin_not_sent_of_pre_sync hm hEvOk hState hMaxIss
  have hTextBefore : textStart row = row.send.iss.val + 1 := by
    unfold textStart
    rw [hUnaIss]
    simp
  have hTextAfter : textStart
      ({ row with
        now := eff,
        incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := conn.Isn.Seated,
        incarnation.isn_chosen_at := chosenAt,
        incarnation.send_cold :=
          if row.incarnation.send_cold.urgent_active then
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add
                (core.num.U64.saturating_add start 1#u64)
                (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                  (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
          else row.incarnation.send_cold } : conn.Conn Bf Rn) =
      start.val + 1 := by
    unfold textStart; simp
  have hSentNew0 : sentNew inc.agreed (entries inc.log) = 0 := by
    have hw := hm.written_eq four
    have hs := (hm.send_buf_bytes four).1
    cases hf : row.send.fin with
    | Sent at' => exact (hFinNotSent at' hf).elim
    | None =>
      simp only [hTextBefore, hf, Nat.sub_zero] at hs
      rw [hTextBefore, hMaxIss, written_eq_sendStream_length] at hw
      omega
    | Queued =>
      simp only [hTextBefore, hf, Nat.sub_zero] at hs
      rw [hTextBefore, hMaxIss, written_eq_sendStream_length] at hw
      omega
  refine TcpLayerTopFrame.rowMatchesInc_row_step hm
    [.sendIss, .sendUna, .sendNext, .sendMax, .sendWl, .sendColdUrgent, .congestion, .now]
    (fun p hp => by
      cases p <;> first
        | exact absurd (by decide) hp
        | (try cases row.incarnation.send_cold.urgent_active) <;>
          simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer])
    ?_
  intro f hf; cases f <;> first | exact absurd hf (by decide) | clear hf
  case sent_le_now =>
    intro t ht
    exact (hm.sent_le_now t (hNow.trans ht)).trans (hm.sent_le_now eff.val hNow).symm
  case snd_sync =>
    intro _ hlt; exact (Nat.lt_irrefl _ hlt).elim
  case unsent_syn_no_syns =>
    -- The seat sets SND.WL2 = ISS = start; the peer's SYN, if any, is passive
    -- (`IsnDuePassive`; none in SYN-SENT), so its initial WL2 is the new ISS.
    intro hft _
    obtain ⟨h1, h2, h3⟩ := hm.unsent_syn_no_syns hft (congrArg UScalar.val hMaxIss)
    refine ⟨h1, h2, fun p hp hw => ?_⟩
    obtain ⟨w1, _, w3⟩ := h3 p hp hw
    have hact : p.d.activeOpen = false := by
      rcases hState with hs | hs
      · rw [TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hs hm] at hp; cases hp
      · have hpo := (hm.syn_recv_passive hs).2 (hPassive hs)
        unfold passiveOpen at hpo
        rw [hp] at hpo
        simpa using hpo
    refine ⟨w1, ?_, w3⟩
    simp [initialWl2, hact]
  case ts_sync =>
    intro hft hst
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hm.ts_sync hft hst
    have hts : (if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold).ts_bytes = row.incarnation.send_cold.ts_bytes ∧
        (if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold).ts_bytes_at = row.incarnation.send_cold.ts_bytes_at := by
      cases row.incarnation.send_cold.urgent_active <;> exact ⟨rfl, rfl⟩
    refine ⟨p1, ?_, ?_, p4, ?_, ?_, fun tc htc => ?_⟩
    · simpa [conn.Conn.send_cold, hts.1] using p2
    · simpa [conn.Conn.send_cold, hts.2] using p3.trans hNow
    · simpa [conn.Conn.send_cold, hts.1, hts.2] using p5
    · simpa [conn.Conn.send_cold, hts.2] using p6
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
      exact ⟨q1, q2, q3, fun hv => Nat.lt_of_lt_of_le (q4 hv) (Nat.sub_le_sub_right hNow _), q5, q6⟩
  case cong_sync =>
    intro _ hest; rw [hNotEst] at hest; cases hest
  case cubic_sync =>
    intro _ _ active
    have notTimeWait : row.state ≠ .TimeWait := by
      rcases hState with state | state <;> simp [state]
    have established := (hm.cubic_sync four notTimeWait active).1
    rw [hNotEst] at established
    cases established
  case ecn_sync =>
    intro hft
    obtain ⟨e1, e2, e3, e4, e5, e6, _, e9, _⟩ := hm.ecn_sync hft
    -- No FIN is sent before the handshake: the data end is the seated SND.MAX.
    have hde : (TcpLayerTier1.eceDataEnd { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start }).val = start.val := by
      rw [TcpLayerTier1.eceDataEnd_of_not_sent (send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start }) hFinNotSent]
    refine ⟨e1, e2, e3, e4, e5, e6, ?_, e9, ?_, ?_, ?_⟩
    · intro hbad
      change start.val < row.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start }).val ≤
          row.ecn.reduced_until.val at hbad
      rw [hde] at hbad
      omega
    · intro hbad
      exfalso
      change start.val < row.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start }).val ≤
          row.ecn.reduced_until.val at hbad
      rw [hde] at hbad
      omega
    · change row.ecn.reduced_until.val ≤ max start.val (start.val + 1)
      exact (show row.ecn.reduced_until.val ≤ start.val by omega).trans (Nat.le_max_left _ _)
    · -- No reduction is logged before the first SYN goes out.
      intro _ off hoff
      rw [hNoRed] at hoff
      cases hoff
  case owed_sync =>
    intro hft r hr
    rcases hm.owed_sync hft r hr with h1 | ⟨-, -, -, -, -, hlt⟩ | ⟨h3, _⟩
    · exact Or.inl h1
    · exact absurd (congrArg UScalar.val hUnaIss) (by omega)
    · exact Or.inr (Or.inr ⟨h3, rfl⟩)
  case syn_unacked_no_text =>
    intro _ _ hfw
    rcases hState with hs | hs <;> rw [hs] at hfw <;> cases hfw
  case syn_unacked_fin_sent =>
    intro _ _ hfw
    rcases hState with hs | hs <;> rw [hs] at hfw <;> rcases hfw with h | h <;> cases h
  case syn_ack_peer_sync =>
    intro hft hs _; exact hm.syn_ack_peer_sync hft hs hUnaIss
  case syn_unacked_syn_acks =>
    intro hft _ hns hnc; exact hm.syn_unacked_syn_acks hft hUnaIss hns hnc
  case syn_ack_ts_offer =>
    intro hft _ hns hnc; exact hm.syn_ack_ts_offer hft hUnaIss hns hnc
  case ecn_setup_syn_ack =>
    intro hft hecn _; exact hm.ecn_setup_syn_ack hft hecn hUnaIss
  case urgent_sync =>
    intro hft
    have hu := hm.urgent_sync hft
    dsimp only [TcpLayerTopFrame.Fld.holds]
    cases hopt : urgentEndOffset (entries inc.log) with
    | none =>
      rw [hopt] at hu
      have huf : row.incarnation.send_cold.urgent_active = false := hu
      simp only [conn.Conn.send_cold, huf, Bool.false_eq_true, ↓reduceIte]
    | some off =>
      rw [hopt] at hu
      cases hact : row.incarnation.send_cold.urgent_active with
      | false =>
        simp only [conn.Conn.send_cold, hact, Bool.false_eq_true, ↓reduceIte]
        exact ⟨False.elim, by simpa [hact] using hu.2⟩
      | true =>
        have hu1 : row.incarnation.send_cold.urgent.val = row.incarnation.send.iss.val + 1 + off :=
          hu.1 hact
        have hwritten : written (entries inc.log) = row.send_buffer.len.val := by
          obtain ⟨hlen, _⟩ := hm.send_buf_bytes hft
          have htext : textStart row = row.send.iss.val + 1 := by
            unfold textStart
            rw [congrArg UScalar.val hUnaIss]
            omega
          unfold written
          rw [hlen, htext, Nat.sub_self, Nat.zero_sub, Nat.zero_add]
        have hoff_le_buf : off ≤ row.send_buffer.len.val :=
          (urgentEndOffset_le_written (entries inc.log) off hopt).trans_eq hwritten
        have hu64max : U64.max = 18446744073709551615 := by
          rw [U64.max_def]; simp [U64.numBits, UScalarTy.numBits]
        have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
        have hoff_le : seq.LIMIT.val + off ≤ U64.max := by omega
        simp only [conn.Conn.send_cold, hact, ↓reduceIte]
        refine ⟨fun _ => ?_, by simpa [hact] using hu.2⟩
        have hsat_sub : ∀ a b : U64, (core.num.U64.saturating_sub a b).val = a.val - b.val := by
          intro a b
          simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.hBounds)
        have hfar : seq.FAR.val = U64.max := by
          have h1 : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR core.num.U64.MAX; rfl
          omega
        have hsub : (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
            (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)).val = off := by
          rw [hsat_sub, TcpLayerTopTimersTickRow.u64_sat_add_val, hfar]
          have h1 : row.incarnation.send.iss.val + 1 ≤ U64.max := by
            have : row.incarnation.send_cold.urgent.val ≤ U64.max := by scalar_tac
            omega
          rw [show (1#u64).val = 1 from rfl, Nat.min_eq_left h1, hu1]
          omega
        rw [TcpLayerTopTimersTickRow.u64_sat_add_val, TcpLayerTopTimersTickRow.u64_sat_add_val, hsub, hfar]
        have hs1 : start.val + 1 ≤ U64.max := by omega
        rw [show (1#u64).val = 1 from rfl, Nat.min_eq_left hs1]
        exact Nat.min_eq_left (by omega)
  case phase_eq =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    have hph := hm.phase_eq
    rcases hState with hs | hs
    · simp only [rowPhase, hs, hMaxIss, Nat.lt_irrefl, ↓reduceIte] at hph ⊢
      exact hph
    · simp only [rowPhase, hs] at hph ⊢
      exact hph
  case syn_probe_unanswered =>
    intro hft _
    exact hm.syn_probe_unanswered hft hUnaIss
  case tw_una_max =>
    intro htw
    rcases hState with hs | hs <;> rw [hs] at htw <;> cases htw
  case probe_at_sync =>
    have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync hState
    exact TcpLayerTopFrame.probeAt_far hfar
  case retrans_sync =>
    intro _ hlt; exact (Nat.lt_irrefl _ hlt).elim
  case retrans_timer_ge_lastSend =>
    intro _ _ hlt; exact (Nat.lt_irrefl _ hlt).elim
  case karn_sync =>
    intro hft
    obtain ⟨ka, _⟩ := hm.karn_sync hft
    have noAct : row.karn.active = true → False := by
      intro hact
      obtain ⟨h1, h2, _⟩ := ka hact
      have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
      omega
    exact ⟨fun hact => (noAct hact).elim,
      fun _ _ _ _ _ _ _ _ _ y hy1 hy2 => by exact (Nat.not_lt.mpr hy1 hy2).elim,
      fun hact => (noAct hact).elim⟩
  case sent_before =>
    intro _ y hy1 _
    rw [hTextAfter] at hy1
    have hnil := sentOctets_nil_of_sentNew_zero inc.agreed (entries inc.log) hShape hSentNew0
    have hsb : sentBefore inc.agreed inc.proto (UInt32.ofNat y) = false := by
      unfold sentBefore; rw [show inc.proto = proj (entries inc.log) from rfl, hnil]; rfl
    rw [hsb]
    change false = decide (y < start.val)
    symm; exact decide_eq_false (by omega)
  case written_eq =>
    intro hft
    have hw := hm.written_eq hft
    rw [hTextBefore, hMaxIss] at hw
    rw [hTextAfter]
    change written (entries inc.log) = sentNew inc.agreed (entries inc.log) +
      (start.val + 1 + row.send_buffer.len.val - max start.val (start.val + 1))
    omega
  case send_buf_bytes =>
    intro hft
    have hs := hm.send_buf_bytes hft
    have h0 : ∀ n : Nat, max n (n + 1) - (n + 1) = 0 := fun n => by omega
    dsimp only [TcpLayerTopFrame.Fld.holds]
    unfold textStart at hs ⊢
    cases hf : row.send.fin with
    | Sent at' => exact (hFinNotSent at' hf).elim
    | None =>
      simp only [hUnaIss, hf, h0, Nat.zero_sub] at hs ⊢
      exact hs
    | Queued =>
      simp only [hUnaIss, hf, h0, Nat.zero_sub] at hs ⊢
      exact hs

/-- `seat_syn_iss` + `now := eff` preserves `SlotInv`. -/
theorem slotInv_seat_syn_iss {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row seated : conn.Conn Bf Rn}
    {start eff : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (h : SlotInv laws config key cs l clk ro ao i row)
    (hOwes : row.owes = true)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hMaxIss : row.send.max = row.send.iss)
    (hStartLo : seq.CYCLE.val ≤ start.val) (hStartHi : start.val < seq.LIMIT.val - 1)
    (hDue : row.incarnation.isn = conn.Isn.Due) (hStartCy : start.val < seq.CYCLE.val + seq.CYCLE.val)
    (hClk : clk.val ≤ eff.val)
    (hRed : row.ecn.reduced_until.val < seq.CYCLE.val)
    (hNoRed : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      lastReductionOffset inc.agreed (entries inc.log) = none)
    (hUrg : ∀ (_inc : Inc Msg), row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val)
    (hReopen : row.reopen.from_tw = true →
      lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat start.val) = true)
    (hPassive : row.state = .SynReceived →
      row.opened = conn.Opened.Passive ∨ row.reopen.from_tw = true)
    (hEq : seated = { row with
      now := eff,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := eff,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold })
    (hFresh : row.reopen.from_tw = false → FreshIssSelected key seated) :
    SlotInv laws config key cs l eff ro ao i seated := by
  have four : HasFourTuple row.state := by
    rcases hState with hs | hs <;> rw [hs] <;> trivial
  have hUnaIss : row.send.una = row.send.iss := (h.syn_una_iss_sync four).1 hState
  have hNow : row.now.val ≤ eff.val := h.row_now_le.trans hClk
  have hback : ∀ inc, ActiveAt laws cs l i seated inc → ActiveAt laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha (by rw [hEq]) (by rw [hEq])
  have hframe : ∀ inc, ActiveAt laws cs l i row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i seated) seated inc := by
    intro inc ha
    have hmem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? ha.2.1
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ ha.2.2.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [show slotRecordId i seated = slotRecordId i row by simp [slotRecordId, hEq]]
    exact rmi_seat_syn_iss ha.2.2 trace.1 trace.events_ok
      hState hUnaIss hMaxIss hStartLo hStartHi hNow hRed (hNoRed inc ha.2.1) (hUrg inc) hPassive hEq
  have rd : RowReadyOrDeferred seated := Or.inl (by rw [hEq]; exact hOwes)
  have hSack : TcpLayerSackInv.SackBoardInv (runsLaw laws) seated := by
    have hS := h.slot_wf.sack_board
    have bounds := h.slot_wf.connected
    obtain ⟨hLenLe, hApart, hWithin⟩ := hS
    have hBoardNil : TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len = [] := by
      cases hbd : TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len with
      | nil => rfl
      | cons x xs =>
        exfalso
        have hlt : x.1 < x.2 := by
          rw [hbd] at hApart
          cases xs with
          | nil => exact hApart
          | cons _ _ => exact hApart.1
        have hmem : x ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len := by
          rw [hbd]; exact List.mem_cons_self ..
        have ⟨hlo, hhi⟩ := hWithin x hmem
        have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
        change row.send.una.val + 1 ≤ x.1 at hlo
        change x.2 ≤ row.send.max.val at hhi
        omega
    refine ⟨by rw [hEq]; exact hLenLe, ?_, ?_⟩
    · rw [hEq]; exact hApart
    · intro x hx
      rw [hEq] at hx
      change x ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len at hx
      rw [hBoardNil] at hx; cases hx
  have hCold : ColdMaskSound seated := by
    have hc := h.cold_mask_sound
    unfold ColdMaskSound at hc ⊢
    rcases hc with ⟨c1, c2⟩
    refine ⟨?_, ?_⟩
    · intro htx
      rw [hEq]; apply c1
      unfold coldTx at htx ⊢
      rw [hEq] at htx
      dsimp only [conn.Conn.send_cold] at htx
      cases hua : row.incarnation.send_cold.urgent_active
      · simp only [hua, Bool.false_eq_true, ↓reduceIte] at htx; exact htx
      · simp [hua]
    · intro hrx
      rw [hEq]; apply c2
      unfold coldRx at hrx ⊢
      rw [hEq] at hrx
      dsimp only [conn.Conn.send_cold] at hrx
      cases hua : row.incarnation.send_cold.urgent_active
      · simp only [hua, Bool.false_eq_true, ↓reduceIte] at hrx; exact hrx
      · simp [hua]
  subst hEq
  refine
    { row_now_le := Nat.le_refl _
      row_ecn_hold_clock := h.row_ecn_hold_clock.clock_mono hClk
      row_fresh_isn := fun f _ _ => ⟨hFresh f, Nat.le_refl _⟩
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := hCold
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      syn_una_iss_sync := fun _ => ⟨fun _ => rfl, fun _ => hState.imp id Or.inl⟩
      ts_offset_sync := fun hft => by
        dsimp only [conn.Conn.send_cold]
        cases row.incarnation.send_cold.urgent_active <;> exact h.ts_offset_sync hft
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := ?_
      send_max_le_buf := ?_
      slot_wf := ?_
      reopen_saved_sync := ?_
      rto_floor := ?_
      persist_floor := ?_
      persist_at_una := fun _ _ _ => Or.inl rfl
      time_wait_exact := fun _ _ htw => by rcases hState with hs | hs <;> rw [hs] at htw <;> cases htw
      time_wait_only := h.time_wait_only
      user_timeout_valid := fun hne => by
        obtain ⟨u1, u2, u3⟩ := h.user_timeout_valid hne
        refine ⟨u1, u2, ?_⟩
        rcases u3 with hlt | hka
        · have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
          omega
        · exact Or.inr hka
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun _ _ _ => rd
      active_open_syn_due := fun _ _ _ _ => Or.inl rd
      ack_deadline_armed := ?_
      unacked_rto_armed := fun inc t0 active hout => by
        have hlt := (h.unacked_rto_armed inc t0 (hback inc active) hout).1
        have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
        omega
      unacked_retransmit_armed := fun _ _ hlt => (Nat.lt_irrefl start.val hlt).elim
      zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl rd, fun _ => Or.inl rd⟩
      fin_queued_progress := fun _ _ _ => Or.inl rd
      fin_queued_ready := fun _ _ _ _ _ _ => rd
      unsent_progress := fun _ _ _ _ _ _ => Or.inl rd
      pending_reset_tracked := fun _ => hOwes
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  · refine ⟨h.pre_sync_clean.1, h.pre_sync_clean.2.1, fun hss => ?_⟩
    obtain ⟨p1, p2, _, p4, p5⟩ := h.pre_sync_clean.2.2 hss
    exact ⟨p1, p2, Nat.le_succ _, p4, p5⟩
  · intro _
    unfold textStart; dsimp only; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, _, _, bounds⟩ := h.slot_wf
    refine { h.slot_wf with
        sack_board := hSack
        closed := fun hc => (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four hc).elim
        listener := fun hl => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four hl).elim
        connected := ?_ }
    intro ft
    obtain ⟨b1, _, _, _, _, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, _, a28, a29,
      inc, last, matched, generation⟩ := bounds ft
    have hact : ActiveAt laws cs l i row inc :=
      ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, last, matched⟩
    have hmem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? last
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hfinNotSent := fin_not_sent_of_pre_sync matched trace.events_ok hState hMaxIss
    refine ⟨hStartLo, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      by dsimp only [conn.Conn.send]; omega,
      ⟨room_span_le _ (by dsimp only [conn.Conn.send]; omega),
        sendCeil_seat a6.2 hDue b1 hUnaIss hStartCy rfl rfl rfl rfl rfl hfinNotSent⟩,
      a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      a21.trans hNow, a22.trans hNow, a23.trans hNow, a24.trans hNow, a25,
      (by
        unfold TcpLayerTopInv.CongestionWf at a26 ⊢
        exact ⟨a26.1, hStartLo, Nat.lt_of_lt_of_le hStartHi (Nat.sub_le _ _)⟩),
      fun at' hfs => (hfinNotSent at' hfs).elim, a28, a29.imp_right (fun old => old.trans hNow),
      inc, last, hframe inc hact, generation⟩
  · intro inc active reopened
    obtain ⟨state, start', saved, pre, prev, found, history, body, -⟩ :=
      h.reopen_saved_sync inc (hback inc active) reopened
    exact ⟨state, start', saved, pre, prev, found, history,
      TcpLayerTopTimersTickSlot.reopenBody_now_mono body hNow, Or.inr (hReopen reopened)⟩
  · intro inc active finite
    obtain ⟨at_, before, floor⟩ := h.rto_floor inc (hback inc active) finite
    exact ⟨at_, before.trans hNow, floor⟩
  · intro inc active finite
    obtain ⟨at_, before, floor⟩ := h.persist_floor inc (hback inc active) finite
    exact ⟨at_, before.trans hNow, floor⟩
  · intro finite
    obtain ⟨helig, at_, before, bound⟩ := h.idle_positive_and_eligible finite
    refine ⟨?_, at_, before.trans hNow, bound⟩
    obtain ⟨hon, hka | hut⟩ := helig
    · exact ⟨hon, Or.inl ⟨hka.1, hka.2.1, hka.2.2.1, hka.2.2.2.1, rfl⟩⟩
    · refine ⟨hon, Or.inr ⟨hut.1, hut.2.1, hut.2.2.1, ?_, ?_⟩⟩
      · rintro ⟨_, _, hne⟩; exact hne rfl
      · rcases hut.2.2.2.2 with hlt | hka
        · have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
          omega
        · exact Or.inr hka
  · obtain ⟨i1, i2, i3, i4, i5⟩ := h.idle_deadlines_exact
    refine ⟨i1, i2, i3, fun hon => ?_,
      KaOwedDue.frame_send i5 rfl (fun _ => by rw [hMaxIss, hUnaIss]) rfl rfl rfl rfl hNow⟩
    obtain ⟨ika, iut⟩ := i4 hon
    refine ⟨?_, ?_⟩
    · rw [ika]; unfold keepAliveDeadline
      rcases hState with hs | hs <;> simp [hs]
    · rw [iut]; unfold userTimeoutDeadline
      rcases hState with hs | hs <;> simp [hs, hUnaIss, hMaxIss, Nat.lt_irrefl]
  · intro inc idx rx active received needed unanswered
    obtain ⟨closed, listen, syn, armed⟩ :=
      h.ack_deadline_armed inc idx rx (hback inc active) received needed unanswered
    refine ⟨closed, listen, syn, ?_⟩
    rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
    · exact Or.inl ⟨ack, hOwes⟩
    · exact Or.inl ⟨ack, hOwes⟩
    · exact Or.inr (Or.inr timer)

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

/-- Clearing `owes` and arming `persist` on `Planned.Held` preserves `SlotInv`. -/
theorem slotInv_held {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {persist wake : U64}
    (rows : RowsInv mem laws config key s cs l)
    (h : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed i row)
    (slot : SlotSome mem s i row)
    (noReset : row.reset = .None)
    (held : TcpLayerTopTimersWake.planOf mem row = ok .Held)
    (settled : wake.val = min row.timers.retransmit.val
      (min row.timers.ack.val (min row.timers.time_wait.val (min persist.val row.timers.idle.val))))
    (pFloor : persist ≠ seq.FAR → ∃ armedAt, armedAt ≤ s.clock.val ∧
      min (armedAt + 1) seq.FAR.val ≤ persist.val)
    (pArmed : row.send.max = row.send.una ∧
      0 < row.send_buffer.len.val - (row.send.next.val - row.send.una.val) ∧
      ¬ TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist row →
      persist ≠ seq.FAR ∨ (row.ecn.timer_hold = true ∧ row.timers.retransmit = seq.FAR) ∨
        seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val)
    (pWake : PersistWake s.clock
      { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } })
    (rmiKeep : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row)
        { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } inc)
    (rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val) :
    SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed i
      { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } := by
  let after : conn.Conn Bf Rn :=
    { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
  obtain ⟨notClosed, notListen, notSyn, notTimeWait, four⟩ := plan_held_four_tuple mem row held
  have hback : ∀ inc, ActiveAt laws cs l i after inc → ActiveAt laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  have nextBounds : row.send.una.val ≤ row.send.next.val ∧ row.send.next.val ≤ row.send.max.val := by
    have bounds := h.slot_wf.connected
    obtain ⟨_, _, una, mx, _⟩ := bounds four
    exact ⟨una, mx⟩
  have nextUna : row.send.una = row.send.max → row.send.next = row.send.una := by
    intro same
    have : row.send.una.val = row.send.max.val := congrArg UScalar.val same
    exact UScalar.eq_of_val_eq (by omega)
  have bufPos : 0 < row.send_buffer.len.val :=
    TcpLayerTopTimersPlan.plan_held_buffer_positive mem laws config key rows slot held
  have retransmitProgress (outstanding : row.send.una.val < row.send.max.val) :
      RowReadyOrDeferred after ∨ row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock after s.clock := by
    cases hhold : row.ecn.timer_hold
    · exact (rto four hhold outstanding).imp Or.inr (fun armed => armed.imp id Or.inl)
    · by_cases far : row.timers.retransmit = seq.FAR
      · exact Or.inr (Or.inr (h.row_ecn_hold_clock.rto_progress four notTimeWait hhold far))
      · exact Or.inr (Or.inl far)
  -- An open-window persist timer stays stopped under an ECN hold (`arm_persist`):
  -- the hold, ended by the retransmission timer, serves the queued output.
  have persistProgress (same : row.send.max = row.send.una) (buffered : 0 < row.send_buffer.len.val) :
      RowReadyOrDeferred after ∨ QueuedOutputTimer after s.clock := by
    by_cases blocked : TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist row
    · unfold TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist at blocked
      exact Or.inr (Or.inl (Or.inr blocked.1))
    · have e : row.send.next = row.send.una := nextUna same.symm
      rcases pArmed ⟨same, by simpa [e] using buffered, blocked⟩ with p | ⟨hh, _⟩ | near
      · exact Or.inr (Or.inl (Or.inl p))
      · exact Or.inr (Or.inl (Or.inr hh))
      · exact Or.inr (Or.inr near)
  -- A zero window advertised by the peer is the native zero window, so the
  -- hold does not stop the persist timer there.
  have notBlockedOfZero {inc : Inc Msg} {b : UInt32} (live : ActiveAt laws cs l i row inc)
      (zero : TcpProtoSpec.peerAckWindow inc.agreed inc.proto = some (b, 0)) :
      ¬ TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist row := by
    intro blocked
    unfold TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist at blocked
    have bounds := h.slot_wf.connected
    obtain ⟨_, issUna, unaNext, nextMax, _⟩ := bounds four
    by_cases issued : row.send.iss.val < row.send.max.val
    · exact blocked.2 (TcpLayerTopTimersRtoRfc.send_window_zero_of_peerAckWindow_zero
        live.2.2 four notTimeWait issued zero)
    · have unsent : row.send.max.val = row.send.iss.val := by omega
      have initial := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil inc.agreed inc.proto
        (live.2.2.unsent_syn_no_syns four unsent).1
      unfold TcpProtoSpec.peerAckWindow at zero
      rw [initial] at zero
      simp [TcpProtoSpec.SndState.init] at zero
  refine
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := h.row_ecn_hold_clock
      row_fresh_isn := h.row_fresh_isn
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ?_
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun _ _ finite => by
        obtain ⟨armedAt, _, hfl⟩ := pFloor finite
        exact ⟨min armedAt row.now.val, Nat.min_le_right _ _,
          (Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans (Nat.add_le_add_right (Nat.min_le_left _ _) 1),
            Nat.min_le_right _ _⟩).trans hfl⟩
      persist_at_una := fun _ _ => pWake
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := settled
      owed_conn_replies := fun inc ha owed =>
        (owed (TcpLayerTopTimersProgress.plan_held_no_reply mem (hback inc ha).2.2 held).2).elim
      active_open_syn_due := fun _ _ hs _ => (notSyn hs).elim
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨closed, listen, syn, armed⟩ := h.ack_deadline_armed inc idx rx (hback inc ha) hrx hn hno
        have noAck := (TcpLayerTopTimersProgress.plan_held_no_reply mem (hback inc ha).2.2 held).1
        refine ⟨closed, listen, syn, ?_⟩
        rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
        · rw [noAck] at ack; cases ack
        · rw [noAck] at ack; cases ack
        · exact Or.inr (Or.inr timer)
      unacked_rto_armed := fun inc t0 ha ht0 => by
        have live := hback inc ha
        have outstanding := (h.unacked_rto_armed inc t0 live ht0).1
        exact ⟨outstanding, retransmitProgress outstanding⟩
      unacked_retransmit_armed := fun inc ha hlt => by
        rcases h.unacked_retransmit_armed inc (hback inc ha) hlt with a | b | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr d)
      zwp_armed := fun inc _ ha zero buffered =>
        ⟨fun same => by
            -- The persist timer runs only with nothing in flight (SND.MAX = SND.UNA);
            -- after an RTO reset (SND.NXT = SND.UNA < SND.MAX) the retransmission timer serves.
            by_cases mx : row.send.max = row.send.una
            · rcases pArmed ⟨mx, by
                have e : row.send.next = row.send.una := same.symm
                simpa [e] using buffered,
                notBlockedOfZero (hback inc ha) zero⟩ with p | ⟨hh, far⟩ | near
              · exact Or.inr (Or.inl p)
              · exact Or.inr (Or.inr (Or.inr (h.row_ecn_hold_clock.rto_progress four notTimeWait hh far)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl near)))
            · have lt : row.send.una.val < row.send.max.val := by
                have : row.send.max.val ≠ row.send.una.val := fun e => mx (UScalar.eq_of_val_eq e)
                have := nextBounds.1
                have := nextBounds.2
                omega
              rcases retransmitProgress lt with r | r | r
              · exact Or.inl r
              · exact Or.inr (Or.inr (Or.inl ⟨lt, r⟩))
              · exact Or.inr (Or.inr (Or.inr r)),
         fun outstanding => retransmitProgress (Nat.lt_of_lt_of_le outstanding nextBounds.2)⟩
      fin_queued_progress := fun _ _ _ => by
        by_cases outstanding : row.send.una.val < row.send.max.val
        · exact Or.inr (Or.inl outstanding)
        · have same : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
          exact (persistProgress same.symm bufPos).imp id Or.inr
      fin_queued_ready := TcpLayerTopTimersProgress.held_fin_queued_ready mem rows slot held persist wake
      unsent_progress := fun _ _ _ _ buffered same => persistProgress same.symm buffered
      pending_reset_tracked := fun reset => (reset noReset).elim
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  have h1 := h.slot_wf.recv_ring
  have h2 := h.slot_wf.send_ring
  have bounds := h.slot_wf.connected
  refine { h.slot_wf with
      closed := fun hc => (notClosed hc).elim
      listener := fun hl => (notListen hl).elim
      connected := ?_ }
  intro ft
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, matched, generation⟩ := bounds ft
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, rmiKeep inc matched, generation⟩

/-! ## 5. Retransmission-denied no-ACK fallback (`slotInv_denied_no_ack`) -/

/-- Clearing `owes`, `resend`, and any reached `persist` deadline after a denied
retransmission with no owed ACK preserves `SlotInv`. Outside SYN-SENT a
<SYN,ACK> the log owes is owed with an ACK once our SYN has gone (`synAckAck`,
`TcpLayerTopRowReads.SynAckAckOwed`), and this branch owes none.
`active_open_syn_due` and `zwp_armed` need no premise: the retransmit timer that
stays armed over the flight discharges them. -/
theorem slotInv_denied_no_ack {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {wake : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (h : SlotInv laws config key cs l clk ro ao i row)
    (noReset : row.reset = .None)
    (four : HasFourTuple row.state)
    (unaLtMax : row.send.una.val < row.send.max.val)
    (noAck : row.state ≠ .Closed → row.state ≠ .Listen → row.state ≠ .SynSent → row.ack_owed = false)
    (whenReached : row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val →
      wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min seq.FAR.val row.timers.idle.val))))
    (whenNotReached : ¬ (row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val) →
      wake = row.timers.wake)
    (rmiKeep : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row)
        { row with
          owes := false,
          incarnation.resend := .No,
          incarnation.timers := { row.timers with
            persist := if row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val
              then seq.FAR else row.timers.persist,
            wake := wake } } inc)
    (rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val)
    (synUnheld : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      row.state = .SynSent → row.ecn.timer_hold = false)
    (synAckAck : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      (row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing) →
      row.send.una = row.send.iss → Reply.synAck ∈ owedReplies inc.agreed inc.proto →
      row.send.max = row.send.iss ∨ row.ack_owed = true) :
    let reached : Prop := row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val
    SlotInv laws config key cs l clk ro ao i
      { row with
        owes := false,
        incarnation.resend := .No,
        incarnation.timers := { row.timers with
          persist := if reached then seq.FAR else row.timers.persist,
          wake := wake } } := by
  dsimp only
  let reached : Prop := row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val
  let after : conn.Conn Bf Rn :=
    { row with
      owes := false,
      incarnation.resend := .No,
      incarnation.timers := { row.timers with
        persist := if reached then seq.FAR else row.timers.persist,
        wake := wake } }
  have notClosed := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have notListen := TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four
  have hback : ∀ inc, ActiveAt laws cs l i after inc → ActiveAt laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  have persistKept : after.timers.persist ≠ seq.FAR → after.timers.persist = row.timers.persist := by
    intro finite
    dsimp only [after] at finite ⊢
    by_cases hit : reached
    · simp only [ite_eq_left hit] at finite; exact (finite rfl).elim
    · simp only [ite_eq_right hit]
  have settled : after.timers.wake.val = min after.timers.retransmit.val
      (min after.timers.ack.val (min after.timers.time_wait.val
        (min after.timers.persist.val after.timers.idle.val))) := by
    dsimp only [after]
    by_cases hit : reached
    · simpa [hit] using whenReached hit
    · simpa only [hit, ↓reduceIte, whenNotReached hit] using h.timers_wake_eq
  have retransmitProgress {inc : Inc Msg} (live : ActiveAt laws cs l i row inc) :
      RowReadyOrDeferred after ∨ row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock after clk := by
    cases hhold : row.ecn.timer_hold
    · exact (rto four hhold unaLtMax).imp Or.inr (fun armed => armed.imp id Or.inl)
    · by_cases far : row.timers.retransmit = seq.FAR
      · have notTw : row.state ≠ .TimeWait := fun tw =>
          (Nat.ne_of_lt unaLtMax) (congrArg UScalar.val (live.2.2.tw_una_max tw))
        exact Or.inr (Or.inr (h.row_ecn_hold_clock.rto_progress four notTw hhold far))
      · exact Or.inr (Or.inl far)
  refine
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := h.row_ecn_hold_clock
      row_fresh_isn := h.row_fresh_isn
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ?_
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun inc ha finite => by
        have kept := persistKept finite
        obtain ⟨at_, before, fl⟩ := h.persist_floor inc (hback inc ha) (by rw [← kept]; exact finite)
        exact ⟨at_, before, by rw [kept]; exact fl⟩
      persist_at_una := fun inc ha finite => by
        have kept := persistKept finite
        exact (h.persist_at_una inc (hback inc ha) (by rw [← kept]; exact finite)).imp_right
          fun ⟨st, bd⟩ => ⟨st, by rw [kept]; exact bd⟩
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := settled
      owed_conn_replies := fun inc ha owed => by
        by_cases hdef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
        · exfalso
          have live := hback inc ha
          by_cases hss : row.state = .SynSent
          · have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss live.2.2
            have member := List.mem_of_getLast? live.2.1
            obtain ⟨net, _, _, trace⟩ :=
              (reads.1 (slotRecordId i row) live.2.2.in_names).2.2.2.2.2.2.2.2 inc member
            obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := trace.2.2.2.2.1
            cases replies : owedReplies inc.agreed inc.proto with
            | nil => exact owed replies
            | cons reply rest =>
              have inReplies : reply ∈ owedReplies inc.agreed inc.proto := by rw [replies]; simp
              obtain ⟨reset, rfl⟩ := TcpLayerTopHandshakeSynSentOwed.owedReplies_rst_of_peerSyn_none
                net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto events noPeer reply inReplies
              exact live.2.2.no_owed_rst reset inReplies
          · have hnoAck := noAck notClosed notListen hss
            cases replies : owedReplies inc.agreed inc.proto with
            | nil => exact owed replies
            | cons reply _ =>
              have member : reply ∈ owedReplies inc.agreed inc.proto := by rw [replies]; simp
              rcases live.2.2.owed_sync four reply member with ⟨_, _, ack, _⟩ | ⟨_, ack, -⟩ | ⟨isSynAck, init⟩
              · rw [hnoAck] at ack; cases ack
              · rw [hnoAck] at ack; cases ack
              · rw [isSynAck] at member
                have bounds := h.slot_wf.connected
                obtain ⟨_, issUna, unaNext, _⟩ := bounds four
                have hui : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by
                  have hv := congrArg UScalar.val init
                  omega)
                have hst : row.state = .SynReceived ∨ row.state = .FinWait1 ∨
                    row.state = .Closing := by
                  rcases (h.syn_una_iss_sync four).2 hui with st | st
                  · exact absurd st hss
                  · exact st
                rcases synAckAck inc live.2.1 hst hui member with sent | ack
                · have hv := congrArg UScalar.val sent
                  omega
                · rw [hnoAck] at ack; cases ack
        · exact Or.inr hdef
      active_open_syn_due := fun inc ha syn _ =>
        (rto four (synUnheld inc (hback inc ha).2.1 syn) unaLtMax).imp
          (fun deferred => Or.inr deferred) (fun armed => ⟨unaLtMax, armed⟩)
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨closed, listen, syn, armed⟩ := h.ack_deadline_armed inc idx rx (hback inc ha) hrx hn hno
        have hnoAck := noAck closed listen syn
        refine ⟨closed, listen, syn, ?_⟩
        rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
        · rw [hnoAck] at ack; cases ack
        · rw [hnoAck] at ack; cases ack
        · exact Or.inr (Or.inr timer)
      unacked_rto_armed := fun inc t0 ha _ => ⟨unaLtMax, retransmitProgress (hback inc ha)⟩
      unacked_retransmit_armed := fun inc ha hlt => by
        rcases h.unacked_retransmit_armed inc (hback inc ha) hlt with a | b | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr d)
      zwp_armed := fun inc _ ha _ buffered => by
        exact ⟨fun _ => (retransmitProgress (hback inc ha)).imp id
            (fun armed => Or.inr (armed.imp (fun r => ⟨unaLtMax, r⟩) id)),
          fun _ => retransmitProgress (hback inc ha)⟩
      fin_queued_progress := fun _ _ _ => Or.inr (Or.inl unaLtMax)
      fin_queued_ready := fun _ _ _ hsame _ _ => (Nat.ne_of_lt unaLtMax (congrArg UScalar.val hsame)).elim
      unsent_progress := fun _ _ _ _ _ hsame => (Nat.ne_of_lt unaLtMax (congrArg UScalar.val hsame)).elim
      pending_reset_tracked := fun reset => (reset noReset).elim
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  have h1 := h.slot_wf.recv_ring
  have h2 := h.slot_wf.send_ring
  have bounds := h.slot_wf.connected
  refine { h.slot_wf with
      closed := fun hc => (notClosed hc).elim
      listener := fun hl => (notListen hl).elim
      connected := ?_ }
  intro ft
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, matched, generation⟩ := bounds ft
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, rmiKeep inc matched, generation⟩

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

/-- Receipt for the idle-restart congestion reduction step (`restart_after_idle = ok (true, restarted)`
→ `plan_row = ok (PLAN_AGAIN, restarted, built)`), parameterized cleanly pending the RFC
`CongestionStepOk` ruling after IPv4 Source Quench. -/
def IdleRestartReceipt {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {plan : output.Plan} (now : U64),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l →
    NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i row →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back) →
    s.clock = effNow s now →
    row.owes = true → row.reset = .None →
    user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false →
    output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) →
    plan.text > 0#u64 →
    output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (true, restarted) →
    let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
    let r := tcpHostForm config.receive_bytes key
    ∃ esIdle cs',
      TcpTopRel mem laws config key s' (l ++ esIdle) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' ∧
      RowsInv mem laws config key s' cs' (l ++ esIdle) ∧
      NotBeforeInv mem laws s' cs' (l ++ esIdle) ∧
      DueInv mem laws s' cs' (l ++ esIdle) ∧
      r.At (effNow s now).val esIdle ∧
      OnTime r l esIdle (effNow s now).val (effNow s now).val

/-- Receipt for the due non-deferred branch of `Tcp.offer` before `offerTail`,
discharged directly by `TcpLayerTopTimersTickRtoOk.offer_due_records`. -/
def DueOfferReceipt {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} (now : U64),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l →
    NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i row →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back) →
    (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    let eff := effNow s now
    let r := tcpHostForm config.receive_bytes key
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ ticked planned planBack esTick cs',
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned planBack ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut ticked.rows i = ok (some planned, planBack) ∧
      ticked.clock = eff ∧
      TcpTopRel mem laws config key ticked ((l ++ clockEvents) ++ esTick) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog ((l ++ clockEvents) ++ esTick)) cs' ∧
      RowsInv mem laws config key ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      NotBeforeInv mem laws ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      DueInv mem laws ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      r.At eff.val esTick ∧
      OnTime r (l ++ clockEvents) esTick eff.val eff.val ∧
      r.At (r.clock l now) clockEvents ∧
      OnTime r l clockEvents (r.clock l now) (r.clock l now)

/-! ## 7. Clock alignment across `priorAt : r.At (r.clock l now) prior` -/

/-- Appending events that all occur at or before `t` keeps `r.latest` bounded by `max (r.latest l) t`. -/
private theorem latest_append_le {E B U W D : Type} (r : Rfc E B U W D) (t : Nat) :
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

/-- When every event in `prior` occurred at `r.clock l now`, asking at either
`clockAt now` or `effNow s now` leaves `r.clock (l ++ prior) asked = r.clock l now`. -/
theorem r_clock_append_of_at
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l prior : List (CallsEv Msg)} {h : List LayerEv}
    (now asked : U64) (rel : TcpTopRel mem laws config key s l h)
    (hAsked : asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now)
    (priorAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) prior) :
    (tcpHostForm config.receive_bytes key).clock (l ++ prior) asked =
      (tcpHostForm config.receive_bytes key).clock l now := by
  set r := tcpHostForm config.receive_bytes key
  obtain ⟨hlo, hhi⟩ := latest_append_le r (r.clock l now) l prior priorAt
  have hEff : (effNow s now).val = r.clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hLatLe : r.latest l ≤ r.clock l now := Nat.le_max_right _ _
  have hhi' : r.latest (l ++ prior) ≤ r.clock l now := by omega
  rcases hAsked with rfl | rfl
  · unfold Rfc.clock at *
    rw [TcpLayerStepClock.callTime_clockAt]
    omega
  · unfold Rfc.clock at *
    rw [TcpLayerStepClock.callTime_of_lt
      (TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far), hEff]
    omega

end OfferDischarge

#print axioms build_total
#print axioms built_length_total
#print axioms plan_segment_four_tuple
#print axioms plan_segment_synSent_syn
#print axioms plan_segment_occupies_una_le
#print axioms rmi_seat_syn_iss
#print axioms slotInv_seat_syn_iss
#print axioms slotInv_held
#print axioms slotInv_denied_no_ack
#print axioms r_clock_append_of_at

end TcpLayerTopTimersOfferRow

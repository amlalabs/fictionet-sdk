import TcpLayerTopTimersProgressWrap
import TcpLayerTopTimersBurstHost
import TcpLayerTopTimersTickRto
import TcpLayerTopTimersEmitSent
import TcpLayerTopHandshakeSynRecvFrontNow
import TcpLayerTopFrame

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
   armed over the flight, and `owed_conn_replies` outside SYN-SENT takes
   `OfferRowInputs.deniedClean` (the initial `<SYN>` has been sent).
5. **Unified `offer_tail_records`, `offer_row_records`, and `offer_row_records_at_prior`**:
   combines not-due, due+deferred, and due+not-deferred (`DueOfferReceipt`,
   discharged directly by `TcpLayerTopTimersTickRtoOk.offer_due_records`)
   with every `offerTail` branch (`!owes`, `reset ≠ None`, `seats = true`,
   `Nothing`, `Held`, `Segment` fresh / ACK / allowed retrans / denied+ACK /
   denied+no-ACK) and proves `r_clock_append_of_at` showing how forwarding
   `priorAt : r.At (r.clock l now) prior` aligns `r.clock (l ++ prior) asked`
   with `r.clock l now`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersChosen (effNow stepped effNow_val stepped_clock)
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

private theorem window_field_total (lwB : PoolProofs.Lawful bR bM)
    (row : conn.Conn B E) (flags : U8)
    (hRing : RingWf lwB row.recv_buffer)
    (hShift : row.incarnation.agreed.receive_shift.val ≤ 14)
    (hWnd : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824)
    (hMss : (flags &&& arrive.SYN) = 0#u8 → row.incarnation.agreed.send_mss.val ≤ 1460) :
    ∃ win, output.Conn.window_field bR bM eR eM row flags = ok win := by
  unfold output.Conn.window_field
  simp only [lift, bind_ok]
  by_cases hsyn : (flags &&& arrive.SYN) != 0#u8
  · simp only [hsyn, ↓reduceIte]
    obtain ⟨rm, hrm⟩ := room_total bR bM eR eM lwB row hRing
    obtain ⟨mn, hmn, _⟩ := TcpLayerTopTimersPlan.min64_exists rm 65535#u64
    rw [hrm, bind_ok, hmn, bind_ok]
    exact ⟨_, rfl⟩
  · simp only [hsyn, Bool.false_eq_true, ↓reduceIte]
    have hnoSyn : (flags &&& arrive.SYN) = 0#u8 :=
      UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hsyn)
    have hmle := hMss hnoSyn
    have hwo : ∃ w, conn.Conn.window_offered bR bM eR eM row = ok w := by
      unfold conn.Conn.window_offered conn.Conn.receive_window
      obtain ⟨kept, hkept, hkeptv⟩ := TcpLayerTopTimersPlan.sub0_exists
        row.incarnation.recv.edge row.incarnation.recv.next
      obtain ⟨rm, hrm⟩ := room_total bR bM eR eM lwB row hRing
      rw [hkept, bind_ok, hrm, bind_ok]
      by_cases heq : rm = kept
      · simp only [heq, ↓reduceIte]; exact ⟨kept, rfl⟩
      · simp only [heq, ↓reduceIte]
        have hstep : ∃ step, conn.Conn.update_step bR bM eR eM row = ok step ∧
            step.val ≤ row.incarnation.agreed.send_mss.val := by
          unfold conn.Conn.update_step ring.Ring.capacity
          rw [lwB.as_ref, bind_ok]
          simp only [bind_ok]
          obtain ⟨q, hq, _⟩ := ok_of_spec
            (core.num.Usize.div_ceil.spec (Slice.len (lwB.view row.recv_buffer.storage)) 2#usize (by decide))
          rw [hq, bind_ok]
          simp only [lift, bind_ok]
          obtain ⟨mn, hmn, hmnv⟩ := TcpLayerTopTimersPlan.min64_exists
            (UScalar.cast .U64 q) row.incarnation.agreed.send_mss
          exact ⟨mn, hmn, by rw [hmnv]; exact Nat.min_le_right _ _⟩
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
            split <;> exact ⟨_, rfl⟩
          · simp only [hnear, ↓reduceIte]; exact ⟨rm, rfl⟩
        · simp only [hge, ↓reduceIte]; exact ⟨kept, rfl⟩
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
    (hMss : (plan.flags &&& arrive.SYN) = 0#u8 → row.incarnation.agreed.send_mss.val ≤ 1460) :
    ∃ ob, output.Conn.build bR bM eR eM row plan = ok ob := by
  unfold output.Conn.build
  obtain ⟨win, hwin⟩ := window_field_total bR bM eR eM lwB row plan.flags hRing hShift hWnd hMss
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

private theorem plan_syn_occupies_una_le (r : conn.Conn B E) (fl : U8) (plan : output.Plan)
    (hIssUna : r.incarnation.send.iss.val ≤ r.incarnation.send.una.val)
    (hUnaNext : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (h : output.Conn.plan_syn bR bM eR eM r fl = ok (some plan)) :
    r.incarnation.send.una.val ≤ plan.seq.val := by
  unfold output.Conn.plan_syn at h
  split at h
  · rename_i hni
    obtain rfl := Option.some.inj (ok_inj h)
    have : r.incarnation.send.next.val = r.incarnation.send.iss.val := congrArg UScalar.val hni
    dsimp only; omega
  · have hno := plan_ack_not_occupies bR bM eR eM r plan h
    rw [hocc] at hno; cases hno

private theorem tail_cold_occupies_una_le (r : conn.Conn B E) (unsent m ts_room : U64) (cond : Bool)
    (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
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
    r.incarnation.send.una.val ≤ plan.seq.val := by
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); exact hle)
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      rw [ack_not_occupies] at hocc; cases hocc
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      cases o with
      | none => by_cases hu : unsent > 0#u64 <;> simp [hu] at h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have hno := plan_ack_not_occupies bR bM eR eM r p ho
        rw [hocc] at hno; cases hno

private theorem plan_new_text_occupies_una_le (r : conn.Conn B E) (u txt : U64) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (h : output.Conn.plan_new_text bR bM eR eM r u txt = ok (.Segment plan)) :
    r.incarnation.send.una.val ≤ plan.seq.val := by
  unfold output.Conn.plan_new_text at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); exact hle
    · obtain rfl := output.Planned.Segment.inj (ok_inj h); exact hle
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); exact hle)
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        rw [ack_not_occupies] at hocc; cases hocc
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have hno := plan_ack_not_occupies bR bM eR eM r p ho
          rw [hocc] at hno; cases hno

private theorem plan_new_tx_occupies_una_le (r : conn.Conn B E) (u : U64) (counted : Bool) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (h : output.Conn.plan_new_tx bR bM eR eM r u counted = ok (.Segment plan)) :
    r.incarnation.send.una.val ≤ plan.seq.val := by
  unfold output.Conn.plan_new_tx at h
  split at h
  · unfold output.Conn.plan_ecn_hold at h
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
        split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); exact hle)
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); exact hle
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          exact tail_cold_occupies_una_le bR bM eR eM r u m ts_room _ plan hle hocc h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); exact hle
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        exact tail_cold_occupies_una_le bR bM eR eM r u m ts_room _ plan hle hocc h
  · obtain ⟨m, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨rec_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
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
        · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); exact hle
        · obtain rfl := output.Planned.Segment.inj (ok_inj h); exact hle
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        exact tail_cold_occupies_una_le bR bM eR eM
          { r with incarnation.congestion.recovery := rec_, incarnation.congestion.repair := r1 }
          u m ts_room _ plan hle hocc h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact tail_cold_occupies_una_le bR bM eR eM
        { r with incarnation.congestion.recovery := rec_ } u m ts_room _ plan hle hocc h

private theorem limited_occupies_una_le (r : conn.Conn B E) (u : U64) (next : Result output.Planned)
    (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (keep : next = ok (.Segment plan) → r.incarnation.send.una.val ≤ plan.seq.val)
    (run : (do
      let offered ← output.Conn.plan_limited_transmit bR bM eR eM r u
      match offered with
      | none => next
      | some chosen => ok (.Segment chosen)) = ok (.Segment plan)) :
    r.incarnation.send.una.val ≤ plan.seq.val := by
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
      · obtain rfl := Option.some.inj (ok_inj limited); exact hle

private theorem plan_new_cold_occupies_una_le (r : conn.Conn B E) (u : U64) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (h : output.Conn.plan_new_cold bR bM eR eM r u = ok (.Segment plan)) :
    r.incarnation.send.una.val ≤ plan.seq.val := by
  unfold output.Conn.plan_new_cold at h
  simp only [lift, bind_ok] at h
  split at h
  · unfold output.Conn.plan_new_initial at h
    simp only [lift, bind_ok] at h
    split at h
    · exact limited_occupies_una_le bR bM eR eM r u _ plan hle
        (plan_new_tx_occupies_una_le bR bM eR eM r u true plan hle hocc) h
    · apply limited_occupies_una_le bR bM eR eM r u _ plan hle _ h
      intro h'
      obtain ⟨⟨a, txt⟩, _, h'⟩ := bind_ok_inv h'; simp only [uncurry_apply_pair] at h'
      exact plan_new_text_occupies_una_le bR bM eR eM { r with incarnation.agreed := a } u txt plan hle hocc h'
  · exact limited_occupies_una_le bR bM eR eM r u _ plan hle
      (plan_new_tx_occupies_una_le bR bM eR eM r u false plan hle hocc) h

private theorem plan_new_occupies_una_le (r : conn.Conn B E) (plan : output.Plan)
    (hle : r.incarnation.send.una.val ≤ r.incarnation.send.next.val)
    (hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (h : output.Conn.plan_new bR bM eR eM r = ok (.Segment plan)) :
    r.incarnation.send.una.val ≤ plan.seq.val := by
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
      have hno := plan_ack_not_occupies bR bM eR eM r1 plan (segment_or_nothing_eq h ▸ ho)
      rw [hocc] at hno; cases hno
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · exact plan_new_cold_occupies_una_le bR bM eR eM r1 u plan hle hocc h
      · obtain ⟨⟨a, txt⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact plan_new_text_occupies_una_le bR bM eR eM
          { r1 with incarnation := { r1.incarnation with agreed := a } } u txt plan hle hocc h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · exact plan_new_cold_occupies_una_le bR bM eR eM r u plan hle hocc h
    · obtain ⟨⟨a, txt⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      exact plan_new_text_occupies_una_le bR bM eR eM
        { r with incarnation := { r.incarnation with agreed := a } } u txt plan hle hocc h

private theorem plan_again_seq (r : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM r start text = ok p) : p.seq = start := by
  unfold output.Conn.plan_again at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · simp only [lift, bind_ok] at h; obtain rfl := ok_inj h; rfl
  · obtain rfl := ok_inj h; rfl

private theorem plan_open_occupies_una_le (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (h : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan)) :
    row.incarnation.send.una.val ≤ plan.seq.val := by
  unfold output.Conn.plan_open at h
  split at h
  · simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    exact plan_syn_occupies_una_le bR bM eR eM row _ plan hIssUna hUnaNext hocc (segment_or_nothing_eq h ▸ ho)
  · obtain ⟨⟨r, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · exact plan_new_occupies_una_le bR bM eR eM _ plan hUnaNext hocc h
    · unfold output.Conn.plan_owed at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      cases o with
      | none => exact plan_new_occupies_una_le bR bM eR eM _ plan hUnaNext hocc h
      | some p =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
          cases o1 with
          | none => cases ok_inj h
          | some a =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            have hno := plan_ack_not_occupies bR bM eR eM _ a ho1
            rw [hocc] at hno; cases hno
        · obtain rfl := output.Planned.Segment.inj (ok_inj h)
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
              · obtain ⟨p1, hp1, ho⟩ := bind_ok_inv ho
                obtain rfl := Option.some.inj (ok_inj ho)
                rw [plan_again_seq bR bM eR eM _ hs _ p1 hp1]
                have hfrm_ge : row.incarnation.send.una.val ≤ frm.val := by
                  obtain ⟨v, hv, hvv⟩ := TcpLayerTopTimersPlan.max64_exists
                    row.incarnation.send.una row.incarnation.send_cold.rxt
                  rw [hv] at hfrm; obtain rfl := ok_inj hfrm
                  rw [hvv]; exact Nat.le_max_left _ _
                exact hfrm_ge.trans (first_hole_ge eR eM lwE _ frm _ hs he hhole)
          · unfold output.Conn.plan_first at ho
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
            · obtain rfl := Option.some.inj (ok_inj ho)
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
                exact hfrm_ge.trans (first_hole_ge eR eM lwE _ frm _ hs he hhole)
              · obtain ⟨_, _, hstart⟩ := bind_ok_inv hstart
                simp only [lift, bind_ok] at hstart
                obtain ⟨_, _, hstart⟩ := bind_ok_inv hstart
                obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hstart)
                exact Nat.le_refl _

/-- Every planned segment that occupies sequence space (data, SYN, or FIN) starts
at or above `SND.UNA`. Therefore `plan.seq < row.send.max` implies `SND.UNA < SND.MAX`. -/
theorem plan_segment_occupies_una_le (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (_hNextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan))
    (hocc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true) :
    row.incarnation.send.una.val ≤ plan.seq.val := by
  have hseg : ∀ o, output.segment_or_nothing o = ok (.Segment plan) → o = some plan :=
    fun _ => segment_or_nothing_eq
  have hplan_syn : ∀ (r : conn.Conn B E) fl,
      r.incarnation.send.iss.val ≤ r.incarnation.send.una.val →
      r.incarnation.send.una.val ≤ r.incarnation.send.next.val →
      output.Conn.plan_syn bR bM eR eM r fl = ok (some plan) →
      r.incarnation.send.una.val ≤ plan.seq.val :=
    fun r fl hi hu h => plan_syn_occupies_una_le bR bM eR eM r fl plan hi hu hocc h
  have hplan_open : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan) →
      row.incarnation.send.una.val ≤ plan.seq.val :=
    plan_open_occupies_una_le bR bM eR eM lwE row plan hIssUna hUnaNext hocc
  unfold output.Conn.plan at hp
  cases hst : row.incarnation.state <;> simp only [hst] at hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    have hno := plan_ack_not_occupies bR bM eR eM row plan (hseg o hp ▸ ho)
    rw [hocc] at hno; cases hno
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    have hno := plan_ack_not_occupies bR bM eR eM row plan (hseg o hp ▸ ho)
    rw [hocc] at hno; cases hno
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    exact hplan_syn row _ hIssUna hUnaNext (hseg o hp ▸ ho)
  · unfold output.Conn.plan_syn_received at hp
    split at hp
    · simp only [lift, bind_ok] at hp
      obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
      exact hplan_syn row _ hIssUna hUnaNext (hseg o hp ▸ ho)
    · obtain ⟨⟨_, _⟩, _, hp⟩ := bind_ok_inv hp; simp only [uncurry_apply_pair] at hp
      split at hp
      · split at hp
        · simp only [lift, bind_ok] at hp
          obtain rfl := output.Planned.Segment.inj (ok_inj hp)
          exact hUnaNext
        · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
          have hno := plan_ack_not_occupies bR bM eR eM _ plan (hseg o hp ▸ ho)
          rw [hocc] at hno; cases hno
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
        have hno := plan_ack_not_occupies bR bM eR eM _ plan (hseg o hp ▸ ho)
        rw [hocc] at hno; cases hno
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · exact hplan_open hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    have hno := plan_ack_not_occupies bR bM eR eM row plan (hseg o hp ▸ ho)
    rw [hocc] at hno; cases hno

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
      hm.unsent_syn_no_syns four (congrArg UScalar.val hMaxIss)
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

/-- `seat_syn_iss` (plus bumping `now` to `eff`) preserves `RowMatchesInc` via
`TcpLayerTopFrame.rowMatchesInc_row_step` when the unsent SYN row has clean
`ecn.reduced_until` and a send-buffer length within `U64.max - seq.LIMIT`. -/
theorem rmi_seat_syn_iss {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row seated : conn.Conn Bf Rn} {inc : Inc Msg}
    {start eff : U64} {net : Network} {cfg : LocalConfig}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hShape : ShapeOk (entries inc.log))
    (hEvOk : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hUnaIss : row.send.una = row.send.iss)
    (hMaxIss : row.send.max = row.send.iss)
    (hStartLo : seq.CYCLE.val ≤ start.val) (hStartHi : start.val < seq.LIMIT.val - 1)
    (hNow : row.now.val ≤ eff.val)
    (hRed : row.ecn.reduced_until.val < seq.CYCLE.val)
    (hBuf : row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val)
    (hEq : seated = { row with
      now := eff,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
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
    intro hft _; exact hm.unsent_syn_no_syns hft (congrArg UScalar.val hMaxIss)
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
  case ecn_sync =>
    intro hft
    obtain ⟨e1, e2, e3, e4, e5, e6, _, e8, e9, _⟩ := hm.ecn_sync hft
    refine ⟨e1, e2, e3, e4, e5, e6, ?_, e8, e9, ?_, ?_⟩
    · intro hbad
      change start.val < row.ecn.reduced_until.val ∨ start.val ≤ row.ecn.reduced_until.val at hbad
      omega
    · intro hbad
      exfalso
      change start.val < row.ecn.reduced_until.val ∨ start.val ≤ row.ecn.reduced_until.val at hbad
      omega
    · change row.ecn.reduced_until.val ≤ start.val
      omega
  case owed_sync =>
    intro hft r hr
    rcases hm.owed_sync hft r hr with h1 | h2 | ⟨h3, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h3, rfl⟩)
  case syn_unacked_no_text =>
    intro _ _ hfw
    rcases hState with hs | hs <;> rw [hs] at hfw <;> cases hfw
  case syn_ack_peer_sync =>
    intro hft hs _; exact hm.syn_ack_peer_sync hft hs hUnaIss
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
        exact ⟨fun h => Bool.noConfusion h, by simpa [hact] using hu.2⟩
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
  case retrans_sync =>
    intro _ hlt; exact (Nat.lt_irrefl _ hlt).elim
  case retrans_timer_ge_lastSend =>
    intro _ _ hlt; exact (Nat.lt_irrefl _ hlt).elim
  case karn_sync =>
    intro hft
    obtain ⟨ka, _⟩ := hm.karn_sync hft
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ y hy1 hy2 => by exact (Nat.not_lt.mpr hy1 hy2).elim⟩
    intro hact
    obtain ⟨h1, h2, _⟩ := ka hact
    have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
    omega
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
    (hClk : clk.val ≤ eff.val)
    (hRed : row.ecn.reduced_until.val < seq.CYCLE.val)
    (hUrg : ∀ (_inc : Inc Msg), row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val)
    (hEq : seated = { row with
      now := eff,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold }) :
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
    exact rmi_seat_syn_iss ha.2.2 trace.1 trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
      hState hUnaIss hMaxIss hStartLo hStartHi hNow hRed (hUrg inc) hEq
  have rd : RowReadyOrDeferred seated := Or.inl (by rw [hEq]; exact hOwes)
  have hSack : TcpLayerSackInv.SackBoardInv (runsLaw laws) seated := by
    obtain ⟨_, _, _, _, _, _, hS, _, _, _, _, _, _, _, _, bounds⟩ := h.slot_wf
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
        change row.send.una.val ≤ x.1 at hlo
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
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := hCold
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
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
      zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl rd, fun _ => Or.inl rd⟩
      fin_queued_progress := fun _ _ _ => Or.inl rd
      fin_queued_ready := fun _ _ _ _ _ => rd
      unsent_progress := fun _ _ _ _ _ _ => Or.inl rd
      pending_reset_tracked := fun _ => hOwes
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  · refine ⟨h.pre_sync_clean.1, h.pre_sync_clean.2.1, fun hss => ?_⟩
    obtain ⟨p1, p2, _, p4, p5⟩ := h.pre_sync_clean.2.2 hss
    exact ⟨p1, p2, Nat.le_succ _, p4, p5⟩
  · intro _
    unfold textStart; dsimp only; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, _, _, bounds⟩ := h.slot_wf
    refine ⟨h1, h2, h3, h4, h5, h6, hSack, h8, h9, h10, h11, h12, h13,
      fun hc => (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four hc).elim,
      fun hl => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four hl).elim, ?_⟩
    intro ft
    obtain ⟨_, _, _, _, _, _, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, _, a28, a29,
      inc, last, matched, generation⟩ := bounds ft
    have hact : ActiveAt laws cs l i row inc :=
      ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, last, matched⟩
    have hmem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? last
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hfinNotSent := fin_not_sent_of_pre_sync matched trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hState hMaxIss
    refine ⟨hStartLo, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      by dsimp only [conn.Conn.send]; omega, by dsimp only [conn.Conn.send]; omega,
      a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      a21.trans hNow, a22.trans hNow, a23.trans hNow, a24.trans hNow, a25,
      (by
        unfold TcpLayerTopInv.CongestionWf at a26 ⊢
        exact ⟨a26.1, hStartLo, Nat.lt_of_lt_of_le hStartHi (Nat.sub_le _ _)⟩),
      fun at' hfs => (hfinNotSent at' hfs).elim, a28, a29.imp_right (fun old => old.trans hNow),
      inc, last, hframe inc hact, generation⟩
  · intro inc active reopened
    obtain ⟨state, start', saved, pre, prev, found, history, body⟩ :=
      h.reopen_saved_sync inc (hback inc active) reopened
    exact ⟨state, start', saved, pre, prev, found, history,
      TcpLayerTopTimersTickSlot.reopenBody_now_mono body hNow⟩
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
  · obtain ⟨i1, i2, i3, i4⟩ := h.idle_deadlines_exact
    refine ⟨i1, i2, i3, fun hon => ?_⟩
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

private theorem plan_held_four_tuple {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (held : TcpLayerTopTimersWake.planOf mem row = ok .Held) :
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧ HasFourTuple row.state := by
  have neverHeld (res : Option output.Plan) (run : output.segment_or_nothing res = ok .Held) : False := by
    cases res <;> unfold output.segment_or_nothing at run <;> cases ok_inj run
  change output.Conn.plan _ _ _ _ row = ok .Held at held
  unfold output.Conn.plan at held
  have hne : row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent := by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      intro hs
      change row.incarnation.state = _ at hs
      rw [hs] at held
      obtain ⟨res, _, run⟩ := bind_ok_inv held
      exact neverHeld res run
  refine ⟨hne.1, hne.2.1, hne.2.2, ?_⟩
  cases hs : row.state <;> first | exact (hne.1 hs).elim | exact (hne.2.1 hs).elim | trivial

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
    (pArmed : row.send.next = row.send.una ∧
      0 < row.send_buffer.len.val - (row.send.next.val - row.send.una.val) →
      persist ≠ seq.FAR ∨ seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val)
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
  obtain ⟨notClosed, notListen, notSyn, four⟩ := plan_held_four_tuple mem row held
  have hback : ∀ inc, ActiveAt laws cs l i after inc → ActiveAt laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  have nextBounds : row.send.una.val ≤ row.send.next.val ∧ row.send.next.val ≤ row.send.max.val := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := h.slot_wf
    obtain ⟨_, _, una, mx, _⟩ := bounds four
    exact ⟨una, mx⟩
  have nextUna : row.send.una = row.send.max → row.send.next = row.send.una := by
    intro same
    have : row.send.una.val = row.send.max.val := congrArg UScalar.val same
    exact UScalar.eq_of_val_eq (by omega)
  have bufPos : 0 < row.send_buffer.len.val :=
    TcpLayerTopTimersPlan.plan_held_buffer_positive mem laws config key rows slot held
  have retransmitProgress {inc : Inc Msg} (live : ActiveAt laws cs l i row inc)
      (outstanding : row.send.una.val < row.send.max.val) :
      RowReadyOrDeferred after ∨ row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val := by
    cases hhold : row.ecn.timer_hold
    · exact (rto four hhold outstanding).imp_left Or.inr
    · have notTw : row.state ≠ .TimeWait := fun tw =>
        (Nat.ne_of_lt outstanding) (congrArg UScalar.val (live.2.2.tw_una_max tw))
      obtain ⟨_, _, _, _, _, _, _, armed, _⟩ := live.2.2.ecn_sync four
      exact Or.inr (Or.inl (armed notTw hhold))
  have persistProgress (same : row.send.next = row.send.una) (buffered : 0 < row.send_buffer.len.val) :
      RowReadyOrDeferred after ∨ persist ≠ seq.FAR ∨
        seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val :=
    Or.inr (pArmed ⟨same, by simpa [same] using buffered⟩)
  refine
    { row_now_le := h.row_now_le
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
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
        exact ⟨outstanding, retransmitProgress live outstanding⟩
      zwp_armed := fun inc _ ha _ buffered =>
        ⟨fun same => (persistProgress same.symm buffered).imp id (fun h => h.imp id Or.inr),
         fun outstanding => retransmitProgress (hback inc ha) (Nat.lt_of_lt_of_le outstanding nextBounds.2)⟩
      fin_queued_progress := fun _ _ _ => by
        by_cases outstanding : row.send.una.val < row.send.max.val
        · exact Or.inr (Or.inl outstanding)
        · have same : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
          exact (persistProgress (nextUna same) bufPos).imp id Or.inr
      fin_queued_ready := TcpLayerTopTimersProgress.held_fin_queued_ready mem rows slot held persist wake
      unsent_progress := fun _ _ _ _ buffered same => persistProgress (nextUna same) buffered
      pending_reset_tracked := fun reset => (reset noReset).elim
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, bounds⟩ := h.slot_wf
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    fun hc => (notClosed hc).elim, fun hl => (notListen hl).elim, ?_⟩
  intro ft
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, matched, generation⟩ := bounds ft
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, rmiKeep inc matched, generation⟩

/-! ## 5. Retransmission-denied no-ACK fallback (`slotInv_denied_no_ack`) -/

/-- Exact named precondition for clearing `owes` on the retransmission-denied
no-ACK fallback (`check_retrans_r1_r2 = false` and `plan_ack = none`) outside
SYN-SENT: the initial `<SYN>` has been sent (`owed_conn_replies` when
`next = iss < max`). `active_open_syn_due` and `zwp_armed` need no premise: the
retransmit timer that stays armed over the flight discharges them. -/
def DeniedNoAckClean {Bf Rn : Type} (row : conn.Conn Bf Rn) (_clk : U64) : Prop :=
  (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
  row.send.una.val < row.send.max.val →
  ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = .Yes) →
  conn.R1_RETRANSMISSIONS.val < row.retrans.retransmissions.val →
  row.state ≠ .SynSent →
  row.send.next ≠ row.send.iss

/-- Clearing `owes`, `resend`, and any reached `persist` deadline after a denied
retransmission with no owed ACK preserves `SlotInv`. -/
theorem slotInv_denied_no_ack {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {wake : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (h : SlotInv laws config key cs l clk ro ao i row)
    (noReset : row.reset = .None)
    (four : HasFourTuple row.state)
    (unaLtMax : row.send.una.val < row.send.max.val)
    (notExempt : ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = .Yes))
    (overR1 : conn.R1_RETRANSMISSIONS.val < row.retrans.retransmissions.val)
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
    (clean : DeniedNoAckClean row clk) :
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
        seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val := by
    cases hhold : row.ecn.timer_hold
    · exact (rto four hhold unaLtMax).imp_left Or.inr
    · have notTw : row.state ≠ .TimeWait := fun tw =>
        (Nat.ne_of_lt unaLtMax) (congrArg UScalar.val (live.2.2.tw_una_max tw))
      obtain ⟨_, _, _, _, _, _, _, armed, _⟩ := live.2.2.ecn_sync four
      exact Or.inr (Or.inl (armed notTw hhold))
  refine
    { row_now_le := h.row_now_le
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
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
            have hnotInit := clean hdef unaLtMax notExempt overR1 hss
            cases replies : owedReplies inc.agreed inc.proto with
            | nil => exact owed replies
            | cons reply _ =>
              have member : reply ∈ owedReplies inc.agreed inc.proto := by rw [replies]; simp
              rcases live.2.2.owed_sync four reply member with ⟨_, _, ack, _⟩ | ⟨_, ack⟩ | ⟨_, init⟩
              · rw [hnoAck] at ack; cases ack
              · rw [hnoAck] at ack; cases ack
              · exact hnotInit init
        · exact Or.inr hdef
      active_open_syn_due := fun inc ha _ _ =>
        (retransmitProgress (hback inc ha)).imp id (fun armed => ⟨unaLtMax, armed⟩)
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨closed, listen, syn, armed⟩ := h.ack_deadline_armed inc idx rx (hback inc ha) hrx hn hno
        have hnoAck := noAck closed listen syn
        refine ⟨closed, listen, syn, ?_⟩
        rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
        · rw [hnoAck] at ack; cases ack
        · rw [hnoAck] at ack; cases ack
        · exact Or.inr (Or.inr timer)
      unacked_rto_armed := fun inc t0 ha _ => ⟨unaLtMax, retransmitProgress (hback inc ha)⟩
      zwp_armed := fun inc _ ha _ buffered => by
        exact ⟨fun _ => (retransmitProgress (hback inc ha)).imp id
            (fun armed => Or.inr (armed.imp (fun r => ⟨unaLtMax, r⟩) id)),
          fun _ => retransmitProgress (hback inc ha)⟩
      fin_queued_progress := fun _ _ _ => Or.inr (Or.inl unaLtMax)
      fin_queued_ready := fun _ _ _ hsame _ => (Nat.ne_of_lt unaLtMax (congrArg UScalar.val hsame)).elim
      unsent_progress := fun _ _ _ _ _ hsame => (Nat.ne_of_lt unaLtMax (congrArg UScalar.val hsame)).elim
      pending_reset_tracked := fun reset => (reset noReset).elim
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, bounds⟩ := h.slot_wf
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    fun hc => (notClosed hc).elim, fun hl => (notListen hl).elim, ?_⟩
  intro ft
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, matched, generation⟩ := bounds ft
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, rmiKeep inc matched, generation⟩

/-! ## 6. Unified `OfferRowInputs`, `offer_tail_records`, and `offer_row_records` -/

/-- The row-level invariants read by `offerTail` on the branches that clear
`owes` or seat a fresh initial ISN:
* `rto`: the flight-timer invariant already required by `slotInv_planned_nothing`
  (also used on `Held` and `denied + plan_ack = none`).
* `seatClean`: clean `ecn.reduced_until` and urgent offset bounds when
  `syn_unsent = true` (`isn = Due ∧ (SynSent ∨ SynReceived) ∧ max = iss`).
* `deniedClean`: the sent initial `<SYN>` outside SYN-SENT on `denied + plan_ack = none`. -/
structure OfferRowInputs {Bf Rn : Type} (row : conn.Conn Bf Rn) (clk : U64) : Prop where
  rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
    row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val
  seatClean : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
    row.send.max = row.send.iss →
    row.ecn.reduced_until.val < seq.CYCLE.val ∧
    (∀ (_inc : Inc Msg), row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val)
  deniedClean : DeniedNoAckClean row clk

section OfferDischarge

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem same_row_obs (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (write : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back)) :
    TcpLayerTopDataGeneralDefs.TcpObsEq mem { s with rows := back (some row) } s := by
  obtain ⟨sameCount, sameRead⟩ := laws.rows.2.1 s.rows i row back write row
  refine ⟨rfl, sameCount, fun j => ?_⟩
  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
  rw [sameRead]
  split
  · rename_i same; rw [same, read]
  · rfl

private def offerReplanLocal (s : Tcp M Bf Rn Rw Ow) (eff : U64)
    (row : conn.Conn Bf Rn) (built : output.Built) (flags : U8) :
    Result (output.Built × conn.Conn Bf Rn × U8) :=
  if flags = PLAN_AGAIN then do
    let (nextFlags, next, nextBuilt) ←
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key built eff
    ok (nextBuilt, next, nextFlags)
  else ok (built, row, flags)

private theorem offer_tail_plan_row_none
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (0#u8, next, s.built)) :
    TcpLayerTopTimersProgress.offerTail mem s i now row back =
      ok (none, { s with rows := back (some next), clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneAgain : ¬ (0#u8 = PLAN_AGAIN) := by unfold PLAN_AGAIN; decide
  have hneOne : (0#u8 != 1#u8) = true := by decide
  have hStep : ∀ (c : U64),
      ((do
        let (built, selected, flags) ← offerReplanLocal mem s c next s.built 0#u8
        if flags != 1#u8 then
          let t := back (some selected)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some selected)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (none, { s with rows := back (some next), clock := c }) := by
    intro c
    simp only [offerReplanLocal, hneAgain, hneOne, ↓reduceIte, bind_ok, uncurry_apply_pair]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun ⊢
  by_cases advance : now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun ⊢
    rw [planRun]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _

private theorem offer_tail_plan_row_some
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {built' : output.Built} {len : Usize} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (1#u8, next, built'))
    (builtLen : output.Built.length built' = ok len) :
    TcpLayerTopTimersProgress.offerTail mem s i now row back =
      ok (some len, { s with rows := back (some next), prepared := .Row i, built := built', clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneAgain : ¬ (1#u8 = PLAN_AGAIN) := by unfold PLAN_AGAIN; decide
  have hStep : ∀ (c : U64),
      ((do
        let (built, selected, flags) ← offerReplanLocal mem s c next built' 1#u8
        if flags != 1#u8 then
          let t := back (some selected)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some selected)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (some len, { s with rows := back (some next), prepared := .Row i, built := built', clock := c }) := by
    intro c
    simp only [offerReplanLocal, hneAgain, bne_self_eq_false, Bool.false_eq_true, builtLen,
      ↓reduceIte, bind_ok, uncurry_apply_pair]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun ⊢
  by_cases advance : now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun ⊢
    rw [planRun]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _

private theorem offer_tail_plan_row_replan_none
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row restarted selected : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun1 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (PLAN_AGAIN, restarted, s.built))
    (planRun2 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built (effNow s now) =
        ok (0#u8, selected, s.built)) :
    TcpLayerTopTimersProgress.offerTail mem s i now row back =
      ok (none, { s with rows := back (some selected), clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneOne : (0#u8 != 1#u8) = true := by decide
  have hStep : ∀ (c : U64),
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built c =
          ok (0#u8, selected, s.built) →
      ((do
        let (built, sel, flags) ← offerReplanLocal mem s c restarted s.built PLAN_AGAIN
        if flags != 1#u8 then
          let t := back (some sel)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some sel)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (none, { s with rows := back (some selected), clock := c }) := by
    intro c h2
    simp only [offerReplanLocal, ↓reduceIte, h2, bind_ok, uncurry_apply_pair, hneOne]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun1 planRun2 ⊢
  by_cases advance : now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun1 planRun2 ⊢
    rw [planRun1]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _ planRun2

private theorem offer_tail_plan_row_replan_some
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row restarted selected : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {built' : output.Built} {len : Usize} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun1 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (PLAN_AGAIN, restarted, s.built))
    (planRun2 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built (effNow s now) =
        ok (1#u8, selected, built'))
    (builtLen : output.Built.length built' = ok len) :
    TcpLayerTopTimersProgress.offerTail mem s i now row back =
      ok (some len, { s with rows := back (some selected), prepared := .Row i, built := built', clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hStep : ∀ (c : U64),
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built c =
          ok (1#u8, selected, built') →
      ((do
        let (built, sel, flags) ← offerReplanLocal mem s c restarted s.built PLAN_AGAIN
        if flags != 1#u8 then
          let t := back (some sel)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some sel)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (some len, { s with rows := back (some selected), prepared := .Row i, built := built', clock := c }) := by
    intro c h2
    simp only [offerReplanLocal, ↓reduceIte, h2, bind_ok, uncurry_apply_pair,
      bne_self_eq_false, Bool.false_eq_true, builtLen]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun1 planRun2 ⊢
  by_cases advance : now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun1 planRun2 ⊢
    rw [planRun1]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _ planRun2

private theorem restart_after_idle_total
    (row : conn.Conn Bf Rn) (now : U64)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ (reduced : Bool) (row2 : conn.Conn Bf Rn),
      output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (reduced, row2) ∧
      (reduced = false → ∃ cc, row2 = { row with incarnation.cc := cc }) ∧
      (reduced = true →
        row2.incarnation.congestion.cwnd.val = initialWindow row2.incarnation.congestion.mss.val ∧
        row2.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
        row2.owes = row.owes ∧ row2.reset = row.reset) ∧
      (row.incarnation.congestion.cwnd.val ≤ initialWindow row.incarnation.congestion.mss.val →
        reduced = false) := by
  unfold output.Conn.restart_after_idle
  obtain ⟨idle, hidle, _⟩ := TcpLayerTopTimersPlan.sub0_exists now row.incarnation.last_send
  obtain ⟨rto, hrto, _⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  rw [hidle, bind_ok, hrto, bind_ok]
  cases halg : row.settings.algorithm with
  | Reno =>
    obtain ⟨c2, hc2, hcwnd, hss, hmss', hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.idle_restart_spec row.incarnation.congestion idle rto hmss
    dsimp only
    rw [hc2]
    simp only [bind_ok, uncurry_apply_pair]
    refine ⟨decide (c2.cwnd < row.incarnation.congestion.cwnd),
      { row with incarnation.congestion := c2, incarnation.cc := row.incarnation.cc }, rfl, ?_, ?_, ?_⟩
    · intro hfalse
      have hnotlt : ¬ c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_false_iff_not] using hfalse
      have hle : c2.cwnd.val ≤ row.incarnation.congestion.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.min_le_right _ _; exact Nat.le_refl _]
      have hcwndEq : c2.cwnd = row.incarnation.congestion.cwnd := UScalar.eq_of_val_eq (by omega)
      have hcEq : c2 = row.incarnation.congestion := by
        cases c2; cases hc0 : row.incarnation.congestion
        simp only [hc0] at hcwndEq hss hmss' hrec hrv hda hrp hre
        subst hcwndEq hss hmss' hrec hrv hda hrp hre; rfl
      exact ⟨row.incarnation.cc, by rw [hcEq]⟩
    · intro htrue
      have hlt : c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using htrue
      have hiw : c2.cwnd.val = initialWindow row.incarnation.congestion.mss.val := by
        rw [hcwnd] at hlt ⊢
        split at hlt
        · rename_i hgt; rw [ite_eq_left hgt]; omega
        · omega
      exact ⟨by simpa [hmss'] using hiw, hmss', rfl, rfl⟩
    · intro hleIw
      have hge : row.incarnation.congestion.cwnd.val ≤ c2.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.le_min.mpr ⟨hleIw, Nat.le_refl _⟩; exact Nat.le_refl _]
      exact decide_eq_false (by change ¬ (c2.cwnd.val < row.incarnation.congestion.cwnd.val); omega)
  | Cubic =>
    obtain ⟨c2, cb2, hc2, hcwnd, hss, hmss', hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.cubic_idle_restart_spec row.incarnation.congestion row.incarnation.cc.cubic idle rto hmss
    dsimp only
    rw [hc2]
    simp only [bind_ok, uncurry_apply_pair]
    refine ⟨decide (c2.cwnd < row.incarnation.congestion.cwnd),
      { row with incarnation.congestion := c2, incarnation.cc := { cubic := cb2 } }, rfl, ?_, ?_, ?_⟩
    · intro hfalse
      have hnotlt : ¬ c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_false_iff_not] using hfalse
      have hle : c2.cwnd.val ≤ row.incarnation.congestion.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.min_le_right _ _; exact Nat.le_refl _]
      have hcwndEq : c2.cwnd = row.incarnation.congestion.cwnd := UScalar.eq_of_val_eq (by omega)
      have hcEq : c2 = row.incarnation.congestion := by
        cases c2; cases hc0 : row.incarnation.congestion
        simp only [hc0] at hcwndEq hss hmss' hrec hrv hda hrp hre
        subst hcwndEq hss hmss' hrec hrv hda hrp hre; rfl
      exact ⟨{ cubic := cb2 }, by rw [hcEq]⟩
    · intro htrue
      have hlt : c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using htrue
      have hiw : c2.cwnd.val = initialWindow row.incarnation.congestion.mss.val := by
        rw [hcwnd] at hlt ⊢
        split at hlt
        · rename_i hgt; rw [ite_eq_left hgt]; omega
        · omega
      exact ⟨by simpa [hmss'] using hiw, hmss', rfl, rfl⟩
    · intro hleIw
      have hge : row.incarnation.congestion.cwnd.val ≤ c2.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.le_min.mpr ⟨hleIw, Nat.le_refl _⟩; exact Nat.le_refl _]
      exact decide_eq_false (by change ¬ (c2.cwnd.val < row.incarnation.congestion.cwnd.val); omega)

private theorem rmi_update_cc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc) (cc : conn.Cc) :
    RowMatchesInc lwB lwE l nm { row with incarnation.cc := cc } inc := by
  refine TcpLayerTopFrame.rowMatchesInc_row_step hm []
    (fun p _ => by cases p <;> simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer]) ?_
  intro f hf; cases f <;> exact absurd hf (by decide)

private theorem slotInv_update_cc
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (h : SlotInv laws config key cs l clk ro ao i row) (cc : conn.Cc) :
    SlotInv laws config key cs l clk ro ao i { row with incarnation.cc := cc } := by
  have hback : ∀ inc, ActiveAt laws cs l i { row with incarnation.cc := cc } inc → ActiveAt laws cs l i row inc :=
    fun inc ha => TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  refine
    { row_now_le := h.row_now_le
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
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
      persist_floor := fun inc ha => h.persist_floor inc (hback inc ha)
      persist_at_una := fun inc ha => h.persist_at_una inc (hback inc ha)
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun inc ha => h.owed_conn_replies inc (hback inc ha)
      active_open_syn_due := fun inc ha => h.active_open_syn_due inc (hback inc ha)
      ack_deadline_armed := fun inc idx rx ha => h.ack_deadline_armed inc idx rx (hback inc ha)
      unacked_rto_armed := fun inc t0 ha => h.unacked_rto_armed inc t0 (hback inc ha)
      zwp_armed := fun inc b ha => h.zwp_armed inc b (hback inc ha)
      fin_queued_progress := fun inc ha => h.fin_queued_progress inc (hback inc ha)
      fin_queued_ready := fun inc ha => h.fin_queued_ready inc (hback inc ha)
      unsent_progress := fun inc ha => h.unsent_progress inc (hback inc ha)
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, bounds⟩ := h.slot_wf
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    fun hl => by
      obtain ⟨w1, inc, last, matched, g⟩ := h15 hl
      exact ⟨w1, inc, last, rmi_update_cc matched cc, g⟩,
    fun ft => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
        a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
        inc, last, matched, g⟩ := bounds ft
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
        a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
        inc, last, rmi_update_cc matched cc, g⟩⟩

private theorem rmi_denied_shape_update {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (persist wake : U64) (eff : U64) (hNow : row.now.val ≤ eff.val) :
    let current : conn.Conn Bf Rn :=
      { row with
        incarnation.resend := .No,
        incarnation.timers := { row.timers with persist := persist, wake := wake } }
    RowMatchesInc lwB lwE l nm { current with owes := false } inc ∧
    RowMatchesInc lwB lwE l nm { current with now := eff } inc := by
  intro current
  refine ⟨?_, ?_⟩
  · refine TcpLayerTopFrame.rowMatchesInc_row_step hm []
      (fun p _ => by cases p <;> simp [current, TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer]) ?_
    intro f hf; cases f <;> exact absurd hf (by decide)
  · have hcur : RowMatchesInc lwB lwE l nm current inc :=
      TcpLayerTopFrame.rowMatchesInc_row_step hm []
        (fun p _ => by cases p <;> simp [current, TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer])
        (fun f hf => by cases f <;> exact absurd hf (by decide))
    exact TcpLayerTopTimersTickRfc.rmi_now_bump hcur hNow

private theorem build_inputs_of_slotInv
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (inv : SlotInv laws config key cs l clk ro ao i row) (four : HasFourTuple row.state) :
    RingWf (bufLaw laws) row.recv_buffer ∧
    row.early.len.val ≤ ((runsLaw laws).view row.early.rows).length ∧
    row.agreed.receive_shift.val ≤ 14 ∧
    row.recv.edge.val - row.recv.next.val ≤ 1073741824 ∧
    (row.state ≠ .SynSent → row.agreed.send_mss.val ≤ 1460) ∧
    TcpLayerTopTimersBurstHost.ColdTxSound row ∧
    TxChecksumAndMtuOk row := by
  obtain ⟨hRing, _, _, _, _, _, _, hRuns, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
  obtain ⟨_, _, _, _, _, _, _, _, _, hShift, _, _, _, hWnd, _, _, _, _, _, _, _, _, _, _, hTx, _, _, _, _,
    inc, _, matched, _⟩ := bounds four
  refine ⟨hRing, hRuns.1, hShift, hWnd, fun hns => ?_, inv.cold_mask_sound.1, hTx⟩
  have ha := (matched.agreed_sync four hns).1
  cases hnet : row.ends.network <;> cases hst : row.agreed.stamps <;>
    simp only [hnet, hst] at ha <;> omega

/-- Variant of `rel_of_slot_update_with_records` where `hrmi` receives `inc ∈ cs (slotRecordId at_ row)`,
providing `ShapeOk (entries inc.log)` directly from `HostReads`. -/
private theorem rel_of_slot_update_in_cs
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row')
    (hro : s'.reports_owed = s.reports_owed)
    (hao : s'.advice_owed = s.advice_owed)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hstate : row'.state = row.state)
    (hreset : row'.reset = row.reset)
    (hpend : row'.reports.pending = row.reports.pending)
    (hpendR : rowPendingReports row' = rowPendingReports row)
    (hdef : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrmi : ∀ inc, inc ∈ cs (slotRecordId at_ row) →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row' inc)
    (hnew : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row →
      SlotInv laws config key cs l s'.clock s'.reports_owed s'.advice_owed at_ row') :
    TcpTopRel mem laws config key s' l h := by
  have hall : ∀ j r, SlotSome mem s' j r →
      SlotInv laws config key cs l s'.clock s'.reports_owed s'.advice_owed j r := by
    intro j r hs
    by_cases hji : j = at_
    · subst hji
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact hnew (slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot)
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j hji] at hread
      have hs0 : SlotSome mem s j r := ⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩
      exact TcpLayerTopTimersTickFrame.slotInv_host
        (slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hs0) hup.clock
        (fun h => by rw [hro]; exact h) (fun h => by rw [hao]; exact h)
  have hback : ∀ j r, SlotSome mem s' j r →
      ∃ r0, SlotSome mem s j r0 ∧ r.generation = r0.generation ∧ r.state = r0.state ∧
        r.ends = r0.ends ∧ r.bound = r0.bound ∧ r.reset = r0.reset ∧
        r.reports.pending = r0.reports.pending ∧ rowPendingReports r = rowPendingReports r0 ∧
        (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    intro j r hs
    by_cases hji : j = at_
    · subst hji
      obtain ⟨_, _, _, hread⟩ := hs
      rw [hup.at_row] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact ⟨row, hslot, hgen, hstate, hends, hbound, hreset, hpend, hpendR, hdef⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs
      rw [hup.other j hji] at hread
      exact ⟨r, ⟨cnt, hup.count.symm.trans hcnt, hlt, hread⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfwd : ∀ j r0, SlotSome mem s j r0 →
      ∃ r, SlotSome mem s' j r ∧ slotRecordId j r = slotRecordId j r0 ∧ r.state = r0.state ∧
        r.reset = r0.reset ∧ r.reports.pending = r0.reports.pending ∧
        rowPendingReports r = rowPendingReports r0 ∧
        (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (∀ inc, inc ∈ cs (slotRecordId j r0) →
          RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc →
          RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r inc) := by
    intro j r0 hs0
    by_cases hji : j = at_
    · subst hji
      obtain ⟨cnt, hcnt, hlt, hread⟩ := hs0
      obtain ⟨_, _, _, hread0⟩ := hslot
      rw [hread0] at hread; obtain rfl := Option.some.inj (ok_inj hread)
      exact ⟨row', ⟨cnt, hup.count.trans hcnt, hlt, hup.at_row⟩,
        by simp [slotRecordId, hgen], hstate, hreset, hpend, hpendR, hdef, hrmi⟩
    · obtain ⟨cnt, hcnt, hlt, hread⟩ := hs0
      exact ⟨r0, ⟨cnt, hup.count.trans hcnt, hlt, (hup.other j hji).trans hread⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ hm => hm⟩
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hClk' : ClockInv mem laws config.receive_bytes key s' l :=
    { key_eq := by rw [hup.key_eq]; exact hci.key_eq
      non_decreasing := hci.non_decreasing
      clock_eq := by rw [hup.clock]; exact hci.clock_eq
      host_time_le := by rw [hup.clock]; exact hci.host_time_le
      owed_cap_pos := by rw [hup.owed]; exact hci.owed_cap_pos
      owed_cap_ok := by rw [hup.owed]; exact hci.owed_cap_ok
      owed_len_le := by rw [hup.owed, hup.owed_len]; exact hci.owed_len_le
      owed_start_lt := by rw [hup.owed, hup.owed_start]; exact hci.owed_start_lt
      turn_bound := fun n hn hpos => by
        rw [hup.count] at hn; rw [hup.turn]; exact hci.turn_bound n hn hpos
      deferred_clock := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.deferred_at, hup.clock]; exact hci.deferred_clock hm
      row_now_le := fun j r hs => (hall j r hs).row_now_le }
  have hQ' : HostQueueInv mem laws s' l :=
    { owed_match := by
        obtain ⟨ost, host, h1, h2, h3, h4, h5⟩ := hq.owed_match
        refine ⟨ost, host, by rw [hup.owed_len]; exact h1,
          fun k hk => by rw [hup.owed_len] at hk; rw [hup.owed, hup.owed_start]; exact h2 k hk,
          h3, ?_, ?_⟩
        · intro nm entry hmem
          obtain ⟨j, r0, ends, sq, tos, hop, tp, tv, te, hs0, hidr, hrs, hm⟩ := h4 nm entry hmem
          obtain ⟨r, hs, hid', _, hreset', _⟩ := hfwd j r0 hs0
          exact ⟨j, r, ends, sq, tos, hop, tp, tv, te, hs, by rw [hid']; exact hidr,
            by rw [hreset']; exact hrs, hm⟩
        · intro j r ends sq tos hop tp tv te hs hrs
          obtain ⟨r0, hs0, hgen', _, _, _, hreset', _⟩ := hback j r hs
          rw [hreset'] at hrs
          have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
          rw [hid']
          exact h5 j r0 ends sq tos hop tp tv te hs0 hrs
      deferred_rows_sync := fun ⟨j, r, hs, hst, hbit⟩ => by
        obtain ⟨r0, hs0, _, hst', _, _, _, _, _, hdef'⟩ := hback j r hs
        rw [hup.deferred_mask]
        exact hq.deferred_rows_sync ⟨j, r0, hs0, by rw [← hst']; exact hst, by rw [← hdef']; exact hbit⟩
      deferred_row_logged := fun j r hs hst hbit => by
        obtain ⟨r0, hs0, hgen', hst', _, _, _, _, _, hdef'⟩ := hback j r hs
        have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
        rw [hup.deferred_at, hid']
        exact hq.deferred_row_logged j r0 hs0 (by rw [← hst']; exact hst) (by rw [← hdef']; exact hbit)
      deferred_owed_imp := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.owed_len]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hup.deferred_mask]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.deferred_at]; exact hq.deferred_at_far hm
      reports_owed_sound := fun h0 j r hs => (hall j r hs).reports_owed_sound h0
      advice_owed_sound := fun h0 j r hs => (hall j r hs).advice_owed_sound h0
      pending_reports_match := by
        obtain ⟨prs, hprs, hnd, hp2, hp3⟩ := hq.pending_reports_match
        refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rp => ?_⟩
        · obtain ⟨r0, hs0, _, _, _, _, _, hp', hpr', _⟩ := hback j r hs
          rw [hp', hpr']; exact hp2 j r0 hs0
        · rw [hp3 nm rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            obtain ⟨r, hs, hid', _, _, _, hpr', _⟩ := hfwd j r0 hs0
            exact ⟨j, r, hs, by rw [hid']; exact hidr, by rw [hpr']; exact hr⟩
          · rintro ⟨j, r, hs, hidr, hr⟩
            obtain ⟨r0, hs0, hgen', _, _, _, _, _, hpr', _⟩ := hback j r hs
            have hid' : slotRecordId j r = slotRecordId j r0 := by simp [slotRecordId, hgen']
            exact ⟨j, r0, hs0, by rw [← hid']; exact hidr, by rw [← hpr']; exact hr⟩ }
  have hRows' : RowsInv mem laws config key s' cs l :=
    { count_ok := by rw [hup.count]; exact hRows.count_ok
      gen_mono := fun j r g hs hg => by
        obtain ⟨r0, hs0, hgen', _⟩ := hback j r hs
        rw [hgen']; exact hRows.gen_mono j r0 g hs0 hg
      cold_mask_sound := fun j r hs => (hall j r hs).cold_mask_sound
      live_no_reset := fun j r hs => (hall j r hs).live_no_reset
      live_no_close_report := fun j r hs => (hall j r hs).live_no_close_report
      est_fin_none := fun j r hs => (hall j r hs).est_fin_none
      rx_shift_eq := fun j r hs => (hall j r hs).rx_shift_eq
      retrans_limits_wf := fun j r hs => (hall j r hs).retrans_limits_wf
      syn_una_iss_sync := fun j r hs => (hall j r hs).syn_una_iss_sync
      ts_offset_sync := fun j r hs => (hall j r hs).ts_offset_sync
      receive_shift_sync := fun j r hs => (hall j r hs).receive_shift_sync
      pre_sync_clean := fun j r hs => (hall j r hs).pre_sync_clean
      send_max_le_buf := fun j r hs => (hall j r hs).send_max_le_buf
      reopen_no_syn_data := hRows.reopen_no_syn_data
      listen_start_clean := hRows.listen_start_clean
      all_syns_ws := hRows.all_syns_ws
      slot_wf := fun j r hs => (hall j r hs).slot_wf
      closed_inc_ended := fun nm hnm inc hinc hno => by
        apply hRows.closed_inc_ended nm hnm inc hinc
        rintro ⟨j, r0, hs0, hst0, hidr, hm⟩
        obtain ⟨r, hs, hid', hst', _, _, _, _, hrm⟩ := hfwd j r0 hs0
        subst hidr
        exact hno ⟨j, r, hs, by rw [hst']; exact hst0, hid', hrm inc hinc hm⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
        obtain ⟨r10, hs10, _, hst1, he1, _⟩ := hback i r1 hs1
        obtain ⟨r20, hs20, _, hst2, he2, _⟩ := hback j r2 hs2
        rw [he1, he2]
        exact hRows.unique_tcb i j r10 r20 hij hs10 hs20 (by rw [← hst1]; exact hf1)
          (by rw [← hst2]; exact hf2)
      unique_listen := fun i j r1 r2 hij hs1 hs2 hl1 hl2 hp => by
        obtain ⟨r10, hs10, _, hst1, he1, hb1, _⟩ := hback i r1 hs1
        obtain ⟨r20, hs20, _, hst2, he2, hb2, _⟩ := hback j r2 hs2
        rw [hb1, hb2]; rw [he1, he2] at hp
        exact hRows.unique_listen i j r10 r20 hij hs10 hs20 (by rw [← hst1]; exact hl1)
          (by rw [← hst2]; exact hl2) hp
      reopen_saved_sync := fun j r inc ha => (hall j r ha.1).reopen_saved_sync inc ha.2 }
  have hnb' : NotBeforeInv mem laws s' cs l :=
    { rto_floor := fun j r inc ha => (hall j r ha.1).rto_floor inc ha.2
      persist_floor := fun j r inc ha => (hall j r ha.1).persist_floor inc ha.2
      persist_at_una := fun j r inc ha => (hall j r ha.1).persist_at_una inc ha.2
      time_wait_exact := fun j r inc ha => (hall j r ha.1).time_wait_exact inc ha.2
      time_wait_only := fun j r hs => (hall j r hs).time_wait_only
      user_timeout_valid := fun j r hs => (hall j r hs).user_timeout_valid
      idle_positive_and_eligible := fun j r hs => (hall j r hs).idle_positive_and_eligible
      idle_deadlines_exact := fun j r hs => (hall j r hs).idle_deadlines_exact
      rtt_min_floor := fun j r hs => (hall j r hs).rtt_min_floor
      timers_wake_eq := fun j r hs => (hall j r hs).timers_wake_eq }
  have hdue' : DueInv mem laws s' cs l :=
    { owed_conn_replies := fun j r inc ha => (hall j r ha.1).owed_conn_replies inc ha.2
      active_open_syn_due := fun j r inc ha => (hall j r ha.1).active_open_syn_due inc ha.2
      ack_deadline_armed := fun j r inc idx rx ha => (hall j r ha.1).ack_deadline_armed inc idx rx ha.2
      unacked_rto_armed := fun j r inc t0 ha => (hall j r ha.1).unacked_rto_armed inc t0 ha.2
      zwp_armed := fun j r inc b ha => (hall j r ha.1).zwp_armed inc b ha.2
      fin_queued_progress := fun j r inc ha => (hall j r ha.1).fin_queued_progress inc ha.2
      fin_queued_ready := fun j r inc ha => (hall j r ha.1).fin_queued_ready inc ha.2
      unsent_progress := fun j r inc ha => (hall j r ha.1).unsent_progress inc ha.2
      pending_reset_tracked := fun j r hs => (hall j r hs).pending_reset_tracked
      pending_report_pullable := fun j r inc ha => (hall j r ha.1).pending_report_pullable inc ha.2 }
  exact ⟨hRel.kept, hClk', hQ', ⟨cs, hR, hRows', hnb', hdue'⟩, hRel.no_wire_close,
    hRel.open_first⟩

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

/-- Single-pass `plan_row` + `offerTail` classification for a ready non-reset row:
either `plan_row` finishes in one pass with final code `0#u8` or `1#u8` (recording
`offerTail` and `TcpTopRel` directly), OR `restart_after_idle` reduced `cwnd` to
`initialWindow` and returned `PLAN_AGAIN` for the second pass. -/
private theorem offer_tail_single_pass
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (owes : row.owes = true) (noReset : row.reset = .None)
    (inputs : OfferRowInputs row (effNow s now)) :
    let r := tcpHostForm config.receive_bytes key
    (∃ flags selected nextBuilt length after events,
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
          ok (flags, selected, nextBuilt) ∧
      (flags = 0#u8 ∨ flags = 1#u8) ∧
      (flags = 0#u8 → nextBuilt = s.built ∧ length = none ∧
        after = { s with rows := back (some selected), clock := effNow s now }) ∧
      (flags = 1#u8 → ∃ len, output.Built.length nextBuilt = ok len ∧ length = some len ∧
        after = { s with rows := back (some selected), prepared := .Row i, built := nextBuilt, clock := effNow s now }) ∧
      TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (length, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now)) ∨
    (∃ plan restarted,
      user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false ∧
      output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) ∧
      plan.text > 0#u64 ∧
      output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (true, restarted) ∧
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
          ok (PLAN_AGAIN, restarted, s.built) ∧
      restarted.incarnation.congestion.cwnd.val = initialWindow restarted.incarnation.congestion.mss.val ∧
      restarted.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      restarted.owes = true ∧ restarted.reset = .None) := by
  intro r
  obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows, nextNotBefore, nextDue,
    atClock, timely⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore due
  let es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  have nextSlot : SlotSome mem (stepped s now) i row := by
    unfold SlotSome; rw [sameRows]; exact slot
  have nextMut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (stepped s now).rows i =
      ok (some row, back) := by rwa [sameRows]
  have clockSettled : effNow (stepped s now) now = (stepped s now).clock := by
    have clockGe : now.val ≤ (stepped s now).clock.val := by
      rw [nextClock, effNow_val]; exact Nat.le_max_left _ _
    unfold effNow; exact ite_eq_right (Nat.not_lt_of_ge clockGe)
  have rowNowLe : row.now.val ≤ (effNow s now).val := by
    have prior := rel.clock_inv.row_now_le i row slot
    rw [effNow_val]; exact prior.trans (Nat.le_max_right _ _)
  have clockUpd : (if effNow s now > row.now then ok (effNow s now) else ok row.now) =
      ok (effNow s now) := by
    split
    · rfl
    · rename_i hng; have : ¬ row.now.val < (effNow s now).val := hng
      rw [show row.now = effNow s now from UScalar.eq_of_val_eq (by omega)]
  have inv := slotInv_of_invs nextRel.clock_inv nextRel.host_queue nextRows nextNotBefore nextDue nextSlot
  have synSpec := TcpLayerTopTimersEmitRow.syn_unsent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  by_cases hSeats : row.isn = .Due ∧ (row.state = .SynSent ∨ row.state = .SynReceived) ∧
      row.send.max = row.send.iss
  · -- Branch 1: `syn_unsent = true` -> `seat_syn_iss` -> initial SYN / SYN-ACK segment (`text = 0`).
    left
    have hSynTrue : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok true := by
      simpa [hSeats] using synSpec
    obtain ⟨iss1, start, seated, hSeatRun, _, hStartLo, hStartHi, _, _, hSeatEq⟩ :=
      TcpLayerTopTimersEmitRow.seat_syn_iss_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s.key (effNow s now)
    let seatedNow : conn.Conn Bf Rn := { seated with now := effNow s now }
    have hSeatNowEq : seatedNow = { row with
        now := effNow s now,
        incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := conn.Isn.Seated,
        incarnation.send_cold :=
          if row.incarnation.send_cold.urgent_active then
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add
                (core.num.U64.saturating_add start 1#u64)
                (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                  (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
          else row.incarnation.send_cold } := by
      dsimp only [seatedNow]; rw [hSeatEq]
    obtain ⟨hRed, hUrgBase⟩ := inputs.seatClean hSeats.1 hSeats.2.1 hSeats.2.2
    have invSeated : SlotInv laws config key cs (l ++ es) (effNow s now)
        (stepped s now).reports_owed (stepped s now).advice_owed i seatedNow :=
      slotInv_seat_syn_iss nextReads inv owes hSeats.2.1 hSeats.2.2 hStartLo hStartHi
        (by rw [nextClock]) hRed hUrgBase hSeatNowEq
    have four : HasFourTuple seatedNow.state := by
      rw [hSeatNowEq]; rcases hSeats.2.1 with hs | hs <;> rw [hs] <;> trivial
    obtain ⟨hRing, hEarly, hShift, hWnd, _, hCold, hTx⟩ := build_inputs_of_slotInv mem invSeated four
    let synFlags : U8 := match row.incarnation.state with
      | .SynSent => arrive.SYN
      | _ => arrive.SYN ||| arrive.ACK
    let synPlan : output.Plan := { seq := start, text := 0#u64, flags := synFlags }
    have hPlanSeated : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst seated = ok (.Segment synPlan) := by
      unfold output.Conn.plan
      rcases hSeats.2.1 with hs | hs
      · have hs' : row.incarnation.state = .SynSent := hs
        rw [hSeatEq]; dsimp only
        rw [hs']
        unfold output.Conn.plan_syn output.segment_or_nothing
        simp [synPlan, synFlags, hs']
      · have hs' : row.incarnation.state = .SynReceived := hs
        rw [hSeatEq]; dsimp only
        rw [hs']
        unfold output.Conn.plan_syn_received output.Conn.plan_syn output.segment_or_nothing
        simp [synPlan, synFlags, hs', lift, bind_ok]
    have hSynBit : (synPlan.flags &&& arrive.SYN) ≠ 0#u8 := by
      dsimp only [synPlan, synFlags]
      cases row.incarnation.state <;> simp only [arrive.SYN, arrive.ACK] <;> decide
    have hNoText : ¬ (synPlan.text > 0#u64) := by dsimp only [synPlan]; decide
    have hBuildOpt : ∃ ob, output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst seatedNow synPlan = ok ob :=
      build_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (runsLaw laws)
        seatedNow synPlan hRing hEarly hShift hWnd (fun hz => (hSynBit hz).elim)
    obtain ⟨ob, hob⟩ := hBuildOpt
    have hNotLt : ¬ (synPlan.seq < seated.incarnation.send.max) := by
      rw [hSeatEq]; exact Nat.lt_irrefl _
    have hSeatedNowEq : (if effNow s now > seated.now then ok (effNow s now) else ok seated.now) =
        ok (effNow s now) := by rw [hSeatEq]; exact clockUpd
    cases ob with
    | none =>
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (0#u8, seatedNow, s.built) := by
        unfold plan_row
        simp only [hSynTrue, bind_ok, ↓reduceIte, hSeatRun, hPlanSeated, hNoText, hNotLt,
          hSeatedNowEq, hob, seatedNow]
      let after : Tcp M Bf Rn Rw Ow := { s with rows := back (some seatedNow), clock := effNow s now }
      obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut seatedNow
      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i seatedNow := by
        refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                 key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                 count := sameCount, other := ?_, at_row := ?_ }
        all_goals first
          | intro j dj
            change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some seatedNow)) j = _
            rw [readBack]; simp only [dj, ↓reduceIte]
          | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some seatedNow)) i = _
            rw [readBack]; simp
          | unfold after stepped; split <;> rfl
      have hro : after.reports_owed = (stepped s now).reports_owed := by
        unfold after stepped; split <;> rfl
      have hao : after.advice_owed = (stepped s now).advice_owed := by
        unfold after stepped; split <;> rfl
      have rel' :=
        rel_of_slot_update_in_cs mem nextRel nextReads nextRows
          nextNotBefore nextDue nextSlot update hro hao
          (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
          (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
          (by simp [rowPendingReports, hSeatNowEq]) (by rw [hSeatNowEq])
          (fun inc hmem matched => by
            obtain ⟨_, _, _, trace⟩ := (nextReads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
            exact rmi_seat_syn_iss matched trace.1 trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
              hSeats.2.1 ((inv.syn_una_iss_sync
                (by rcases hSeats.2.1 with hs | hs <;> rw [hs] <;> trivial)).1 hSeats.2.1)
              hSeats.2.2 hStartLo hStartHi rowNowLe hRed (hUrgBase inc) hSeatNowEq)
          (fun _ => TcpLayerTopTimersTickFrame.slotInv_host invSeated rfl
            (by rw [hro]; exact id) (by rw [hao]; exact id))
      exact ⟨0#u8, seatedNow, s.built, none, after, es, hPlanRun, Or.inl rfl,
        fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
        offer_tail_plan_row_none mem now owes noReset hPlanRun, rel', atClock, timely⟩
    | some built =>
      obtain ⟨len, hlen⟩ := built_length_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        seatedNow synPlan built hCold hTx hob
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (1#u8, seatedNow, built) := by
        unfold plan_row
        simp only [hSynTrue, bind_ok, ↓reduceIte, hSeatRun, hPlanSeated, hNoText, hNotLt,
          hSeatedNowEq, hob, seatedNow]
      let after : Tcp M Bf Rn Rw Ow :=
        { s with rows := back (some seatedNow), prepared := .Row i, built := built, clock := effNow s now }
      obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut seatedNow
      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i seatedNow := by
        refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                 key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                 count := sameCount, other := ?_, at_row := ?_ }
        all_goals first
          | intro j dj
            change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some seatedNow)) j = _
            rw [readBack]; simp only [dj, ↓reduceIte]
          | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some seatedNow)) i = _
            rw [readBack]; simp
          | unfold after stepped; split <;> rfl
      have hro : after.reports_owed = (stepped s now).reports_owed := by
        unfold after stepped; split <;> rfl
      have hao : after.advice_owed = (stepped s now).advice_owed := by
        unfold after stepped; split <;> rfl
      have rel' :=
        rel_of_slot_update_in_cs mem nextRel nextReads nextRows
          nextNotBefore nextDue nextSlot update hro hao
          (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
          (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
          (by simp [rowPendingReports, hSeatNowEq]) (by rw [hSeatNowEq])
          (fun inc hmem matched => by
            obtain ⟨_, _, _, trace⟩ := (nextReads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
            exact rmi_seat_syn_iss matched trace.1 trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
              hSeats.2.1 ((inv.syn_una_iss_sync
                (by rcases hSeats.2.1 with hs | hs <;> rw [hs] <;> trivial)).1 hSeats.2.1)
              hSeats.2.2 hStartLo hStartHi rowNowLe hRed (hUrgBase inc) hSeatNowEq)
          (fun _ => TcpLayerTopTimersTickFrame.slotInv_host invSeated rfl
            (by rw [hro]; exact id) (by rw [hao]; exact id))
      exact ⟨1#u8, seatedNow, built, some len, after, es, hPlanRun, Or.inr rfl,
        fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
        fun _ => ⟨len, hlen, rfl, rfl⟩,
        offer_tail_plan_row_some mem now owes noReset hPlanRun hlen, rel', atClock, timely⟩
  · -- Branch 2: `syn_unsent = false`.
    have hSynFalse : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false := by
      simpa [hSeats] using synSpec
    obtain ⟨p, hp⟩ := TcpLayerTopTimersPlan.planOf_total mem laws config key nextRows nextSlot
    cases p with
    | Nothing =>
      left
      have nextRto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
          (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
          row.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ (stepped s now).clock.val + max 1000 row.rtt.rto.val := by
        rw [nextClock]; exact inputs.rto
      obtain ⟨hTailStep, rel', _, _, _, _, _⟩ :=
        TcpLayerTopTimersProgress.offer_tail_planned_nothing_records mem now nextRel nextReads
          nextRows nextNotBefore nextDue nextSlot nextMut clockSettled owes noReset hSynFalse hp nextRto
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (0#u8, { row with owes := false }, s.built) :=
        TcpLayerTopTimersProgress.plan_row_nothing_spec mem row s.key s.built (effNow s now) hSynFalse hp
      have afterEq : ({ stepped s now with rows := back (some { row with owes := false }) } : Tcp M Bf Rn Rw Ow) =
          { s with rows := back (some { row with owes := false }), clock := effNow s now } := by
        unfold stepped effNow; split <;> rfl
      rw [afterEq] at rel'
      exact ⟨0#u8, { row with owes := false }, s.built, none,
        { s with rows := back (some { row with owes := false }), clock := effNow s now }, es,
        hPlanRun, Or.inl rfl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
        offer_tail_plan_row_none mem now owes noReset hPlanRun, rel', atClock, timely⟩
    | Held =>
      left
      have hPrevFloor : row.timers.persist ≠ seq.FAR →
          ∃ armedAt, armedAt ≤ (effNow (stepped s now) now).val ∧
            min (armedAt + 1) seq.FAR.val ≤ row.timers.persist.val := by
        intro hfin
        obtain ⟨_, _, _, four⟩ := plan_held_four_tuple mem row hp
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          inc, last, matched, _⟩ := bounds four
        obtain ⟨at_, before, fl⟩ := inv.persist_floor inc
          ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, last, matched⟩ hfin
        exact ⟨at_, before.trans (by rw [clockSettled, nextClock]; exact rowNowLe), fl⟩
      have hRtoPos : 1 ≤ row.rtt.rto.val := by
        obtain ⟨_, _, _, four⟩ := plan_held_four_tuple mem row hp
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlo, _⟩ := bounds four
        omega
      obtain ⟨persist, wake, hHold, hSettled, hFloor, hArmed, _, _, hWake, hRmi⟩ :=
        TcpLayerTopTimersProgress.offer_tail_held_timers_spec mem (stepped s now) i now row row back false
          owes noReset hSynFalse rfl hp hPrevFloor hRtoPos
      rw [clockSettled] at hHold hFloor hArmed hWake
      let nextRow : conn.Conn Bf Rn :=
        { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
      let after : Tcp M Bf Rn Rw Ow :=
        { s with rows := back (some nextRow), clock := effNow s now }
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (0#u8, nextRow, s.built) := by
        unfold plan_row
        rw [hSynFalse, bind_ok, ite_eq_right (by decide), bind_ok,
          show output.Conn.plan _ _ _ _ row = ok .Held from hp, bind_ok]
        rw [nextClock] at hHold
        exact hHold.symm ▸ by simp [nextRow, bind_ok]
      have hTail : TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (none, after) :=
        offer_tail_plan_row_none mem now owes noReset hPlanRun
      obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
        refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                 key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                 count := sameCount, other := ?_, at_row := ?_ }
        all_goals first
          | intro j dj
            change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j = _
            rw [readBack]; simp only [dj, ↓reduceIte]
          | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
            rw [readBack]; simp
          | unfold after stepped; split <;> rfl
      have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
        unfold after stepped; split <;> exact id
      have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
        unfold after stepped; split <;> exact id
      obtain ⟨rel', _, _, _⟩ :=
        TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows
          nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl
          (fun _ matched => hRmi (bufLaw laws) (runsLaw laws) matched)
          (fun invariant =>
            TcpLayerTopTimersTickFrame.slotInv_host
              (slotInv_held mem nextRows invariant nextSlot noReset hp hSettled hFloor hArmed hWake
                (fun _ matched => hRmi (bufLaw laws) (runsLaw laws) matched)
                (by rw [nextClock]; exact inputs.rto))
              update.clock hro hao)
      exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
        fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
        hTail, rel', atClock, timely⟩
    | Segment plan =>
      have four := plan_segment_four_tuple
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hp
      obtain ⟨hRing, hEarly, hShift, hWnd, hMss, hCold, hTx⟩ := build_inputs_of_slotInv mem inv four
      have hCongMss : row.incarnation.congestion.mss.val ≤ 65535 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcw, _⟩ := bounds four
        exact hcw.1
      -- First classify whether `plan_row` triggers `PLAN_AGAIN` (idle restart shrinking `cwnd`)
      -- or continues with `row2 = { row with incarnation.cc := cc }`.
      have hGuard :
          (∃ cc : conn.Cc,
            let row2 : conn.Conn Bf Rn := { row with incarnation.cc := cc }
            (¬ plan.text > 0#u64 ∧ row = row2) ∨
              (plan.text > 0#u64 ∧ ∃ idle rto : U64,
                seq.sub0 (effNow s now) row.incarnation.last_send = ok idle ∧
                conn.Conn.rto_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok rto ∧
                ((¬ idle > rto ∧ row = row2) ∨
                  (idle > rto ∧ output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (false, row2))))) ∨
          (∃ restarted : conn.Conn Bf Rn,
            plan.text > 0#u64 ∧
            output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (true, restarted) ∧
            plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                ok (PLAN_AGAIN, restarted, s.built) ∧
            restarted.incarnation.congestion.cwnd.val = initialWindow restarted.incarnation.congestion.mss.val ∧
            restarted.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
            restarted.owes = true ∧ restarted.reset = .None) := by
        by_cases hPos : plan.text > 0#u64
        · obtain ⟨idle, hidle, _⟩ := TcpLayerTopTimersPlan.sub0_exists (effNow s now) row.incarnation.last_send
          obtain ⟨rto, hrto, _⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
          by_cases hgt : idle > rto
          · obtain ⟨reduced, row2, hRest, hFalse, hTrue, _⟩ :=
              restart_after_idle_total mem row (effNow s now) hCongMss
            cases reduced with
            | false =>
              obtain ⟨cc, rfl⟩ := hFalse rfl
              exact Or.inl ⟨cc, Or.inr ⟨hPos, idle, rto, hidle, hrto, Or.inr ⟨hgt, hRest⟩⟩⟩
            | true =>
              obtain ⟨hcw, hme, how, hrs⟩ := hTrue rfl
              have hPlanAgain : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                    ok (PLAN_AGAIN, row2, s.built) := by
                unfold plan_row
                simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
                rw [show output.Conn.plan _ _ _ _ row = ok (.Segment plan) from hp, bind_ok]
                simp only [hPos, ↓reduceIte, hidle, hrto, hgt, hRest, bind_ok, uncurry_apply_pair]
              exact Or.inr ⟨row2, hPos, hRest, hPlanAgain, hcw, hme, by rwa [owes] at how, by rwa [noReset] at hrs⟩
          · exact Or.inl ⟨row.incarnation.cc, Or.inr ⟨hPos, idle, rto, hidle, hrto, Or.inl ⟨hgt, rfl⟩⟩⟩
        · exact Or.inl ⟨row.incarnation.cc, Or.inl ⟨hPos, rfl⟩⟩
      rcases hGuard with ⟨cc, hCont⟩ | ⟨restarted, hPos, hRest, hPlanAgain, hcw, hme, how2, hrs2⟩
      · -- Non-`PLAN_AGAIN` pass with `row2 = { row with incarnation.cc := cc }`.
        left
        let row2 : conn.Conn Bf Rn := { row with incarnation.cc := cc }
        have hBuildPlan : ∃ ob, output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with now := effNow s now } plan = ok ob := by
          refine build_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (runsLaw laws)
            { row2 with now := effNow s now } plan hRing hEarly hShift hWnd ?_
          intro hnoSyn
          by_cases hss : row.state = .SynSent
          · exact (plan_segment_synSent_syn
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              row plan hss hp hnoSyn).elim
          · exact hMss hss
        -- Helper to finish any branch that writes `{ row2 with now := effNow s now }` with `plan`.
        have finishNowBump :
            (∀ ob, output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with now := effNow s now } plan = ok ob →
              match ob with
              | none => plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                    ok (0#u8, { row2 with now := effNow s now }, s.built)
              | some b => plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                    ok (1#u8, { row2 with now := effNow s now }, b)) →
            ∃ flags selected nextBuilt length after events,
              plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                  ok (flags, selected, nextBuilt) ∧
              (flags = 0#u8 ∨ flags = 1#u8) ∧
              (flags = 0#u8 → nextBuilt = s.built ∧ length = none ∧
                after = { s with rows := back (some selected), clock := effNow s now }) ∧
              (flags = 1#u8 → ∃ len, output.Built.length nextBuilt = ok len ∧ length = some len ∧
                after = { s with rows := back (some selected), prepared := .Row i, built := nextBuilt, clock := effNow s now }) ∧
              TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (length, after) ∧
              TcpTopRel mem laws config key after (l ++ events) h ∧
              r.At (r.clock l now) events ∧
              OnTime r l events (r.clock l now) (r.clock l now) := by
          intro hPlanBranch
          obtain ⟨ob, hob⟩ := hBuildPlan
          let nextRow : conn.Conn Bf Rn := { row2 with now := effNow s now }
          obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
          -- First step: update `cc` on `(stepped s now)` (preserving `TcpTopRel`), then bump `now`.
          obtain ⟨sameCountCC, readBackCC⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut row2
          let sCC : Tcp M Bf Rn Rw Ow := { stepped s now with rows := back (some row2) }
          have updCC : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) sCC i row2 := by
            refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
                     key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
                     count := sameCountCC, other := ?_, at_row := ?_ }
            · intro j dj
              change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row2)) j = _
              rw [readBackCC]; simp only [dj, ↓reduceIte]
            · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row2)) i = _
              rw [readBackCC]; simp
          obtain ⟨relCC, _, _, _⟩ :=
            TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows
              nextNotBefore nextDue nextSlot updCC id id rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ matched => rmi_update_cc matched cc)
              (fun invariant => slotInv_update_cc mem invariant cc)
          obtain ⟨cntN, hCntN, hLtN, _⟩ := nextSlot
          have slotCC : SlotSome mem sCC i row2 :=
            ⟨cntN, sameCountCC.trans hCntN, hLtN, updCC.at_row⟩
          cases ob with
          | none =>
            let after : Tcp M Bf Rn Rw Ow := { s with rows := back (some nextRow), clock := effNow s now }
            have update : TcpLayerTopTimersTickFrame.SlotUpdate mem sCC after i nextRow := by
              refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                       key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                       count := sameCount.trans sameCountCC.symm, other := ?_, at_row := ?_ }
              all_goals first
                | intro j dj
                  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j =
                    mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row2)) j
                  rw [readBack, readBackCC]; simp only [dj, ↓reduceIte]
                | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
                  rw [readBack]; simp
                | unfold after sCC stepped; split <;> rfl
            have kept := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump relCC slotCC update
              (by unfold after sCC stepped; split <;> rfl) (by unfold after sCC stepped; split <;> rfl)
              rowNowLe (by rw [nextClock])
            exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanBranch none hob, Or.inl rfl,
              fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
              offer_tail_plan_row_none mem now owes noReset (hPlanBranch none hob), kept, atClock, timely⟩
          | some built =>
            obtain ⟨len, hlen⟩ := built_length_total
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              nextRow plan built hCold hTx hob
            let after : Tcp M Bf Rn Rw Ow :=
              { s with rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
            have update : TcpLayerTopTimersTickFrame.SlotUpdate mem sCC after i nextRow := by
              refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                       key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                       count := sameCount.trans sameCountCC.symm, other := ?_, at_row := ?_ }
              all_goals first
                | intro j dj
                  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j =
                    mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row2)) j
                  rw [readBack, readBackCC]; simp only [dj, ↓reduceIte]
                | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
                  rw [readBack]; simp
                | unfold after sCC stepped; split <;> rfl
            have kept := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump relCC slotCC update
              (by unfold after sCC stepped; split <;> rfl) (by unfold after sCC stepped; split <;> rfl)
              rowNowLe (by rw [nextClock])
            exact ⟨1#u8, nextRow, built, some len, after, es, hPlanBranch (some built) hob, Or.inr rfl,
              fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
              fun _ => ⟨len, hlen, rfl, rfl⟩,
              offer_tail_plan_row_some mem now owes noReset (hPlanBranch (some built) hob) hlen, kept, atClock, timely⟩
        by_cases hEarlier : plan.seq < row2.send.max
        · by_cases hOcc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true
          · -- Retransmission candidate: run `check_retrans_r1_r2` on `row2`.
            obtain ⟨allow, checked, hCheck, hDenied, hAllowed⟩ :=
              TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                row2 (effNow s now)
            cases allow with
            | true =>
              have hEqRow : checked = row2 := (hAllowed rfl).1
              subst checked
              apply finishNowBump
              intro ob hob
              cases ob <;> (
                unfold plan_row
                simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
                rw [show output.Conn.plan _ _ _ _ row = ok (.Segment plan) from hp, bind_ok]
                rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, idle, rto, hidle, hrto, hbr⟩
                · have hrow2 : row2 = row := hreq.symm
                  rw [hrow2] at hEarlier hCheck hob ⊢
                  simp only [hnt, ↓reduceIte, hEarlier, lift, bind_ok, hOcc, hCheck,
                    uncurry_apply_pair, clockUpd, hob, ite_self]
                · rcases hbr with ⟨hngt, hreq⟩ | ⟨hgt, hrest⟩
                  · have hrow2 : row2 = row := hreq.symm
                    rw [hrow2] at hEarlier hCheck hob ⊢
                    simp only [ht, ↓reduceIte, hidle, hrto, hngt, hEarlier, lift, bind_ok, hOcc, hCheck,
                      uncurry_apply_pair, clockUpd, hob, ite_self]
                  · dsimp only [row2] at hEarlier hCheck hob ⊢
                    simp only [ht, ↓reduceIte, hidle, hrto, hgt, hrest, bind_ok, uncurry_apply_pair,
                      Bool.false_eq_true, hEarlier, lift, hOcc, hCheck, clockUpd, hob, ite_self])
            | false =>
              obtain ⟨hBlocked, _⟩ := hDenied rfl
              obtain ⟨wake, whenReached, whenNotReached, hDeniedPlan⟩ :=
                TcpLayerTopTimersEmitRow.plan_row_denied_shape
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row row row2 checked s.key s.built (effNow s now) false plan
                  hSynFalse rfl hp hCont hEarlier hOcc hCheck
              let reached : Prop := row2.timers.persist.val ≤ (effNow s now).val ∧ row2.timers.persist.val < seq.FAR.val
              let current : conn.Conn Bf Rn :=
                { row2 with
                  incarnation.resend := .No,
                  incarnation.timers := { row2.timers with
                    persist := if reached then seq.FAR else row2.timers.persist,
                    wake := wake } }
              obtain ⟨ackOpt, hAckRun, hAckSome⟩ := TcpLayerTopTimersPlan.plan_ack_total
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst current
              have hClkEq : (if effNow s now > current.now then effNow s now else current.now) = effNow s now := by
                have hcur : current.now = row.now := rfl
                rw [hcur]
                split
                · rfl
                · rename_i hng; have : ¬ row.now.val < (effNow s now).val := hng
                  exact UScalar.eq_of_val_eq (by omega)
              cases ackOpt with
              | none =>
                have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                      ok (0#u8, { current with owes := false }, s.built) := by
                  rw [hDeniedPlan, hAckRun, bind_ok]
                have hNoAckOwed : row2.state ≠ .Closed → row2.state ≠ .Listen → row2.state ≠ .SynSent →
                    row2.ack_owed = false := by
                  intro h1 h2 h3
                  cases ha : row2.ack_owed with
                  | false => rfl
                  | true =>
                    obtain ⟨p', hp'⟩ := hAckSome ha h1 h2 h3
                    cases hp'
                have hUnaLtMax : row2.send.una.val < row2.send.max.val := by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
                  obtain ⟨_, hIU, hUN, hNM, _⟩ := bounds four
                  have hle := plan_segment_occupies_una_le
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                    (runsLaw laws) row plan hIU hUN hNM hp hOcc
                  have hlt : plan.seq.val < row.incarnation.send.max.val := hEarlier
                  change row.incarnation.send.una.val < row.incarnation.send.max.val
                  omega
                let nextRow : conn.Conn Bf Rn := { current with owes := false }
                let after : Tcp M Bf Rn Rw Ow :=
                  { s with rows := back (some nextRow), clock := effNow s now }
                obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
                have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                  refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                           key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                           count := sameCount, other := ?_, at_row := ?_ }
                  all_goals first
                    | intro j dj
                      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j = _
                      rw [readBack]; simp only [dj, ↓reduceIte]
                    | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
                      rw [readBack]; simp
                    | unfold after stepped; split <;> rfl
                have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
                  unfold after stepped; split <;> exact id
                have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
                  unfold after stepped; split <;> exact id
                have hRmiNoAck : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row inc →
                    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) nextRow inc :=
                  fun _ matched => (rmi_denied_shape_update (rmi_update_cc matched cc)
                    (if reached then seq.FAR else row2.timers.persist) wake (effNow s now) rowNowLe).1
                have hRmiNoAck2 : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row2) row2 inc →
                    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row2) nextRow inc :=
                  fun _ matched => (rmi_denied_shape_update matched
                    (if reached then seq.FAR else row2.timers.persist) wake (effNow s now) rowNowLe).1
                obtain ⟨rel', _, _, _⟩ :=
                  TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows
                    nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl hRmiNoAck
                    (fun invariant => by
                      have invEq : SlotInv laws config key cs (l ++ es) (effNow s now)
                          (stepped s now).reports_owed (stepped s now).advice_owed i row2 := by
                        rw [nextClock] at invariant
                        exact slotInv_update_cc mem invariant cc
                      exact TcpLayerTopTimersTickFrame.slotInv_host
                        (slotInv_denied_no_ack mem nextReads invEq noReset four hUnaLtMax hBlocked.1
                          hBlocked.2.2.2.2 hNoAckOwed whenReached whenNotReached hRmiNoAck2
                          inputs.rto inputs.deniedClean)
                        rfl hro hao)
                exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
                  fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
                  offer_tail_plan_row_none mem now owes noReset hPlanRun, rel', atClock, timely⟩
              | some ack =>
                let nextRow : conn.Conn Bf Rn := { current with now := effNow s now }
                have hNotSyn : row.state ≠ .SynSent := by
                  intro hss
                  unfold output.Conn.plan_ack at hAckRun
                  simp only [current, row2, hss, bind_ok, not_true_eq_false, decide_false,
                    Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hAckRun
                  cases ok_inj hAckRun
                have hBuildAck : ∃ ob, output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst nextRow ack = ok ob :=
                  build_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (runsLaw laws)
                    nextRow ack hRing hEarly hShift hWnd (fun _ => hMss hNotSyn)
                obtain ⟨ob, hob⟩ := hBuildAck
                have hRmiAck : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row inc →
                    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) nextRow inc :=
                  fun _ matched => (rmi_denied_shape_update (rmi_update_cc matched cc)
                    (if reached then seq.FAR else row2.timers.persist) wake (effNow s now) rowNowLe).2
                obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
                cases ob with
                | none =>
                  have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                        ok (0#u8, nextRow, s.built) := by
                    rw [hDeniedPlan, hAckRun, bind_ok]
                    dsimp only
                    rw [hClkEq, hob, bind_ok]
                  let after : Tcp M Bf Rn Rw Ow :=
                    { s with rows := back (some nextRow), clock := effNow s now }
                  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                    refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                             key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                             count := sameCount, other := ?_, at_row := ?_ }
                    all_goals first
                      | intro j dj
                        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j = _
                        rw [readBack]; simp only [dj, ↓reduceIte]
                      | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
                        rw [readBack]; simp
                      | unfold after stepped; split <;> rfl
                  have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
                    unfold after stepped; split <;> exact id
                  have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
                    unfold after stepped; split <;> exact id
                  obtain ⟨rel', _, _, _⟩ :=
                    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows
                      nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl hRmiAck
                      (fun invariant => by
                        have tr := TcpLayerTopTimersProgress.slotInv_denied_ack_selected mem
                          (slotInv_update_cc mem invariant cc) owes four
                          (effNow s now) wake (by rw [nextClock]) whenReached whenNotReached
                        dsimp only at tr; rw [hClkEq] at tr
                        exact TcpLayerTopTimersTickFrame.slotInv_host tr rfl hro hao)
                  exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
                    fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
                    offer_tail_plan_row_none mem now owes noReset hPlanRun, rel', atClock, timely⟩
                | some built =>
                  obtain ⟨len, hlen⟩ := built_length_total
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                    nextRow ack built hCold hTx hob
                  have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                        ok (1#u8, nextRow, built) := by
                    rw [hDeniedPlan, hAckRun, bind_ok]
                    dsimp only
                    rw [hClkEq, hob, bind_ok]
                  let after : Tcp M Bf Rn Rw Ow :=
                    { s with rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
                  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                    refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                             key_eq := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                             count := sameCount, other := ?_, at_row := ?_ }
                    all_goals first
                      | intro j dj
                        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j = _
                        rw [readBack]; simp only [dj, ↓reduceIte]
                      | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
                        rw [readBack]; simp
                      | unfold after stepped; split <;> rfl
                  have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
                    unfold after stepped; split <;> exact id
                  have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
                    unfold after stepped; split <;> exact id
                  obtain ⟨rel', _, _, _⟩ :=
                    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows
                      nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl hRmiAck
                      (fun invariant => by
                        have tr := TcpLayerTopTimersProgress.slotInv_denied_ack_selected mem
                          (slotInv_update_cc mem invariant cc) owes four
                          (effNow s now) wake (by rw [nextClock]) whenReached whenNotReached
                        dsimp only at tr; rw [hClkEq] at tr
                        exact TcpLayerTopTimersTickFrame.slotInv_host tr rfl hro hao)
                  exact ⟨1#u8, nextRow, built, some len, after, es, hPlanRun, Or.inr rfl,
                    fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
                    fun _ => ⟨len, hlen, rfl, rfl⟩,
                    offer_tail_plan_row_some mem now owes noReset hPlanRun hlen, rel', atClock, timely⟩
          · -- Pure ACK or keepalive (`occupies = false`): skips `check_retrans_r1_r2`.
            have hOccF : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false :=
              Bool.eq_false_iff.mpr hOcc
            have hTextNotPos : ¬ plan.text > 0#u64 := by
              intro hpos; simp [hpos] at hOccF
            have hFlagsZero : ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8) = false := by
              simpa [hTextNotPos] using hOccF
            apply finishNowBump
            intro ob hob
            cases ob <;> (
              unfold plan_row
              simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
              rw [show output.Conn.plan _ _ _ _ row = ok (.Segment plan) from hp, bind_ok]
              rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, _, _, _, _, _⟩
              · have hrow2 : row2 = row := hreq.symm
                rw [hrow2] at hEarlier hob ⊢
                simp only [hnt, ↓reduceIte, hEarlier, lift, bind_ok, hFlagsZero, decide_false,
                  Bool.false_or, Bool.false_eq_true, clockUpd, hob]
              · exact (hTextNotPos ht).elim)
        · -- Fresh segment (`¬ plan.seq < row2.send.max`): skips `check_retrans_r1_r2`.
          apply finishNowBump
          intro ob hob
          cases ob <;> (
            unfold plan_row
            simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
            rw [show output.Conn.plan _ _ _ _ row = ok (.Segment plan) from hp, bind_ok]
            rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, idle, rto, hidle, hrto, hbr⟩
            · have hrow2 : row2 = row := hreq.symm
              rw [hrow2] at hEarlier hob ⊢
              simp only [hnt, ↓reduceIte, hEarlier, clockUpd, bind_ok, hob]
            · rcases hbr with ⟨hngt, hreq⟩ | ⟨hgt, hrest⟩
              · have hrow2 : row2 = row := hreq.symm
                rw [hrow2] at hEarlier hob ⊢
                simp only [ht, ↓reduceIte, hidle, hrto, hngt, hEarlier, clockUpd, bind_ok, hob]
              · dsimp only [row2] at hEarlier hob ⊢
                simp only [ht, ↓reduceIte, hidle, hrto, hgt, hrest, bind_ok, uncurry_apply_pair,
                  Bool.false_eq_true, hEarlier, clockUpd, hob])
      · -- `PLAN_AGAIN` pass (`restart_after_idle` reduced `cwnd` to `initialWindow`).
        exact Or.inr ⟨plan, restarted, hSynFalse, hp, hPos, hRest, hPlanAgain, hcw, hme, how2, hrs2⟩

/-- Complete `offerTail` discharge across every planner branch — including the two-call
`PLAN_AGAIN` → final code `{0#u8, 1#u8}` idle-restart retry (`IdleRestartReceipt`). -/
theorem offer_tail_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowInputs r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ length after events,
      TcpLayerTopTimersProgress.offerTail mem s i now row back = ok (length, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  by_cases quiet : row.owes = false ∨ row.reset ≠ .None
  · exact TcpLayerTopTimersProgressWrap.offer_tail_reset_or_quiet_records mem now rel slot mutable quiet
  · have owes : row.owes = true := by
      cases ho : row.owes with
      | true => rfl
      | false => exact (quiet (Or.inl ho)).elim
    have noReset : row.reset = .None := by
      by_contra hne; exact quiet (Or.inr hne)
    rcases offer_tail_single_pass mem now rel reads rows notBefore due slot mutable owes noReset
        (offerInputs now rel slot) with
      ⟨_, _, _, length, after, events, _, _, _, _, hTail, hRel, hAt, hOn⟩ |
      ⟨plan, restarted, hSynFalse, hp, hPos, hRest, hPlanAgain, hCwndInit, hMssEq, hOwes2, hNoReset2⟩
    · exact ⟨length, after, events, hTail, hRel, hAt, hOn⟩
    · -- Two-call `PLAN_AGAIN` path: apply `idleRestart`, then run `offer_tail_single_pass` on `restarted`.
      obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows, nextNotBefore, nextDue,
        atClock, timely⟩ :=
        TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore due
      let es : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
      have nextSlot : SlotSome mem (stepped s now) i row := by
        unfold SlotSome; rw [sameRows]; exact slot
      have nextMut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (stepped s now).rows i =
          ok (some row, back) := by rwa [sameRows]
      have clockSettled : effNow (stepped s now) now = (stepped s now).clock := by
        have clockGe : now.val ≤ (stepped s now).clock.val := by
          rw [nextClock, effNow_val]; exact Nat.le_max_left _ _
        unfold effNow; exact ite_eq_right (Nat.not_lt_of_ge clockGe)
      have hEffStep : effNow (stepped s now) now = effNow s now := clockSettled.trans nextClock
      obtain ⟨esIdle, csIdle, hRel2, hReads2, hRows2, hNb2, hDue2, hAtIdle, hOnIdle⟩ :=
        idleRestart now nextRel nextReads nextRows nextNotBefore nextDue nextSlot nextMut
          clockSettled.symm owes noReset hSynFalse hp hPos (by rwa [hEffStep])
      let s2 : Tcp M Bf Rn Rw Ow := { stepped s now with rows := back (some restarted) }
      obtain ⟨sameCountR, readBackR⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut restarted
      have hRead2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some restarted) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some restarted)) i = _
        rw [readBackR]; simp
      obtain ⟨cntN, hCntN, hLtN, _⟩ := nextSlot
      have hSlot2 : SlotSome mem s2 i restarted :=
        ⟨cntN, sameCountR.trans hCntN, hLtN, hRead2⟩
      obtain ⟨found2, back2, act2, mut2⟩ := laws.rows.1 s2.rows i
      rw [hRead2] at act2; obtain rfl := ok_inj act2
      have hEff2 : effNow s2 now = effNow s now := by
        change effNow { stepped s now with rows := back (some restarted) } now = _
        unfold effNow; exact hEffStep
      have hEffClk : (effNow s now).val = r.clock l now :=
        TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
      have hClk2 : r.clock ((l ++ es) ++ esIdle) now = r.clock l now := by
        have hlt := TcpLayerTopTimersReset.effNow_eq_clock now hRel2.clock_inv
        rw [← hlt, hEff2, hEffClk]
      rcases offer_tail_single_pass mem now hRel2 hReads2 hRows2 hNb2 hDue2 hSlot2 mut2 hOwes2 hNoReset2
          (offerInputs now hRel2 hSlot2) with
        ⟨flags2, selected2, nextBuilt2, length2, after2, events2, hPlan2, hF01, hF0, hF1, _, hRelF, hAtF, hOnF⟩ |
        ⟨plan2, restarted2, _, _, _, hRest2, _, _, _, _, _⟩
      · have hS2Key : s2.key = s.key := by unfold s2 stepped; split <;> rfl
        have hS2Built : s2.built = s.built := by unfold s2 stepped; split <;> rfl
        rw [hEff2, hS2Key, hS2Built] at hPlan2
        rw [hClk2] at hAtF hOnF
        obtain ⟨sameCount1, readBack1⟩ := laws.rows.2.1 s.rows i row back mutable selected2
        obtain ⟨sameCount2, readBack2⟩ := laws.rows.2.1 s2.rows i restarted back2 mut2 selected2
        have hObsRows : ∀ (prep : Prepared) (blt : output.Built),
            TcpLayerTopDataGeneralDefs.TcpObsEq mem
              { s with rows := back (some selected2), prepared := prep, built := blt, clock := effNow s now }
              { s2 with rows := back2 (some selected2), prepared := prep, built := blt, clock := effNow s2 now } := by
          intro prep blt
          refine ⟨?_, ?_, fun j => ?_⟩
          · rw [hEff2]; unfold s2 stepped; split <;> rfl
          · rw [sameCount1, sameCount2, sameCountR, sameRows]
          · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some selected2)) j =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some selected2)) j
            rw [readBack1, readBack2]
            by_cases hj : j = i
            · simp [hj]
            · simp only [hj, ↓reduceIte]
              change _ = mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some restarted)) j
              rw [readBackR]; simp only [hj, ↓reduceIte, sameRows]
        have hEventsAt : r.At (r.clock l now) (es ++ esIdle ++ events2) := by
          intro e hmem t ht
          rcases List.mem_append.mp hmem with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact atClock e h1 t ht
            · rw [← hEffClk, ← hEffStep]; exact hAtIdle e h2 t ht
          · exact hAtF e h3 t ht
        have hEventsOn : OnTime r l (es ++ esIdle ++ events2) (r.clock l now) (r.clock l now) := by
          intro hrec
          have h1 := timely hrec
          have h2 := hOnIdle (by rwa [hEffStep, hEffClk])
          have h3 := hOnF (by simpa only [List.append_assoc, hEffStep, hEffClk] using h2)
          simpa only [List.append_assoc] using h3
        rcases hF01 with rfl | rfl
        · obtain ⟨hBuiltEq, rfl, hAfter2Eq⟩ := hF0 rfl
          rw [hS2Built] at hBuiltEq
          subst hBuiltEq
          let afterFinal : Tcp M Bf Rn Rw Ow :=
            { s with rows := back (some selected2), clock := effNow s now }
          have hObs : TcpLayerTopDataGeneralDefs.TcpObsEq mem afterFinal after2 := by
            rw [hAfter2Eq]
            have h1 := hObsRows s.prepared s.built
            refine ⟨?_, h1.2.1, h1.2.2⟩
            change { s with rows := back2 (some selected2), clock := effNow s now } =
              { s2 with rows := back2 (some selected2), clock := effNow s2 now }
            rw [hEff2]; unfold s2 stepped; split <;> rfl
          have hRelFinal := TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq hObs hRelF
          exact ⟨none, afterFinal, es ++ esIdle ++ events2,
            offer_tail_plan_row_replan_none mem now owes noReset hPlanAgain hPlan2,
            by simpa only [List.append_assoc] using hRelFinal, hEventsAt, hEventsOn⟩
        · obtain ⟨len, hlen, rfl, hAfter2Eq⟩ := hF1 rfl
          let afterFinal : Tcp M Bf Rn Rw Ow :=
            { s with rows := back (some selected2), prepared := .Row i, built := nextBuilt2, clock := effNow s now }
          have hObs : TcpLayerTopDataGeneralDefs.TcpObsEq mem afterFinal after2 := by
            rw [hAfter2Eq]
            exact hObsRows (.Row i) nextBuilt2
          have hRelFinal := TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq hObs hRelF
          exact ⟨some len, afterFinal, es ++ esIdle ++ events2,
            offer_tail_plan_row_replan_some mem now owes noReset hPlanAgain hPlan2 hlen,
            by simpa only [List.append_assoc] using hRelFinal, hEventsAt, hEventsOn⟩
      · -- Contradiction: `restarted` already has `cwnd = initialWindow mss`, so `restart_after_idle` cannot return `true`.
        exfalso
        have four := plan_segment_four_tuple
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hp
        have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot
        have hMssLe : restarted.incarnation.congestion.mss.val ≤ 65535 := by
          rw [hMssEq]
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := inv.slot_wf
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcw, _⟩ := bounds four
          exact hcw.1
        obtain ⟨red2, _, hRun2, _, _, hFalseOfLe⟩ :=
          restart_after_idle_total mem restarted (effNow s2 now) hMssLe
        have hEqRed : red2 = true := (Prod.mk.inj (ok_inj (hRun2.symm.trans hRest2))).1
        have hFalse : red2 = false := hFalseOfLe (Nat.le_of_eq hCwndInit)
        rw [hEqRed] at hFalse; cases hFalse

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
    let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    ∃ ticked planned planBack esTick cs',
      Tcp.offer mem s i now = TcpLayerTopTimersProgress.offerTail mem ticked i now planned planBack ∧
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

/-- Complete `Tcp.offer` discharge at a single state `(s, l, h, now, i, row)` covering
not-due, due+deferred, and due+not-deferred (`DueOfferReceipt`, discharged by
`TcpLayerTopTimersTickRtoOk.offer_due_records`). -/
theorem offer_row_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (dueOffer : DueOfferReceipt mem laws config key)
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowInputs r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ length after events,
      Tcp.offer mem s i now = ok (length, after) ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨cs, reads, rows, notBefore, due⟩ := rel.witness
  have ⟨count, counted, inside, read⟩ := slot
  obtain ⟨found, back, actual, mutable⟩ := laws.rows.1 s.rows i
  rw [read] at actual; obtain rfl := ok_inj actual
  by_cases hDue : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val
  · by_cases hDef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
    · -- Branch A3: due & not deferred -> `DueOfferReceipt` -> `offer_tail_records`.
      obtain ⟨ticked, planned, planBack, esTick, csT, hCall, hSlotT, hMutT, hTickClock,
        hRelT, hReadsT, hRowsT, hNbT, hDueT, hAtTick, hOnTick, hAtClk, hOnClk⟩ :=
        dueOffer now rel reads rows notBefore due slot mutable hDue hDef
      have hEffClk : (effNow s now).val = r.clock l now :=
        TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
      have hClockTickEq : r.clock (l ++ (if now > s.clock then [.clockTick now.val] else []) ++ esTick) now =
          r.clock l now := by
        have hlt := TcpLayerTopTimersReset.effNow_eq_clock now hRelT.clock_inv
        have heff : effNow ticked now = effNow s now := by
          unfold effNow
          rw [hTickClock]
          have hge : now.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_left _ _
          exact ite_eq_right (Nat.not_lt_of_ge hge)
        rw [← hlt, heff, hEffClk]
      obtain ⟨length, after, esTail, hTail, hRelA, hAtTail, hOnTail⟩ :=
        offer_tail_records mem now hRelT hReadsT hRowsT hNbT hDueT hSlotT hMutT
          idleRestart offerInputs
      rw [hClockTickEq] at hAtTail hOnTail
      let clkEv : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
      refine ⟨length, after, clkEv ++ esTick ++ esTail, hCall.trans hTail, ?_, ?_, ?_⟩
      · simpa only [List.append_assoc] using hRelA
      · intro e hmem t ht
        rcases List.mem_append.mp hmem with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hAtClk e h1 t ht
          · rw [← hEffClk]; exact hAtTick e h2 t ht
        · exact hAtTail e h3 t ht
      · intro hrec
        have h1 := hOnClk hrec
        have h2 := hOnTick (by rwa [hEffClk])
        have h3 := hOnTail (by simpa only [List.append_assoc, hEffClk] using h2)
        simpa only [List.append_assoc] using h3
    · -- Branch A2: due & deferred -> skip tick -> `offer_tail_records`.
      let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
      have hObs1 := same_row_obs mem laws read mutable
      have hRead1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row written.rows i = ok (some row) :=
        (hObs1.2.2 i).trans read
      obtain ⟨rel1, rows1, nb1, due1⟩ :=
        TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records hObs1 rel reads rows notBefore due
      obtain ⟨_, sameRowsC, clockC, _, relC, readsC, rowsC, nbC, dueC, atClk, onClk⟩ :=
        TcpLayerTopTimersReset.step_clock_rel_with_reads now rel1 reads rows1 nb1 due1
      let clocked := stepped written now
      have hClockedEq : clocked = { written with clock := effNow s now } := by
        unfold clocked stepped effNow
        change (if now > s.clock then { written with clock := now } else written) =
          { written with clock := if now > s.clock then now else s.clock }
        split <;> rfl
      obtain ⟨found1, back1, act1, mut1⟩ := laws.rows.1 written.rows i
      rw [hRead1] at act1; obtain rfl := ok_inj act1
      have hObs2 := same_row_obs mem laws hRead1 mut1
      have hRead2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back1 (some row)) i = ok (some row) :=
        (hObs2.2.2 i).trans hRead1
      obtain ⟨found2, back2, act2, mut2⟩ := laws.rows.1 (back1 (some row)) i
      rw [hRead2] at act2; obtain rfl := ok_inj act2
      let ready : Tcp M Bf Rn Rw Ow := { written with rows := back1 (some row), clock := effNow s now }
      have hObsReady : TcpLayerTopDataGeneralDefs.TcpObsEq mem ready clocked := by
        rw [hClockedEq]
        exact ⟨rfl, hObs2.2.1, hObs2.2.2⟩
      obtain ⟨relR, rowsR, nbR, dueR⟩ :=
        TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records hObsReady relC readsC rowsC nbC dueC
      have hSlotR : SlotSome mem ready i row :=
        ⟨count, (hObs2.2.1.trans hObs1.2.1).trans counted, inside, hRead2⟩
      have hCall : Tcp.offer mem s i now =
          TcpLayerTopTimersProgress.offerTail mem ready i now row back2 := by
        rw [TcpLayerTopTimersProgress.offer_of_due mem now mutable hDue,
          TcpLayerTopTimersProgress.offer_after_tick_of_deferred_row mem mut1 hDef mut2]
      have hClockReady : r.clock (l ++ (if now > s.clock then [.clockTick now.val] else [])) now =
          r.clock l now := by
        have hlt := TcpLayerTopTimersReset.effNow_eq_clock now relR.clock_inv
        have hEffClk := TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
        have heff : effNow ready now = effNow s now := by
          unfold effNow
          change (if now > effNow s now then now else effNow s now) = effNow s now
          have hge : now.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_left _ _
          exact ite_eq_right (Nat.not_lt_of_ge hge)
        rw [← hlt, heff, hEffClk]
      obtain ⟨length, after, esTail, hTail, hRelA, hAtTail, hOnTail⟩ :=
        offer_tail_records mem now relR readsC rowsR nbR dueR hSlotR mut2
          idleRestart offerInputs
      rw [hClockReady] at hAtTail hOnTail
      let clkEv : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
      refine ⟨length, after, clkEv ++ esTail, hCall.trans hTail, ?_, ?_, ?_⟩
      · simpa only [List.append_assoc] using hRelA
      · intro e hmem t ht
        exact (List.mem_append.mp hmem).elim (fun h1 => atClk e h1 t ht) (fun h2 => hAtTail e h2 t ht)
      · intro hrec
        simpa only [List.append_assoc] using hOnTail (onClk hrec)
  · -- Branch A1: not due -> `offer_tail_records`.
    have hNotDue : row.timers.wake < seq.FAR → effNow s now < row.timers.wake := fun hfar =>
      Nat.lt_of_not_ge (fun hle => hDue ⟨hle, hfar⟩)
    obtain ⟨length, after, events, hTail, hRelA, hAt, hOn⟩ :=
      offer_tail_records mem now rel reads rows notBefore due slot mutable
        idleRestart offerInputs
    exact ⟨length, after, events, (TcpLayerTopTimersProgress.offer_of_not_due mem now mutable hNotDue).trans hTail,
      hRelA, hAt, hOn⟩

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
`now` or `effNow s now` leaves `r.clock (l ++ prior) asked = r.clock l now`. -/
theorem r_clock_append_of_at
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l prior : List (CallsEv Msg)} {h : List LayerEv}
    (now asked : U64) (rel : TcpTopRel mem laws config key s l h)
    (hAsked : asked = now ∨ asked = effNow s now)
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
    omega
  · unfold Rfc.clock at *
    rw [hEff]
    omega

/-- Full `timerOfferRow`-shaped discharge with the missing `priorAt : r.At (r.clock l now) prior`
forwarded from the scan invariant (`prepare_records_of_empty_queue_offers` /
`prepare_records_of_deferred_owed_offers`). -/
theorem offer_row_records_at_prior
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s current : Tcp M Bf Rn Rw Ow} {l prior : List (CallsEv Msg)} {h : List LayerEv}
    (now asked : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (hAsked : asked = now ∨ asked = effNow s now)
    (currRel : TcpTopRel mem laws config key current (l ++ prior) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) prior)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row current.rows i = ok (some row))
    (dueOffer : DueOfferReceipt mem laws config key)
    (idleRestart : IdleRestartReceipt mem laws config key)
    (offerInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowInputs r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes key
    ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
      TcpTopRel mem laws config key next ((l ++ prior) ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨_, _, rowsC, _, _⟩ := currRel.witness
  obtain ⟨cntC, countedC, _⟩ := rowsC.count_ok
  have hBound : i < cntC := by
    change i.val < cntC.val
    by_contra hge
    have hab := laws.rows.2.2.1 current.rows cntC i countedC (Nat.le_of_not_lt hge)
    rw [read] at hab; cases ok_inj hab
  have hSlot : SlotSome mem current i row := ⟨cntC, countedC, hBound, read⟩
  have hClkEq := r_clock_append_of_at mem now asked rel hAsked priorAt
  obtain ⟨length, next, events, run, kept, timed, onTime⟩ :=
    offer_row_records mem asked currRel hSlot dueOffer idleRestart offerInputs
  rw [hClkEq] at timed onTime
  exact ⟨length, next, events, run, kept, timed, onTime⟩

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
#print axioms offer_tail_records
#print axioms offer_row_records
#print axioms r_clock_append_of_at
#print axioms offer_row_records_at_prior

end TcpLayerTopTimersOfferRow

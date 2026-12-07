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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.OfferRow.SentOctetsNilOfSentNewZero
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Effect.Conn.UpdateStep
import TcpLayer.Effect.Conn.WindowOffered
import TcpLayer.Effect.Conn.WindowOfferedNearLimit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow stepped effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersOfferRow

section Helpers

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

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

theorem options_total (lwE : PoolProofs.Lawful eR eM)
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
      rewrite [conn.Conn.syn_timestamp_offer_eq]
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
      · rewrite [conn.Conn.tx_tsval_eq]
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

/-- `conn.Conn.window_offered` never errors on a row whose window is at most 2^30. -/
private theorem window_offered_total_any (lwB : PoolProofs.Lawful bR bM)
    (row : conn.Conn B E) (hRing : RingWf lwB row.recv_buffer)
    (hShift : row.incarnation.agreed.receive_shift.val ≤ 14)
    (hWnd : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824)
    (hNxt : row.incarnation.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ w, conn.Conn.window_offered bR bM eR eM row = ok w := by
      rewrite [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq]
      obtain ⟨kept, hkept, hkeptv⟩ := TcpLayerTopTimersPlan.sub0_exists
        row.incarnation.recv.edge row.incarnation.recv.next
      obtain ⟨rm, hrm⟩ := room_total bR bM eR eM lwB row hRing
      rw [hkept, bind_ok, hrm, bind_ok]
      by_cases heq : rm = kept
      · simp only [heq, ↓reduceIte]; exact ⟨kept, rfl⟩
      · simp only [heq, ↓reduceIte]
        have hstep : ∃ step, conn.Conn.update_step bR bM eR eM row = ok step ∧
            step.val ≤ 9223372036854775808 := by
          rewrite [conn.Conn.update_step_eq]
          rw [TcpEffect.capacity_lawful lwB, bind_ok]
          obtain ⟨q, hq, _, hq_hi⟩ := ok_of_spec
            (core.num.Usize.div_ceil.spec_bounds (Slice.len (lwB.view row.recv_buffer.storage)) 2#usize (by decide))
          rw [hq, bind_ok]
          simp only [lift, bind_ok]
          obtain ⟨mn, hmn, hmnv⟩ := TcpEffect.min64_exists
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
            have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
            have : sh.val = 2147483648 := by
              rw [hshv]; simp only [UScalar.size, UScalarTy.numBits]; decide
            omega
          obtain ⟨lim, hlim, _⟩ := ok_of_spec (U64.sub_spec (x := seq.LIMIT) (y := sh) hsh_le)
          rw [hlim, bind_ok]
          by_cases hnear : row.incarnation.recv.next >= lim
          · simp only [hnear, ↓reduceIte]
            rewrite [conn.Conn.window_offered_near_limit_eq]
            have hs64 : row.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
              simp only [UScalarTy.numBits]; omega
            obtain ⟨mw, hmw, _, _⟩ := ok_of_spec
              (UScalar.ShiftLeft_spec 65535#u64 row.incarnation.agreed.receive_shift (UScalar.size .U64) hs64 rfl)
            obtain ⟨mn, hmn, _⟩ := TcpEffect.min64_exists rm mw
            have h1le : (1#u64).val ≤ seq.LIMIT.val := by
              have : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
              change 1 ≤ _; omega
            obtain ⟨l1, hl1, _⟩ := ok_of_spec (U64.sub_spec (x := seq.LIMIT) (y := 1#u64) h1le)
            rw [hmw, bind_ok, hmn, bind_ok, lift, bind_ok, hl1, bind_ok]
            split
            · exact ⟨_, rfl⟩
            · have h2le : (2#u64).val ≤ seq.LIMIT.val := by
                have : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
                change 2 ≤ _; omega
              obtain ⟨l2, hl2, hl2v⟩ := ok_of_spec (U64.sub_spec (x := seq.LIMIT) (y := 2#u64) h2le)
              rw [hl2, bind_ok]
              obtain ⟨l3, hl3, _⟩ := ok_of_spec (U64.sub_spec (x := l2) (y := row.incarnation.recv.next) (by
                have h2 : (2#u64 : U64).val = 2 := rfl
                omega))
              exact ⟨l3, hl3⟩
          · simp only [hnear, ↓reduceIte]; exact ⟨rm, rfl⟩
        · simp only [hge, ↓reduceIte]; exact ⟨kept, rfl⟩

theorem window_field_total (lwB : PoolProofs.Lawful bR bM)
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
    obtain ⟨mn, hmn, _⟩ := TcpEffect.min64_exists w 65535#u64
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
    obtain ⟨mn, hmn, _⟩ := TcpEffect.min64_exists ws 65535#u64
    rw [hws, bind_ok, hmn, bind_ok]
    exact ⟨_, rfl⟩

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
        · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (Or.inr (by simp only [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]; decide))⟩
        · exact tail_cold_una_le_or_quiet bR bM eR eM r u m ts_room false plan hle
            (by rw [ite_eq_right Bool.false_ne_true]; exact h)
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); exact Or.inl ⟨hle, Or.inl (Nat.le_refl _), (Or.inr (by simp only [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]; decide))⟩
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
      exact Or.inr (plan_ack_quietAt bR bM eR eM r1 plan (TcpEffect.segment_or_nothing_segment.mp h ▸ ho))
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

theorem plan_open_una_le_or_quiet (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (plan : output.Plan)
    (hIssUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hUnaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (h : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan)) :
    UnaLeHot row plan ∨ QuietAt row plan := by
  cases (TcpEffect.plan_open_effect bR bM eR eM row _).mp h with
  | syn _ ho h =>
    exact plan_syn_una_le_or_quiet bR bM eR eM row _ plan (by simp only [arrive.SYN_eq, arrive.ACK_eq]; decide) hIssUna hUnaNext (TcpEffect.segment_or_nothing_segment.mp h ▸ ho)
  | fresh _ _ h => exact plan_new_una_le_or_quiet bR bM eR eM row plan hUnaNext h
  | owed _ _ h =>
    unfold output.Conn.plan_owed at h
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | none => exact plan_new_una_le_or_quiet bR bM eR eM row plan hUnaNext h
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
                obtain ⟨v, hv, hvv⟩ := TcpEffect.max64_exists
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
              obtain ⟨v, hv, hvv⟩ := TcpEffect.max64_exists row.incarnation.send.una i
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

end Helpers
end TcpLayerTopTimersOfferRow

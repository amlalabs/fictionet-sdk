import TcpLayerTopInv
import TcpLayerTopTimersWake
import TcpLayerTopTimersChosen

/-! # Phase 4: row planning totality, ACK non-emptiness, and `Takes.pull` facts

Pure row-level properties shared by `wake_step`, `progress_step`, and `prepare_step`:
* `planOf_total`: under `RowsInv.slot_wf` (plus the `plan_lost` `cwnd` overflow bound
  pending the 1-line `saturating_add` fix in `output.rs:519`), `output.Conn.plan`
  never fails on any well-formed row.
* `ack_owed_plan_not_nothing`: whenever a non-`Closed`/`Listen`/`SynSent` row has
  `row.incarnation.ack_owed = true`, `planOf mem row = ok p` implies `p ≠ .Nothing`.
* `pull_ne_taken`: `Tcp`'s `Takes.pull` never returns `Pulled.Taken` (discharging
  `progress_step` clause 1 vacuously).
* `pull_clock_le`: `Tcp`'s `Takes.pull` never decreases `s.clock` (discharging
  `progress_step` clause 2).
* `pull_nothing_no_pending`: if `Takes.pull s now = ok (.Nothing, s')` under
  `HostQueueInv`, then every slot in `s` has `row.reports.pending = false`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersWake (planOf far_val)
open TcpLayerTopTimersChosen (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val max64_val sub0_val)
open TcpLayerTopTimersTickRow (seq_sub0_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersPlan

/-! ## `seq` total helpers -/

theorem sub0_exists (a b : U64) : ∃ v, seq.sub0 a b = ok v ∧ v.val = a.val - b.val := by
  exact seq_sub0_spec a b

theorem min64_exists (a b : U64) : ∃ v, seq.min64 a b = ok v ∧ v.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a.val < b.val
  · have h' : a < b := h
    refine ⟨a, by simp [h'], by omega⟩
  · have h' : ¬ (a < b) := h
    refine ⟨b, by simp [h'], by omega⟩

theorem max64_exists (a b : U64) : ∃ v, seq.max64 a b = ok v ∧ v.val = max a.val b.val := by
  unfold seq.max64
  by_cases h : a.val < b.val
  · have h' : a < b := h
    refine ⟨b, by simp [h'], by omega⟩
  · have h' : ¬ (a < b) := h
    refine ⟨a, by simp [h'], by omega⟩

theorem reached_exists (a b : U64) :
    ∃ r, seq.reached a b = ok r ∧ (r = true ↔ a.val ≤ b.val ∧ a.val < seq.FAR.val) := by
  unfold seq.reached
  refine ⟨(a <= b) && (a < seq.FAR), rfl, ?_⟩
  simp [UScalar.le_equiv, UScalar.lt_equiv]

private theorem cast_usize_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hx := x.hBounds
  have hle : UScalarTy.Usize.numBits ≤ 64 := by
    cases System.Platform.numBits_eq with
    | inl h => simp [UScalarTy.numBits, h]
    | inr h => simp [UScalarTy.numBits, h]
  exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hle)

private theorem uscalar_u64_max : UScalar.max .U64 = 18446744073709551615 := by
  scalar_tac

private theorem u64_max_val : U64.max = 18446744073709551615 := by
  scalar_tac

private theorem limit_val : seq.LIMIT.val = 4611686018427387904 := by
  simp [seq.LIMIT]

private theorem cycle_val : seq.CYCLE.val = 4294967296 := by
  simp [seq.CYCLE]

private theorem usize_max_le_u64_max : Usize.max ≤ U64.max := by
  rw [Usize.max_def, u64_max_val]
  cases System.Platform.numBits_eq with
  | inl e => simp [Usize.numBits, e]
  | inr e => simp [Usize.numBits, e]

/-! ## `output.Conn.plan` sub-function totality -/

section PlanTotal

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether our FIN has been sent (`Fin::Sent`); `plan_ecn_hold` puts FIN
only on a FIN already sent (RFC 3168 section 6.1.2: no new packet under the
ECN timer hold). -/
def finSent (c : conn.Conn B E) : Bool :=
  match c.incarnation.send.fin with
  | conn.Fin.Sent _ => true
  | _ => false

/-- `plan_ecn_hold` with its `Fin` match folded into `finSent` (the
translation rebuilds `self` with the same `fin`). -/
theorem plan_ecn_hold_eq (self : conn.Conn B E) (unsent : U64) :
    output.Conn.plan_ecn_hold iR iM eR eM self unsent = (do
    let mss ←
      output.Conn.data_mss_cold iR
        iM eR
        eM self
    let ts_room ←
      output.Conn.ts_byte_room iR
        iM eR
        eM self
    let retransmit_room ←
      seq.sub0 self.incarnation.send.max self.incarnation.send.next
    if (((retransmit_room > 0#u64) && (unsent > 0#u64)) && (mss > 0#u64)) &&
      (ts_room > 0#u64)
    then
      let i ←
        output.Conn.sendable_unsent iR
          iM eR
          eM
          self unsent mss
      let i1 ← seq.min64 i retransmit_room
      let text ← seq.min64 i1 ts_room
      if text > 0#u64
      then
        let b ←
          output.Conn.fin_goes iR
            iM eR
            eM
            self text unsent
        let flags ← lift (arrive.ACK ||| arrive.PSH)
        if (finSent self) && b
        then
          let flags1 ← lift (flags ||| arrive.FIN)
          ok (output.Planned.Segment
            { seq := self.incarnation.send.next, text, flags := flags1 })
        else
          ok (output.Planned.Segment
            { seq := self.incarnation.send.next, text, flags })
      else
        let b ←
          output.Conn.fin_goes iR
            iM eR
            eM
            self 0#u64 unsent
        if (finSent self) && b
        then
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment
            { seq := self.incarnation.send.next, text := 0#u64, flags := i2 })
        else
          let b1 ←
            match self.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b1 && (self.incarnation.send.max = self.incarnation.send.una)) &&
            (¬ self.incarnation.ack_owed)
          then
            let i2 ← self.incarnation.send.next - 1#u64
            ok (output.Planned.Segment
              { seq := i2, text := 0#u64, flags := arrive.ACK })
          else
            let o ←
              output.Conn.plan_ack iR
                iM eR
                eM
                self
            match o with
            | none =>
              if unsent > 0#u64
              then ok output.Planned.Held
              else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)
    else
      let b ←
        output.Conn.fin_goes iR
          iM eR
          eM
          self 0#u64 unsent
      if (finSent self) && b
      then
        let i ← lift (arrive.ACK ||| arrive.FIN)
        ok (output.Planned.Segment
          { seq := self.incarnation.send.next, text := 0#u64, flags := i })
      else
        let b1 ←
          match self.incarnation.keep_alive_owed with
          | conn.KeepAlive.No => ok false
          | conn.KeepAlive.Owed => ok true
        if (b1 && (self.incarnation.send.max = self.incarnation.send.una)) && (¬
          self.incarnation.ack_owed)
        then
          let i ← self.incarnation.send.next - 1#u64
          ok (output.Planned.Segment
            { seq := i, text := 0#u64, flags := arrive.ACK })
        else
          let o ←
            output.Conn.plan_ack iR
              iM eR
              eM
              self
          match o with
          | none =>
            if unsent > 0#u64
            then ok output.Planned.Held
            else ok output.Planned.Nothing
          | some p => ok (output.Planned.Segment p)) := by
  unfold output.Conn.plan_ecn_hold
  have e : ∀ f, self.incarnation.send.fin = f →
      ({ self with incarnation := { self.incarnation with
          send := { self.incarnation.send with fin := f } } } : conn.Conn B E) = self := by
    intro f h; subst h; rfl
  cases hf : self.incarnation.send.fin <;> simp only [finSent, hf, bind_ok, bind_tc_ok, uncurry_apply_pair, e _ hf] <;> rfl

theorem plan_ack_total (row : conn.Conn B E) :
    ∃ o, output.Conn.plan_ack iR iM eR eM row = ok o ∧
      (row.incarnation.ack_owed = true →
        row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen → row.incarnation.state ≠ .SynSent →
        ∃ p, o = some p) := by
  unfold output.Conn.plan_ack
  have hbody : ∀ b : Bool,
      ∃ o : Option output.Plan, (if row.incarnation.ack_owed && !b then
        ok (some { seq := row.incarnation.send.max, text := 0#u64, flags := arrive.ACK })
      else ok none) = ok o ∧ (row.incarnation.ack_owed = true → b = false → ∃ p, o = some p) := by
    intro b
    cases ha : row.incarnation.ack_owed <;> cases b
    · exact ⟨none, rfl, fun h _ => by cases h⟩
    · exact ⟨none, rfl, fun h _ => by cases h⟩
    · simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
      exact ⟨_, rfl, fun _ _ => ⟨_, rfl⟩⟩
    · exact ⟨none, rfl, fun _ h => by cases h⟩
  cases hst : row.incarnation.state <;> simp only [bind_ok]
  all_goals
    obtain ⟨o, ho, hsome⟩ := hbody _
    exact ⟨o, ho, fun ha h1 h2 h3 => by
      first
      | exact hsome ha rfl
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3⟩

theorem plan_syn_total (row : conn.Conn B E) (flags : U8) :
    ∃ o, output.Conn.plan_syn iR iM eR eM row flags = ok o := by
  unfold output.Conn.plan_syn
  by_cases h : row.incarnation.send.next = row.incarnation.send.iss
  · exact ⟨some { seq := row.incarnation.send.iss, text := 0#u64, flags }, by simp [h]⟩
  · obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM row
    exact ⟨o, by simp [h, ho]⟩

private theorem seg_or_nothing_total (o : Option output.Plan) :
    ∃ p, output.segment_or_nothing o = ok p := by
  cases o <;> exact ⟨_, rfl⟩

theorem plan_syn_received_total (row : conn.Conn B E) :
    ∃ p, output.Conn.plan_syn_received iR iM eR eM row = ok p := by
  unfold output.Conn.plan_syn_received
  by_cases h : row.incarnation.send.next = row.incarnation.send.iss
  · simp only [h, ↓reduceIte, lift, bind_ok]
    obtain ⟨o, ho⟩ := plan_syn_total iR iM eR eM row (arrive.SYN ||| arrive.ACK)
    rw [ho, bind_ok]; exact seg_or_nothing_total o
  · simp only [h, ↓reduceIte]
    cases hf : row.incarnation.send.fin with
    | None =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.None } }
      change ∃ p, (do let o1 ← output.Conn.plan_ack iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.None } }; output.segment_or_nothing o1) = ok p
      rw [ho, bind_ok]; exact seg_or_nothing_total o
    | Queued =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      by_cases hbl : row.send_buffer.len = 0#usize
      · simp only [hbl, ↓reduceIte]
        cases row.incarnation.ecn.timer_hold <;> simp [lift]
      · simp only [hbl, ↓reduceIte]
        obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.Queued } }
        change ∃ p, (do let o1 ← output.Conn.plan_ack iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.Queued } }; output.segment_or_nothing o1) = ok p
        rw [ho, bind_ok]; exact seg_or_nothing_total o
    | Sent at' =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.Sent at' } }
      change ∃ p, (do let o1 ← output.Conn.plan_ack iR iM eR eM { row with incarnation.send := { row.incarnation.send with fin := conn.Fin.Sent at' } }; output.segment_or_nothing o1) = ok p
      rw [ho, bind_ok]; exact seg_or_nothing_total o

theorem unsent_total (row : conn.Conn B E) :
    ∃ u, conn.Conn.unsent iR iM eR eM row = ok u ∧
      u.val = row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) := by
  unfold conn.Conn.unsent
  obtain ⟨s, hs, hsv⟩ := sub0_exists row.incarnation.send.next row.incarnation.send.una
  obtain ⟨u, hu, huv⟩ := sub0_exists (UScalar.cast .U64 row.send_buffer.len) s
  refine ⟨u, by simp [hs, lift, hu], ?_⟩
  rw [huv, cast_usize_u64_val, hsv]

theorem sack_blocks_cap_total (row : conn.Conn B E) (has_text : Bool) :
    ∃ k, output.Conn.sack_blocks_cap iR iM eR eM row has_text = ok k ∧ k.val ≤ 4 := by
  unfold output.Conn.sack_blocks_cap
  cases row.incarnation.agreed.sack with
  | Off => exact ⟨0#usize, by simp, by decide⟩
  | On =>
    by_cases hl : row.early.len = 0#usize
    · exact ⟨0#usize, by simp [hl], by decide⟩
    · simp only [bind_ok, Bool.not_true, hl, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hbody : ∀ (st : Bool),
          (match row.incarnation.agreed.stamps with | .Off => ok false | .On => ok true) = ok st →
          ∃ k, (do
            let max_blocks ← if st then ok 3#usize else ok 4#usize
            let raw ← if row.early.len < max_blocks then ok row.early.len else ok max_blocks
            if has_text && (row.incarnation.agreed.send_mss = 0#u64) then ok 0#usize
            else
              let avail ← if has_text then row.incarnation.agreed.send_mss - 1#u64 else ok row.incarnation.agreed.send_mss
              let fit ←
                if st then avail / 8#u64
                else if avail >= 12#u64 then (do let i ← avail - 4#u64; i / 8#u64) else ok 0#u64
              let i ← lift (UScalar.cast .U64 raw)
              if i < fit then ok raw else ok (UScalar.cast .Usize fit)) = ok k ∧ k.val ≤ 4 := by
        intro st _
        let mb : Usize := if st then 3#usize else 4#usize
        have hmb_le : mb.val ≤ 4 := by cases st <;> decide
        let raw : Usize := if row.early.len < mb then row.early.len else mb
        have hraw_le : raw.val ≤ 4 := by
          dsimp [raw]
          split
          · rename_i hlt; have : row.early.len.val < mb.val := hlt; omega
          · exact hmb_le
        have hmb_eq : (if st then ok 3#usize else ok 4#usize) = ok mb := by cases st <;> rfl
        have hraw_eq : (if row.early.len < mb then ok row.early.len else ok mb) = ok raw := by
          dsimp [raw]; split <;> rfl
        rw [hmb_eq, bind_ok, hraw_eq, bind_ok]
        by_cases hzero : has_text = true ∧ row.incarnation.agreed.send_mss = 0#u64
        · exact ⟨0#usize, by simp [hzero.1, hzero.2], by decide⟩
        · have hzf : (has_text && decide (row.incarnation.agreed.send_mss = 0#u64)) = false := by
            cases has_text <;> simp_all
          simp only [hzf, Bool.false_eq_true, ↓reduceIte]
          have hav : ∃ avail : U64,
              (if has_text then row.incarnation.agreed.send_mss - 1#u64 else ok row.incarnation.agreed.send_mss) = ok avail := by
            cases has_text with
            | false => exact ⟨row.incarnation.agreed.send_mss, rfl⟩
            | true =>
              have hm0 : row.incarnation.agreed.send_mss ≠ 0#u64 := fun h => hzero ⟨rfl, h⟩
              have hmpos : 1 ≤ row.incarnation.agreed.send_mss.val := by
                by_contra h0
                apply hm0; apply UScalar.eq_of_val_eq
                show row.incarnation.agreed.send_mss.val = 0; omega
              obtain ⟨avail, hav, _⟩ := ok_of_spec (UScalar.sub_spec (x := row.incarnation.agreed.send_mss) (y := 1#u64) (by scalar_tac))
              exact ⟨avail, hav⟩
          obtain ⟨avail, hav⟩ := hav
          have hfit : ∃ fit : U64,
              (if st then avail / 8#u64
               else if avail >= 12#u64 then (do let i ← avail - 4#u64; i / 8#u64) else ok 0#u64) = ok fit := by
            cases st with
            | true =>
              obtain ⟨q, hq, _⟩ := UScalar.div_spec avail (y := 8#u64) (by decide)
              exact ⟨q, by simp [hq]⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases h12 : avail.val ≥ 12
              · have h12' : avail >= 12#u64 := h12
                obtain ⟨a4, ha4, _⟩ := ok_of_spec (UScalar.sub_spec (x := avail) (y := 4#u64) (by scalar_tac))
                obtain ⟨q, hq, _⟩ := UScalar.div_spec a4 (y := 8#u64) (by decide)
                exact ⟨q, by simp [h12', ha4, hq]⟩
              · have h12' : ¬ (avail >= 12#u64) := h12
                exact ⟨0#u64, by simp [h12']⟩
          obtain ⟨fit, hfit⟩ := hfit
          rw [hav, bind_ok, hfit, bind_ok]; simp only [lift, bind_ok]
          by_cases hlt : (UScalar.cast .U64 raw).val < fit.val
          · have hlt' : UScalar.cast .U64 raw < fit := hlt
            exact ⟨raw, by simp [hlt'], hraw_le⟩
          · have hlt' : ¬ (UScalar.cast .U64 raw < fit) := hlt
            have hfit_le : fit.val ≤ raw.val := by
              rw [cast_usize_u64_val] at hlt; omega
            refine ⟨UScalar.cast .Usize fit, by simp [hlt'], ?_⟩
            rw [UScalar.cast_val_eq]
            exact Nat.le_trans (Nat.mod_le _ _) (by omega)
      cases hst : row.incarnation.agreed.stamps with
      | Off => simp only [bind_ok]; exact hbody false (by simp [hst])
      | On => simp only [bind_ok]; exact hbody true (by simp [hst])

theorem data_mss_cold_total (row : conn.Conn B E) :
    ∃ m, output.Conn.data_mss_cold iR iM eR eM row = ok m ∧ m.val ≤ row.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss_cold
  obtain ⟨k, hk, hkle⟩ := sack_blocks_cap_total iR iM eR eM row true
  rw [hk, bind_ok]; simp only [lift, bind_ok]
  have hkv : (UScalar.cast .U64 k).val = k.val := cast_usize_u64_val k
  have hm_u64 := uscalar_u64_max
  by_cases hk0 : UScalar.cast .U64 k = 0#u64
  · exact ⟨row.incarnation.agreed.send_mss, by simp [hk0], le_refl _⟩
  · simp only [hk0, ↓reduceIte]
    have hmul_b : (8#u64).val * (UScalar.cast .U64 k).val ≤ UScalar.max .U64 := by
      rw [hkv, hm_u64]; change 8 * k.val ≤ 18446744073709551615; omega
    obtain ⟨m8, hm8, hm8v⟩ := ok_of_spec (UScalar.mul_spec (x := 8#u64) (y := UScalar.cast .U64 k) hmul_b)
    have hm8v' : m8.val = 8 * k.val := by rw [hm8v, hkv]; rfl
    cases row.incarnation.agreed.stamps with
    | On =>
      simp only [bind_ok, ↓reduceIte, hm8]
      obtain ⟨m, hm, hmv⟩ := sub0_exists row.incarnation.agreed.send_mss m8
      exact ⟨m, hm, by omega⟩
    | Off =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hm8]
      have hadd_b : (4#u64).val + m8.val ≤ UScalar.max .U64 := by
        rw [hm8v', hm_u64]; change 4 + 8 * k.val ≤ 18446744073709551615; omega
      obtain ⟨ex, hex, _⟩ := ok_of_spec (UScalar.add_spec (x := 4#u64) (y := m8) hadd_b)
      rw [hex, bind_ok]
      obtain ⟨m, hm, hmv⟩ := sub0_exists row.incarnation.agreed.send_mss ex
      exact ⟨m, hm, by omega⟩

theorem data_mss_total (row : conn.Conn B E) :
    ∃ m, output.Conn.data_mss iR iM eR eM row = ok m ∧ m.val ≤ row.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss
  simp only [lift, bind_ok]
  by_cases hc : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · exact ⟨row.incarnation.agreed.send_mss, by simp [hc], le_refl _⟩
  · simp only [hc, ↓reduceIte]
    exact data_mss_cold_total iR iM eR eM row

theorem fits_total (row : conn.Conn B E) (u mss : U64)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max) :
    ∃ v, output.Conn.fits iR iM eR eM row u mss = ok v := by
  unfold output.Conn.fits
  obtain ⟨w, hw, hwv⟩ := min64_exists row.incarnation.send.window row.incarnation.congestion.cwnd
  have hm_u64 := uscalar_u64_max
  have hu64 := u64_max_val
  obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := row.incarnation.send.una) (y := w) (by omega))
  obtain ⟨rm, hrm, _⟩ := sub0_exists i row.incarnation.send.next
  obtain ⟨i1, hi1, _⟩ := min64_exists rm u
  obtain ⟨v, hv, _⟩ := min64_exists i1 mss
  exact ⟨v, by simp [hw, hi, hrm, hi1, hv]⟩

theorem sendable_unsent_total (row : conn.Conn B E) (u mss : U64)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) :
    ∃ v, output.Conn.sendable_unsent iR iM eR eM row u mss = ok v := by
  unfold output.Conn.sendable_unsent
  cases hfast : ((row.incarnation.send.next = row.incarnation.send.una) && (u <= row.incarnation.send.window)) with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨i, hi, _⟩ := min64_exists row.incarnation.congestion.cwnd u
    obtain ⟨v, hv, _⟩ := min64_exists i mss
    exact ⟨v, by simp [hi, hv]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hm_u64 := uscalar_u64_max
    have hu64 := u64_max_val
    obtain ⟨w, hw, hwv⟩ := min64_exists row.incarnation.send.window row.incarnation.congestion.cwnd
    obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := row.incarnation.send.una) (y := w) (by omega))
    obtain ⟨us, hus, _⟩ := sub0_exists i row.incarnation.send.next
    obtain ⟨bt, hbt, hbtv⟩ := min64_exists u us
    have hmul_b : (2#u64).val * bt.val ≤ UScalar.max .U64 := by
      change 2 * bt.val ≤ UScalar.max .U64; omega
    obtain ⟨i1, hi1, _⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := bt) hmul_b)
    cases row.settings.nagle <;> (
      simp only [hw, hi, hus, hbt, hi1, bind_ok]
      split
      · obtain ⟨v, hv, _⟩ := min64_exists bt mss
        exact ⟨v, hv⟩
      · exact ⟨0#u64, rfl⟩)

theorem fin_goes_total (row : conn.Conn B E) (text unsent : U64) :
    ∃ b, output.Conn.fin_goes iR iM eR eM row text unsent = ok b := by
  unfold output.Conn.fin_goes
  cases row.incarnation.send.fin <;> exact ⟨_, rfl⟩

theorem ts_byte_room_total (row : conn.Conn B E) :
    ∃ r, output.Conn.ts_byte_room iR iM eR eM row = ok r := by
  unfold output.Conn.ts_byte_room
  cases hst : row.incarnation.agreed.stamps with
  | Off => exact ⟨seq.FAR, by simp [hst]⟩
  | On =>
    simp only [hst, bind_ok, ↓reduceIte]
    split
    · obtain ⟨v, hv, _⟩ := sub0_exists 2147483647#u64 0#u64
      exact ⟨v, by simp [hv]⟩
    · obtain ⟨v, hv, _⟩ := sub0_exists 2147483647#u64 (UScalar.cast .U64 row.incarnation.send_cold.ts_bytes)
      exact ⟨v, by simp [hv]⟩


theorem stamp_held_total (row : conn.Conn B E) (p : output.Plan) :
    ∃ b, output.Conn.stamp_held iR iM eR eM row p = ok b := by
  unfold output.Conn.stamp_held
  obtain ⟨r, hr⟩ := ts_byte_room_total iR iM eR eM row
  rw [hr, bind_ok]
  exact ⟨_, rfl⟩

theorem sendable_counted_total (row : conn.Conn B E) (u mss : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) :
    ∃ v, output.Conn.sendable_counted iR iM eR eM row u mss = ok v := by
  unfold output.Conn.sendable_counted
  obtain ⟨t, ht⟩ := sendable_unsent_total iR iM eR eM row u mss hwin hu2
  rw [ht, bind_ok]
  have hm_u64 := uscalar_u64_max
  have hu64 := u64_max_val
  obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := row.incarnation.send.iss) (y := 1#u64) (by
    change row.incarnation.send.iss.val + 1 ≤ UScalar.max .U64; omega))
  rw [hi]
  have hseg : ∃ n, congestion.initial_window_segments row.incarnation.congestion.mss = ok n := by
    unfold congestion.initial_window_segments
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := hseg
  cases phase : row.incarnation.congestion.recovery <;>
    by_cases small : row.incarnation.congestion.cwnd ≤ row.incarnation.congestion.mss <;>
    simp only [phase, small, decide_true, decide_false, Bool.false_eq_true,
      Bool.true_and, Bool.false_and, not_false_eq_true, not_true_eq_false, ↓reduceIte,
      bind_ok, uncurry_apply_pair, hn]
  all_goals
    split
    · obtain ⟨d, hd, _⟩ := sub0_exists row.incarnation.send.max row.incarnation.send.next
      obtain ⟨v, hv, _⟩ := min64_exists t d
      exact ⟨v, by rw [hd, bind_ok, hv]⟩
    · exact ⟨t, rfl⟩

theorem sendable_pick_total (row : conn.Conn B E) (counted : Bool) (u mss : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) :
    ∃ v, (if counted then output.Conn.sendable_counted iR iM eR eM row u mss
      else output.Conn.sendable_unsent iR iM eR eM row u mss) = ok v := by
  split
  · exact sendable_counted_total iR iM eR eM row u mss hiss hwin hu2
  · exact sendable_unsent_total iR iM eR eM row u mss hwin hu2

theorem plan_ecn_hold_total (row : conn.Conn B E) (unsent : U64)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) :
    ∃ p, output.Conn.plan_ecn_hold iR iM eR eM row unsent = ok p := by
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq]
  obtain ⟨mss, hmss, _⟩ := data_mss_cold_total iR iM eR eM row
  obtain ⟨tsr, htsr⟩ := ts_byte_room_total iR iM eR eM row
  obtain ⟨rr, hrr, _⟩ := sub0_exists row.incarnation.send.max row.incarnation.send.next
  rw [hmss, bind_ok, htsr, bind_ok, hrr, bind_ok]
  have htail : ∃ p, (do
      let b ← output.Conn.fin_goes iR iM eR eM row 0#u64 unsent
      if b then
        let i ← lift (arrive.ACK ||| arrive.FIN)
        ok (output.Planned.Segment { seq := row.incarnation.send.next, text := 0#u64, flags := i })
      else
        let b1 ← seq.reached row.incarnation.timers.persist row.now
        if (((((row.incarnation.send.window = 0#u64) && b1) && (row.incarnation.send.max = row.incarnation.send.una)) && (unsent > 0#u64)) &&
            (mss > 0#u64)) && (tsr > 0#u64) then
          let i ← output.Conn.fits iR iM eR eM row unsent mss
          let fits ← seq.min64 i tsr
          let i1 ← lift (arrive.ACK ||| arrive.PSH)
          if fits > 0#u64 then
            ok (output.Planned.Segment { seq := row.incarnation.send.next, text := fits, flags := i1 })
          else
            ok (output.Planned.Segment { seq := row.incarnation.send.next, text := 1#u64, flags := i1 })
        else
          let b2 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
          if (b2 && (row.incarnation.send.max = row.incarnation.send.una)) && (¬ row.incarnation.ack_owed) then
            let i ← row.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else
            let o ← output.Conn.plan_ack iR iM eR eM row
            match o with
            | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok p := by
    obtain ⟨bf, hbf⟩ := fin_goes_total iR iM eR eM row 0#u64 unsent
    rw [hbf, bind_ok]
    cases bf with
    | true => simp only [↓reduceIte, lift, bind_ok]; exact ⟨_, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b1, hb1, _⟩ := reached_exists row.incarnation.timers.persist row.now
      rw [hb1, bind_ok]
      split
      · obtain ⟨ft, hft⟩ := fits_total iR iM eR eM row unsent mss hwin
        obtain ⟨mft, hmft, _⟩ := min64_exists ft tsr
        rw [hft, bind_ok, hmft, bind_ok]; simp only [lift, bind_ok]
        split <;> exact ⟨_, rfl⟩
      · cases row.incarnation.keep_alive_owed <;> (
          simp only [bind_ok]
          split
          · obtain ⟨s1, hs1, _⟩ := ok_of_spec (UScalar.sub_spec (x := row.incarnation.send.next) (y := 1#u64) (by scalar_tac))
            exact ⟨output.Planned.Segment { seq := s1, text := 0#u64, flags := arrive.ACK }, by simp [hs1]⟩
          · obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM row
            rw [ho, bind_ok]
            cases o with
            | some p => exact ⟨output.Planned.Segment p, rfl⟩
            | none =>
              by_cases hu : unsent > 0#u64
              · exact ⟨output.Planned.Held, by simp [hu]⟩
              · exact ⟨output.Planned.Nothing, by simp [hu]⟩)
  split
  · obtain ⟨su, hsu⟩ := sendable_unsent_total iR iM eR eM row unsent mss hwin hu2
    obtain ⟨m1, hm1, _⟩ := min64_exists su rr
    obtain ⟨txt, htxt, _⟩ := min64_exists m1 tsr
    rw [hsu, bind_ok, hm1, bind_ok, htxt, bind_ok]
    split
    · obtain ⟨bf, hbf⟩ := fin_goes_total iR iM eR eM row txt unsent
      rw [hbf, bind_ok]; simp only [lift, bind_ok]
      cases bf <;> exact ⟨_, rfl⟩
    · exact htail
  · exact htail

theorem plan_new_tx_total (row : conn.Conn B E) (unsent : U64) (counted : Bool)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) :
    ∃ p, output.Conn.plan_new_tx iR iM eR eM row unsent counted = ok p := by
  unfold output.Conn.plan_new_tx
  cases row.incarnation.ecn.timer_hold with
  | true =>
    simp only [↓reduceIte]
    exact plan_ecn_hold_total iR iM eR eM row unsent hnext hwin hu2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨mss, hmss, _⟩ := data_mss_cold_total iR iM eR eM row
    obtain ⟨tsr, htsr⟩ := ts_byte_room_total iR iM eR eM row
    rw [hmss, bind_ok, htsr, bind_ok]
    have htail : ∀ (r0 : conn.Conn B E) (in_fast hold : Bool),
        r0.incarnation.send = row.incarnation.send → r0.incarnation.timers = row.incarnation.timers → r0.now = row.now →
        r0.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed →
        ∃ p, (do
          let b ← seq.reached row.incarnation.timers.persist row.now
          if (((((¬ (in_fast && hold)) && b) && (row.incarnation.send.max = row.incarnation.send.una)) && (unsent > 0#u64)) && (mss >
            0#u64)) && (tsr > 0#u64) then
            let i ← output.Conn.fits iR iM eR eM r0 unsent mss
            let fits ← seq.min64 i tsr
            let i1 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64 then
              ok (output.Planned.Segment { seq := r0.incarnation.send.next, text := fits, flags := i1 })
            else
              ok (output.Planned.Segment { seq := r0.incarnation.send.next, text := 1#u64, flags := i1 })
          else
            let b1 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
            if (b1 && (r0.incarnation.send.max = r0.incarnation.send.una)) && (¬ r0.incarnation.ack_owed) then
              let i ← r0.incarnation.send.next - 1#u64
              ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
            else
              let o ← output.Conn.plan_ack iR iM eR eM r0
              match o with
              | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)) = ok p := by
      intro r0 in_fast hold hs ht hn hk
      obtain ⟨b, hb, _⟩ := reached_exists row.incarnation.timers.persist row.now
      rw [hb, bind_ok]
      split
      · obtain ⟨ft, hft⟩ := fits_total iR iM eR eM r0 unsent mss (by rw [hs]; exact hwin)
        obtain ⟨mft, hmft, _⟩ := min64_exists ft tsr
        rw [hft, bind_ok, hmft, bind_ok]; simp only [lift, bind_ok]
        split <;> exact ⟨_, rfl⟩
      · cases row.incarnation.keep_alive_owed <;> (
          simp only [bind_ok]
          split
          · obtain ⟨s1, hs1, _⟩ := ok_of_spec (UScalar.sub_spec (x := r0.incarnation.send.next) (y := 1#u64) (by rw [hs]; scalar_tac))
            exact ⟨output.Planned.Segment { seq := s1, text := 0#u64, flags := arrive.ACK }, by simp [hs1]⟩
          · obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM r0
            rw [ho, bind_ok]
            cases o with
            | some p => exact ⟨output.Planned.Segment p, rfl⟩
            | none =>
              by_cases hu : unsent > 0#u64
              · exact ⟨output.Planned.Held, by simp [hu]⟩
              · exact ⟨output.Planned.Nothing, by simp [hu]⟩)
    have hrec : ∀ (r : congestion.Recovery) (in_fast : Bool),
        ∃ p, (do
          let hold ← output.Conn.ep_holds_new iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } }
          (if (¬ (in_fast && hold)) || ((unsent = 0#u64) &&
              (row.incarnation.send_cold.ep_seg_sent < row.incarnation.send_cold.ep_seg_budget)) then
          do
            let (s, r1, text) ←
              if (unsent > 0#u64) && (tsr > 0#u64) then
                do
                let i ← (if counted then output.Conn.sendable_counted iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } unsent mss else output.Conn.sendable_unsent iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } unsent mss)
                let raw ← seq.min64 i tsr
                let (r2, b) ← match row.incarnation.congestion.repair with | congestion.Repair.Partial => ok (congestion.Repair.Partial, false) | congestion.Repair.Sack => ok (congestion.Repair.Sack, true)
                let (s1, i1) ←
                  if in_fast && b then
                    do
                    let pipe_cwnd ← seq.sub0 row.incarnation.congestion.cwnd row.incarnation.send_cold.sack_resent
                    let pipe_win ← seq.min64 row.incarnation.send.window pipe_cwnd
                    let i2 ← lift (core.num.U64.saturating_add row.incarnation.send.una pipe_win)
                    let pipe_room ← seq.sub0 i2 row.incarnation.send.next
                    let cwnd_start ← lift (core.num.U64.saturating_add row.incarnation.send.una pipe_cwnd)
                    let cwnd_room ← seq.sub0 cwnd_start row.incarnation.send.next
                    let text1 ← if cwnd_room < row.incarnation.congestion.mss then ok 0#u64 else seq.min64 raw pipe_room
                    ok (row.incarnation.send, text1)
                  else ok (row.incarnation.send, raw)
                ok (s1, r2, i1)
              else ok (row.incarnation.send, row.incarnation.congestion.repair, 0#u64)
            let fin ← output.Conn.fin_goes iR iM eR eM { row with incarnation.send := s, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } } text unsent
            if (text > 0#u64) || fin then
              let flags ← if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK
              if fin then
                let flags1 ← lift (flags ||| arrive.FIN)
                ok (output.Planned.Segment { seq := s.next, text, flags := flags1 })
              else ok (output.Planned.Segment { seq := s.next, text, flags })
            else
              let b ← seq.reached row.incarnation.timers.persist row.now
              if (((((¬ (in_fast && hold)) && b) && (s.max = s.una)) && (unsent > 0#u64)) && (mss >
                0#u64)) && (tsr > 0#u64) then
                let i ← output.Conn.fits iR iM eR eM { row with incarnation.send := s, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } } unsent mss
                let fits ← seq.min64 i tsr
                let i1 ← lift (arrive.ACK ||| arrive.PSH)
                if fits > 0#u64 then
                  ok (output.Planned.Segment { seq := s.next, text := fits, flags := i1 })
                else
                  ok (output.Planned.Segment { seq := s.next, text := 1#u64, flags := i1 })
              else
                let b1 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
                if (b1 && (s.max = s.una)) && (¬ row.incarnation.ack_owed) then
                  let i ← s.next - 1#u64
                  ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
                else
                  let o ← output.Conn.plan_ack iR iM eR eM { row with incarnation.send := s, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } }
                  match o with
                  | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
                  | some p => ok (output.Planned.Segment p)
        else
          do
            let b ← seq.reached row.incarnation.timers.persist row.now
            if (((((¬ (in_fast && hold)) && b) && (row.incarnation.send.max = row.incarnation.send.una)) && (unsent > 0#u64)) && (mss >
              0#u64)) && (tsr > 0#u64) then
              let i ← output.Conn.fits iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } unsent mss
              let fits ← seq.min64 i tsr
              let i1 ← lift (arrive.ACK ||| arrive.PSH)
              if fits > 0#u64 then
                ok (output.Planned.Segment { seq := row.incarnation.send.next, text := fits, flags := i1 })
              else
                ok (output.Planned.Segment { seq := row.incarnation.send.next, text := 1#u64, flags := i1 })
            else
              let b1 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
              if (b1 && (row.incarnation.send.max = row.incarnation.send.una)) && (¬ row.incarnation.ack_owed) then
                let i ← row.incarnation.send.next - 1#u64
                ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
              else
                let o ← output.Conn.plan_ack iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } }
                match o with
                | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
                | some p => ok (output.Planned.Segment p))) = ok p := by
      intro r in_fast
      obtain ⟨hold, hhold⟩ : ∃ h, output.Conn.ep_holds_new iR iM eR eM
          { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } = ok h := by
        unfold output.Conn.ep_holds_new
        cases row.incarnation.congestion.repair <;> cases row.incarnation.send_cold.ep_partial <;> simp
      rw [hhold, bind_ok]
      split
      · have htxt : ∃ (r1 : congestion.Repair) (text : U64),
            (if (unsent > 0#u64) && (tsr > 0#u64) then
              do
              let i ← (if counted then output.Conn.sendable_counted iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } unsent mss else output.Conn.sendable_unsent iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } unsent mss)
              let raw ← seq.min64 i tsr
              let (r2, b) ← match row.incarnation.congestion.repair with | congestion.Repair.Partial => ok (congestion.Repair.Partial, false) | congestion.Repair.Sack => ok (congestion.Repair.Sack, true)
              let (s1, i1) ←
                if in_fast && b then
                  do
                  let pipe_cwnd ← seq.sub0 row.incarnation.congestion.cwnd row.incarnation.send_cold.sack_resent
                  let pipe_win ← seq.min64 row.incarnation.send.window pipe_cwnd
                  let i2 ← lift (core.num.U64.saturating_add row.incarnation.send.una pipe_win)
                  let pipe_room ← seq.sub0 i2 row.incarnation.send.next
                  let cwnd_start ← lift (core.num.U64.saturating_add row.incarnation.send.una pipe_cwnd)
                  let cwnd_room ← seq.sub0 cwnd_start row.incarnation.send.next
                  let text1 ← if cwnd_room < row.incarnation.congestion.mss then ok 0#u64 else seq.min64 raw pipe_room
                  ok (row.incarnation.send, text1)
                else ok (row.incarnation.send, raw)
              ok (s1, r2, i1)
            else ok (row.incarnation.send, row.incarnation.congestion.repair, 0#u64)) = ok (row.incarnation.send, r1, text) := by
          split
          · obtain ⟨su, hsu⟩ := sendable_pick_total iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } counted unsent mss hiss hwin hu2
            obtain ⟨raw, hraw, _⟩ := min64_exists su tsr
            rw [hsu, bind_ok, hraw, bind_ok]
            cases hrep : row.incarnation.congestion.repair with
            | Partial =>
              rw [bind_ok]; simp only [uncurry_apply_pair]
              split
              · obtain ⟨pc, hpc, _⟩ := sub0_exists row.incarnation.congestion.cwnd row.incarnation.send_cold.sack_resent
                obtain ⟨pw, hpw, _⟩ := min64_exists row.incarnation.send.window pc
                obtain ⟨pr, hpr, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una pw) row.incarnation.send.next
                obtain ⟨cr, hcr, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una pc) row.incarnation.send.next
                obtain ⟨t1, ht1, _⟩ := min64_exists raw pr
                refine ⟨congestion.Repair.Partial, if cr < row.incarnation.congestion.mss then 0#u64 else t1, ?_⟩
                rw [hpc, bind_ok, hpw, bind_ok]; simp only [lift, bind_ok]
                rw [hpr, bind_ok, hcr, bind_ok]
                by_cases hroom : cr < row.incarnation.congestion.mss <;> simp [hroom, ht1]
              · exact ⟨congestion.Repair.Partial, raw, by rw [bind_ok]; rfl⟩
            | Sack =>
              rw [bind_ok]; simp only [uncurry_apply_pair]
              split
              · obtain ⟨pc, hpc, _⟩ := sub0_exists row.incarnation.congestion.cwnd row.incarnation.send_cold.sack_resent
                obtain ⟨pw, hpw, _⟩ := min64_exists row.incarnation.send.window pc
                obtain ⟨pr, hpr, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una pw) row.incarnation.send.next
                obtain ⟨cr, hcr, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una pc) row.incarnation.send.next
                obtain ⟨t1, ht1, _⟩ := min64_exists raw pr
                refine ⟨congestion.Repair.Sack, if cr < row.incarnation.congestion.mss then 0#u64 else t1, ?_⟩
                rw [hpc, bind_ok, hpw, bind_ok]; simp only [lift, bind_ok]
                rw [hpr, bind_ok, hcr, bind_ok]
                by_cases hroom : cr < row.incarnation.congestion.mss <;> simp [hroom, ht1]
              · exact ⟨congestion.Repair.Sack, raw, by rw [bind_ok]; rfl⟩
          · exact ⟨row.incarnation.congestion.repair, 0#u64, rfl⟩
        obtain ⟨r1, text, htxt⟩ := htxt
        rw [htxt, bind_ok]; simp only [uncurry_apply_pair]
        obtain ⟨fin, hfin⟩ := fin_goes_total iR iM eR eM { row with incarnation.send := row.incarnation.send, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } } text unsent
        rw [hfin, bind_ok]
        split
        · have hfl : ∃ fl : U8, (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) = ok fl := by
            split <;> exact ⟨_, rfl⟩
          obtain ⟨fl, hfl⟩ := hfl
          rw [hfl, bind_ok]
          cases fin <;> simp [lift]
        · exact htail { row with incarnation.send := row.incarnation.send, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } } in_fast hold rfl rfl rfl rfl
      · exact htail { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } in_fast hold rfl rfl rfl rfl
    cases row.incarnation.congestion.recovery <;> (rw [bind_ok]; simp only [uncurry_apply_pair]; exact hrec _ _)

theorem plan_new_text_total (r0 : conn.Conn B E) (u text : U64)
    (hwin : r0.incarnation.send.una.val + r0.incarnation.send.window.val ≤ U64.max)
    (hnext : 1 ≤ r0.incarnation.send.next.val) :
    ∃ p, output.Conn.plan_new_text iR iM eR eM r0 u text = ok p := by
  unfold output.Conn.plan_new_text
  obtain ⟨fin, hfin⟩ := fin_goes_total iR iM eR eM r0 text u
  rw [hfin, bind_ok]
  split
  · have hfl : ∃ fl : U8, (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) = ok fl := by
      split <;> exact ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ := hfl
    rw [hfl, bind_ok]
    cases fin <;> simp [lift]
  · obtain ⟨b, hb, _⟩ := reached_exists r0.incarnation.timers.persist r0.now
    rw [hb, bind_ok]
    split
    · obtain ⟨ft, hft⟩ := fits_total iR iM eR eM r0 u r0.incarnation.agreed.send_mss hwin
      rw [hft, bind_ok]
      simp only [lift, bind_ok]
      split <;> exact ⟨_, rfl⟩
    · cases r0.incarnation.keep_alive_owed <;> (
        rw [bind_ok]
        split
        · obtain ⟨s1, hs1, _⟩ := ok_of_spec (UScalar.sub_spec (x := r0.incarnation.send.next) (y := 1#u64) (by scalar_tac))
          exact ⟨output.Planned.Segment { seq := s1, text := 0#u64, flags := arrive.ACK }, by simp [hs1]⟩
        · obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM r0
          rw [ho, bind_ok]
          cases o with
          | some p => exact ⟨output.Planned.Segment p, rfl⟩
          | none =>
            by_cases hu : u > 0#u64
            · exact ⟨output.Planned.Held, by simp [hu]⟩
            · exact ⟨output.Planned.Nothing, by simp [hu]⟩)

/-- `Conn::plan_new_initial` is total. -/
theorem plan_new_initial_total (row : conn.Conn B E) (unsent : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) :
    ∃ p, output.Conn.plan_new_initial iR iM eR eM row unsent = ok p := by
  unfold output.Conn.plan_new_initial
  simp only [lift, bind_ok]
  split
  · exact plan_new_tx_total iR iM eR eM row unsent true hiss hnext hwin hu2
  · have htxt : ∃ text : U64,
        (if unsent > 0#u64 then
          do let text1 ← output.Conn.sendable_counted iR iM eR eM row unsent row.incarnation.agreed.send_mss
             ok (row.incarnation.agreed, text1)
         else ok (row.incarnation.agreed, 0#u64)) = ok (row.incarnation.agreed, text) := by
      split
      · obtain ⟨t1, ht1⟩ := sendable_counted_total iR iM eR eM row unsent row.incarnation.agreed.send_mss hiss hwin hu2
        exact ⟨t1, by simp [ht1]⟩
      · exact ⟨0#u64, rfl⟩
    obtain ⟨text, htxt⟩ := htxt
    rw [htxt, bind_ok]
    exact plan_new_text_total iR iM eR eM { row with incarnation.agreed := row.incarnation.agreed } unsent text hwin hnext

/-- Limited Transmit planning is total for a valid segment size. -/
theorem plan_limited_transmit_total (row : conn.Conn B E) (unsent : U64)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ p, output.Conn.plan_limited_transmit iR iM eR eM row unsent = ok p := by
  unfold output.Conn.plan_limited_transmit
  obtain ⟨flight, hflight, _⟩ := sub0_exists row.incarnation.send.max row.incarnation.send.una
  rw [hflight, bind_ok]
  split
  · exact ⟨none, rfl⟩
  · obtain ⟨mss, hm, _⟩ := data_mss_cold_total iR iM eR eM row
    obtain ⟨available, ha, _⟩ := min64_exists unsent mss
    obtain ⟨room, hr⟩ := ts_byte_room_total iR iM eR eM row
    obtain ⟨text, ht, _⟩ := min64_exists available room
    rw [hm, bind_ok, ha, bind_ok, hr, bind_ok, ht, bind_ok]
    have hmul : (2#u64).val * row.incarnation.congestion.mss.val ≤ UScalar.max .U64 := by
      rw [uscalar_u64_max]
      change 2 * row.incarnation.congestion.mss.val ≤ 18446744073709551615
      omega
    obtain ⟨bonus, hb, _⟩ := ok_of_spec
      (UScalar.mul_spec (x := 2#u64) (y := row.incarnation.congestion.mss) hmul)
    rw [hb, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨limit, hl, _⟩ := min64_exists row.incarnation.send.window
      (core.num.U64.saturating_add row.incarnation.congestion.cwnd bonus)
    obtain ⟨left, hv, _⟩ := sub0_exists limit flight
    rw [hl, bind_ok, hv, bind_ok]
    split
    · exact ⟨none, rfl⟩
    · exact ⟨_, rfl⟩

/-- `Conn::plan_new_cold` is total. -/
theorem plan_new_cold_total (row : conn.Conn B E) (unsent : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ p, output.Conn.plan_new_cold iR iM eR eM row unsent = ok p := by
  unfold output.Conn.plan_new_cold
  obtain ⟨limited, hlimited⟩ := plan_limited_transmit_total iR iM eR eM row unsent hmss
  rw [hlimited, bind_ok]
  cases limited with
  | some p => exact ⟨output.Planned.Segment p, rfl⟩
  | none =>
    simp only [lift, bind_ok]
    split
    · exact plan_new_initial_total iR iM eR eM row unsent hiss hnext hwin hu2
    · exact plan_new_tx_total iR iM eR eM row unsent false hiss hnext hwin hu2

private def planNewBody (r0 : conn.Conn B E) (u : U64) : Result output.Planned := do
  let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
  let i1 ← lift (i ||| conn.COLD_LIMITED)
  let i2 ← lift (r0.incarnation.cold_mask &&& i1)
  if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM r0 u
  else
    let (a, text) ←
      if u > 0#u64 then
        do let text1 ← output.Conn.sendable_unsent iR iM eR eM r0 u r0.incarnation.agreed.send_mss
           ok (r0.incarnation.agreed, text1)
      else ok (r0.incarnation.agreed, 0#u64)
    output.Conn.plan_new_text iR iM eR eM { r0 with incarnation.agreed := a } u text

private theorem planNewBody_total (r0 : conn.Conn B E) (u : U64)
    (hiss : r0.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ r0.incarnation.send.next.val)
    (hwin : r0.incarnation.send.una.val + r0.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) (hmss : r0.incarnation.congestion.mss.val ≤ 65535) :
    ∃ p, planNewBody iR iM eR eM r0 u = ok p := by
  unfold planNewBody
  simp only [lift, bind_ok]
  split
  · exact plan_new_cold_total iR iM eR eM r0 u hiss hnext hwin hu2 hmss
  · have htxt : ∃ text : U64,
        (if u > 0#u64 then
          do let text1 ← output.Conn.sendable_unsent iR iM eR eM r0 u r0.incarnation.agreed.send_mss
             ok (r0.incarnation.agreed, text1)
         else ok (r0.incarnation.agreed, 0#u64)) = ok (r0.incarnation.agreed, text) := by
      split
      · obtain ⟨t1, ht1⟩ := sendable_unsent_total iR iM eR eM r0 u r0.incarnation.agreed.send_mss hwin hu2
        exact ⟨t1, by simp [ht1]⟩
      · exact ⟨0#u64, rfl⟩
    obtain ⟨text, htxt⟩ := htxt
    rw [htxt, bind_ok]
    exact plan_new_text_total iR iM eR eM { r0 with incarnation.agreed := r0.incarnation.agreed } u text hwin hnext

theorem plan_new_total (row : conn.Conn B E)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hbuf2 : 2 * row.send_buffer.len.val ≤ U64.max) (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ p, output.Conn.plan_new iR iM eR eM row = ok p := by
  unfold output.Conn.plan_new
  obtain ⟨u, hu, huv⟩ := unsent_total iR iM eR eM row
  rw [hu, bind_ok]
  have hu2 : 2 * u.val ≤ U64.max := by omega
  by_cases hu0 : u = 0#u64
  · simp only [hu0, ↓reduceIte]
    have h0b : 2 * (0#u64).val ≤ U64.max := by rw [u64_max_val]; change 0 ≤ 18446744073709551615; omega
    have hstep : ∀ (f : conn.Fin) (b : Bool) (owed : conn.KeepAlive) (b1 : Bool),
        f = row.incarnation.send.fin → owed = row.incarnation.keep_alive_owed →
        ∃ p, (if b && (¬ b1) then do
                let o ← output.Conn.plan_ack iR iM eR eM
                  { row with incarnation.keep_alive_owed := owed, incarnation.send := { row.incarnation.send with fin := f } }
                output.segment_or_nothing o
              else
                planNewBody iR iM eR eM
                  { row with incarnation.keep_alive_owed := owed, incarnation.send := { row.incarnation.send with fin := f } } 0#u64) = ok p := by
      intro f b owed b1 _ _
      by_cases hc : (b && (¬ b1)) = true
      · simp only [hc, ↓reduceIte]
        obtain ⟨oa, hoa, _⟩ := plan_ack_total iR iM eR eM
          { row with incarnation.keep_alive_owed := owed, incarnation.send := { row.incarnation.send with fin := f } }
        rw [hoa, bind_ok]; exact seg_or_nothing_total oa
      · have hcf : (b && (¬ b1)) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact planNewBody_total iR iM eR eM
          { row with incarnation.keep_alive_owed := owed, incarnation.send := { row.incarnation.send with fin := f } } 0#u64 hiss hnext hwin h0b hmss
    cases hf : row.incarnation.send.fin <;> cases hk : row.incarnation.keep_alive_owed <;> (
      rw [bind_ok]; simp only [uncurry_apply_pair]
      rw [bind_ok]; simp only [uncurry_apply_pair]
      exact hstep _ _ _ _ hf.symm hk.symm)
  · simp only [hu0, ↓reduceIte]
    exact planNewBody_total iR iM eR eM row u hiss hnext hwin hu2 hmss

private theorem lost_edge_loop_total (rows : Slice assemble.Run) (len : Usize) (mss dropped : U64)
    (lo hi : Nat)
    (hRuns : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (hmss : mss.val ≤ 65535)
    (hspan : hi - lo ≤ 1073741826) :
    ∀ (fuel : Nat) (above_bytes above_runs : U64) (i : Usize),
      i.val ≤ fuel → i.val ≤ len.val →
      (∀ j (hj : j < len.val), j = i.val →
        above_bytes.val + (rows.val[j]'(Nat.lt_of_lt_of_le hj hRuns.le_len)).start.val ≤ hi) →
      (i.val = len.val → above_bytes.val = 0) → above_runs.val < 3 →
      ∃ e, assemble.lost_edge_loop rows mss dropped above_bytes above_runs i = ok e ∧ e.val ≤ hi := by
  intro fuel
  induction fuel with
  | zero =>
    intro ab ar i hfuel _ _ _ _
    have hi0 : ¬ (i > 0#usize) := fun h => by have : 0 < i.val := h; omega
    refine ⟨0#u64, ?_, Nat.zero_le _⟩
    rw [assemble.lost_edge_loop]; simp only [hi0, ↓reduceIte]
  | succ fuel ih =>
    intro ab ar i hfuel hile hab hab0 har
    have hm_u64 := uscalar_u64_max
    by_cases hpos : 0 < i.val
    · have hpos' : i > 0#usize := hpos
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi1v' : i1.val = i.val - 1 := by simpa using hi1v.1
      have hi1_lt_len : i1.val < len.val := by omega
      have hi1_lt_rows : i1.val < rows.val.length := Nat.lt_of_lt_of_le hi1_lt_len hRuns.le_len
      have hidx : Slice.index_usize rows i1 = ok (rows.val[i1.val]'hi1_lt_rows) := by
        simp [Slice.index_usize, hi1_lt_rows]
      set run := rows.val[i1.val]'hi1_lt_rows
      have hrb := hRuns.bounds i1.val hi1_lt_len
      have hrb1 : lo ≤ run.start.val := hrb.1
      have hrb2 : run.start.val < run.«end».val := hrb.2.1
      have hrb3 : run.«end».val ≤ hi := hrb.2.2
      -- the octets counted so far lie above this run (the runs are apart)
      have habEnd : ab.val + run.«end».val ≤ hi := by
        by_cases hil : i.val < len.val
        · have hap : run.«end».val < (rows.val[i1.val + 1]'(by
              have := hRuns.le_len; omega)).start.val := hRuns.apart i1.val (by omega)
          have hnext := hab (i1.val + 1) (by omega) (by omega)
          omega
        · have := hab0 (by omega)
          omega
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := run.«end») (y := run.start) (by omega))
      have hi2v' : i2.val = run.«end».val - run.start.val := by simpa using hi2v.1
      have hab_b : ab.val + i2.val ≤ UScalar.max .U64 := by rw [hm_u64]; omega
      obtain ⟨ab1, hab1, hab1v⟩ := ok_of_spec (UScalar.add_spec (x := ab) (y := i2) hab_b)
      have hab1v' : ab1.val = ab.val + i2.val := by simpa using hab1v
      have runCount : ∃ ar1, (if dropped ≤ run.start then ar + 1#u64 else ok ar) = ok ar1 := by
        by_cases kept : dropped ≤ run.start
        · have har_b : ar.val + (1#u64).val ≤ UScalar.max .U64 := by
            rw [hm_u64]; change ar.val + 1 ≤ 18446744073709551615; omega
          obtain ⟨ar1, added, _⟩ := ok_of_spec (UScalar.add_spec (x := ar) (y := 1#u64) har_b)
          exact ⟨ar1, by simpa only [kept, ↓reduceIte] using added⟩
        · exact ⟨ar, by simp only [kept, ↓reduceIte]⟩
      obtain ⟨ar1, har1⟩ := runCount
      by_cases h3 : ar1.val ≥ 3
      · have h3' : ar1 >= 3#u64 := h3
        refine ⟨run.start, ?_, by omega⟩
        rw [assemble.lost_edge_loop]
        simp only [hpos', ↓reduceIte, hi1, hidx, hi2, hab1, har1, h3', bind_ok]
      · have h3' : ¬ (ar1 >= 3#u64) := h3
        have hmul_b : (2#u64).val * mss.val ≤ UScalar.max .U64 := by
          rw [hm_u64]; change 2 * mss.val ≤ 18446744073709551615; omega
        obtain ⟨i3, hi3, -⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hmul_b)
        by_cases hgt : (mss > 0#u64) && (ab1 > i3)
        · refine ⟨run.start, ?_, by omega⟩
          rw [assemble.lost_edge_loop]
          simp only [hpos', ↓reduceIte, hi1, hidx, hi2, hab1, har1, h3', hi3, hgt, bind_ok]
        · obtain ⟨e, he, heli⟩ := ih ab1 ar1 i1 (by omega) (by omega)
            (fun j hj hji => by
              subst hji
              show ab1.val + run.start.val ≤ hi
              omega)
            (fun _ => by omega) (by omega)
          refine ⟨e, ?_, heli⟩
          rw [assemble.lost_edge_loop]
          simp only [hpos', ↓reduceIte, hi1, hidx, hi2, hab1, har1, h3', hi3, hgt, bind_ok, he,
            Bool.false_eq_true]
    · have hpos' : ¬ (i > 0#usize) := hpos
      refine ⟨0#u64, ?_, Nat.zero_le _⟩
      rw [assemble.lost_edge_loop]; simp only [hpos', ↓reduceIte]

theorem lost_edge_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    ∃ e, assemble.Runs.lost_edge eR eM row.sacked row.incarnation.congestion.mss = ok e ∧
      e.val ≤ row.incarnation.send.max.val := by
  unfold assemble.Runs.lost_edge assemble.lost_edge
  rw [lwE.as_ref, bind_ok]
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hsack
  exact lost_edge_loop_total (lwE.view row.sacked.rows) row.sacked.len row.incarnation.congestion.mss
    row.sacked.dropped row.incarnation.send.una.val row.incarnation.send.max.val hok hmss hspan
    row.sacked.len.val 0#u64 0#u64 row.sacked.len (le_refl _) (le_refl _)
    (fun _ _ hji => by omega) (fun _ => rfl) (by decide)

private theorem first_hole_loop_total (rows : Slice assemble.Run) (len : Usize) (mx : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∀ (fuel : Nat) (cur : U64) (i : Usize),
      len.val - i.val ≤ fuel → cur.val < mx.val →
      ∃ hs he, assemble.first_hole_loop rows len mx cur i = ok (hs, he) ∧
        hs.val ≤ he.val ∧ he.val ≤ mx.val ∧ (hs.val < he.val → cur.val ≤ hs.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur i hfuel hlt
    have hge : ¬ (i < len) := fun h => by have : i.val < len.val := h; omega
    refine ⟨cur, mx, ?_, by omega, le_refl _, fun _ => le_refl _⟩
    rw [assemble.first_hole_loop]; simp only [hge, ↓reduceIte]
  | succ fuel ih =>
    intro cur i hfuel hlt
    by_cases hilt : i.val < len.val
    · have hilt' : i < len := hilt
      have hi_rows : i.val < rows.val.length := Nat.lt_of_lt_of_le hilt hlen
      have hidx : Slice.index_usize rows i = ok (rows.val[i.val]'hi_rows) := by
        simp [Slice.index_usize, hi_rows]
      set run := rows.val[i.val]'hi_rows
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi1v' : i1.val = i.val + 1 := by simpa using hi1v
      by_cases h1 : run.«end».val ≤ cur.val
      · have h1' : run.«end» <= cur := h1
        obtain ⟨hs, he, heq, hle, hmx, hcur⟩ := ih cur i1 (by omega) hlt
        refine ⟨hs, he, ?_, hle, hmx, hcur⟩
        rw [assemble.first_hole_loop]
        simp only [hilt', ↓reduceIte, hidx, h1', hi1, bind_ok, heq]
      · have h1' : ¬ (run.«end» <= cur) := h1
        by_cases h2 : cur.val < run.start.val
        · have h2' : run.start > cur := h2
          obtain ⟨m1, hm1, hm1v⟩ := min64_exists run.start mx
          refine ⟨cur, m1, ?_, by omega, by omega, fun _ => le_refl _⟩
          rw [assemble.first_hole_loop]
          simp only [hilt', ↓reduceIte, hidx, h1', h2', hm1, bind_ok]
        · have h2' : ¬ (run.start > cur) := h2
          by_cases h3 : mx.val ≤ run.«end».val
          · have h3' : run.«end» >= mx := h3
            refine ⟨mx, mx, ?_, le_refl _, le_refl _, fun h => by omega⟩
            rw [assemble.first_hole_loop]
            simp only [hilt', ↓reduceIte, hidx, h1', h2', h3', bind_ok]
          · have h3' : ¬ (run.«end» >= mx) := h3
            obtain ⟨hs, he, heq, hle, hmx, hcur⟩ := ih run.«end» i1 (by omega) (by omega)
            refine ⟨hs, he, ?_, hle, hmx, fun hlt2 => by have := hcur hlt2; omega⟩
            rw [assemble.first_hole_loop]
            simp only [hilt', ↓reduceIte, hidx, h1', h2', h3', hi1, bind_ok, heq]
    · have hge : ¬ (i < len) := hilt
      refine ⟨cur, mx, ?_, by omega, le_refl _, fun _ => le_refl _⟩
      rw [assemble.first_hole_loop]; simp only [hge, ↓reduceIte]

theorem first_hole_total (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (frm mx : U64)
    (hlen : r.len.val ≤ (lwE.view r.rows).length) :
    ∃ hs he, assemble.Runs.first_hole eR eM r frm mx = ok (hs, he) ∧
      (hs.val < he.val → frm.val ≤ hs.val ∧ he.val ≤ mx.val) := by
  unfold assemble.Runs.first_hole assemble.first_hole
  rw [lwE.as_ref, bind_ok]
  by_cases hge : mx.val ≤ frm.val
  · have hge' : frm >= mx := hge
    exact ⟨frm, frm, by simp [hge'], fun h => by omega⟩
  · have hge' : ¬ (frm >= mx) := hge
    obtain ⟨hs, he, heq, _, hmx, hcur⟩ :=
      first_hole_loop_total (lwE.view r.rows) r.len mx hlen r.len.val frm 0#usize
        (by simp) (by omega)
    exact ⟨hs, he, by simp [hge', heq], fun h => ⟨hcur h, hmx⟩⟩

private theorem plan_again_total_with_text (row : conn.Conn B E) (start text : U64)
    (hsum : start.val + text.val ≤ U64.max) :
    ∃ p, output.Conn.plan_again iR iM eR eM row start text = ok p ∧ p.text = text := by
  unfold output.Conn.plan_again
  have hm_u64 := uscalar_u64_max
  have hu64 := u64_max_val
  have hfin_body : ∀ fn : Bool,
      ∃ p : output.Plan, (do
        let flags ← if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK
        if fn then do let flags1 ← lift (flags ||| arrive.FIN); ok ({ seq := start, text, flags := flags1 } : output.Plan)
        else ok ({ seq := start, text, flags } : output.Plan)) = ok p ∧ p.text = text := by
    intro fn
    have hfl : ∃ fl : U8, (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) = ok fl := by
      split <;> exact ⟨_, rfl⟩
    obtain ⟨fl, hfl⟩ := hfl
    rw [hfl, bind_ok]
    cases fn <;> simp [lift]
  cases row.incarnation.send.fin with
  | None => simp only [bind_ok]; exact hfin_body false
  | Queued => simp only [bind_ok]; exact hfin_body false
  | Sent at' =>
    obtain ⟨s, hs, _⟩ := ok_of_spec (UScalar.add_spec (x := start) (y := text) (by omega))
    simp only [hs, bind_ok]
    exact hfin_body (decide (s = at'))

theorem plan_again_total (row : conn.Conn B E) (start text : U64)
    (hsum : start.val + text.val ≤ U64.max) :
    ∃ p, output.Conn.plan_again iR iM eR eM row start text = ok p := by
  obtain ⟨p, run, _⟩ := plan_again_total_with_text iR iM eR eM row start text hsum
  exact ⟨p, run⟩

theorem plan_first_total_with_buffer_bound (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val) :
    ∃ p, output.Conn.plan_first iR iM eR eM row = ok p ∧
      (∀ plan, p = some plan → plan.text.val ≤ row.send_buffer.len.val) := by
  unfold output.Conn.plan_first
  have hU : ∀ r, conn.Conn.unsent iR iM eR eM
      { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } =
      conn.Conn.unsent iR iM eR eM row := fun _ => rfl
  have hD : ∀ r, output.Conn.data_mss iR iM eR eM
      { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } =
      output.Conn.data_mss iR iM eR eM row := fun _ => rfl
  have hP : ∀ r st t, output.Conn.plan_again iR iM eR eM
      { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } st t =
      output.Conn.plan_again iR iM eR eM row st t := fun _ _ _ => rfl
  obtain ⟨u0, hu0, hu0v⟩ := unsent_total iR iM eR eM row
  obtain ⟨d0, hd0, _⟩ := data_mss_total iR iM eR eM row
  cases hrec : row.incarnation.congestion.recovery <;> simp only [bind_ok, uncurry_apply_pair]
  all_goals
    rw [hU, hu0, bind_ok, hD, hd0, bind_ok]
    split
    · rename_i hc
      have hand := (Bool.and_eq_true _ _).mp hc
      have hu_gt : u0 > 0#u64 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hand.1).2
      have hupos : 0 < u0.val := hu_gt
      refine ⟨some { seq := row.incarnation.send.una, text := 1#u64, flags := arrive.ACK ||| arrive.PSH },
        by simp only [lift, bind_ok], fun plan same => ?_⟩
      obtain rfl := Option.some.inj same
      have hlen : u0.val ≤ row.send_buffer.len.val := by omega
      show (1#u64 : U64).val ≤ row.send_buffer.len.val
      have h1 : (1#u64 : U64).val = 1 := rfl
      omega
    obtain ⟨m0, hm0, hm0v⟩ := min64_exists row.incarnation.send_cold.rxt row.incarnation.send.max
    obtain ⟨frm, hfrm, hfrmv⟩ := max64_exists row.incarnation.send.una m0
    obtain ⟨hs, he, hhole, hhb⟩ := first_hole_total eR eM lwE row.sacked frm row.incarnation.send.max hsack.len_le
    rw [hm0, bind_ok, hfrm, bind_ok, hhole, bind_ok]; simp only [uncurry_apply_pair]
    have hsa : ∃ st av : U64,
        (if (row.sacked.len > 0#usize) && (hs < he) then
          do let i1 ← lift (UScalar.cast .U64 row.send_buffer.len)
             let i2 ← seq.sub0 hs row.incarnation.send.una
             let held ← seq.sub0 i1 i2
             let i3 ← he - hs
             let i4 ← seq.min64 i3 held
             ok (hs, i4)
         else
          do let i1 ← seq.sub0 row.incarnation.send.max row.incarnation.send.una
             let i2 ← lift (UScalar.cast .U64 row.send_buffer.len)
             let i3 ← seq.min64 i1 i2
             ok (row.incarnation.send.una, i3)) = ok (st, av) ∧
        st.val + av.val ≤ row.incarnation.send.max.val ∧ av.val ≤ row.send_buffer.len.val := by
      cases hc : ((row.sacked.len > 0#usize) && (hs < he)) with
      | true =>
        have hlt : hs.val < he.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
        have ⟨_, hhe_le⟩ := hhb hlt
        obtain ⟨i2, hi2, _⟩ := sub0_exists hs row.incarnation.send.una
        obtain ⟨held, hheld, heldVal⟩ := sub0_exists (UScalar.cast .U64 row.send_buffer.len) i2
        obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.sub_spec (x := he) (y := hs) (by omega))
        have hi3v' : i3.val = he.val - hs.val := by simpa using hi3v.1
        obtain ⟨i4, hi4, hi4v⟩ := min64_exists i3 held
        have castVal := cast_usize_u64_val row.send_buffer.len
        exact ⟨hs, i4, by simp [lift, hi2, hheld, hi3, hi4], by omega, by omega⟩
      | false =>
        obtain ⟨i1, hi1, hi1v⟩ := sub0_exists row.incarnation.send.max row.incarnation.send.una
        obtain ⟨i3, hi3, hi3v⟩ := min64_exists i1 (UScalar.cast .U64 row.send_buffer.len)
        have castVal := cast_usize_u64_val row.send_buffer.len
        exact ⟨row.incarnation.send.una, i3, by simp [lift, hi1, hi3], by omega, by omega⟩
    obtain ⟨st, av, hsa, hsum, avBound⟩ := hsa
    rw [hsa, bind_ok]; simp only [uncurry_apply_pair]
    obtain ⟨room, hroom, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una row.incarnation.send.window) st
    obtain ⟨txt, htxt, htxtv⟩ := min64_exists av d0
    obtain ⟨txt', htxt', htxtv'⟩ := min64_exists txt room
    simp only [lift, bind_ok]
    rw [hroom, bind_ok, htxt, bind_ok, htxt', bind_ok]
    have hlim := limit_val
    have hu64 := u64_max_val
    obtain ⟨p, hp, textEq⟩ := plan_again_total_with_text iR iM eR eM row st txt' (by omega)
    rw [hP, hp, bind_ok]
    split
    · exact ⟨none, rfl, fun plan impossible => by cases impossible⟩
    · exact ⟨some p, rfl, fun plan same => by
        obtain rfl := Option.some.inj same
        rw [textEq]
        omega⟩

theorem plan_first_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val) :
    ∃ p, output.Conn.plan_first iR iM eR eM row = ok p := by
  obtain ⟨p, run, _⟩ := plan_first_total_with_buffer_bound iR iM eR eM lwE row hsack hmax_lt huna_le
  exact ⟨p, run⟩

theorem plan_lost_total_with_buffer_bound (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    ∃ o, output.Conn.plan_lost iR iM eR eM row = ok o ∧
      (∀ plan, o = some plan → plan.text.val ≤ row.send_buffer.len.val) := by
  unfold output.Conn.plan_lost
  obtain ⟨frm, hfrm, _⟩ := max64_exists row.incarnation.send.una row.incarnation.send_cold.rxt
  obtain ⟨edge, hedge, hedgel⟩ := lost_edge_total eR eM lwE row hsack hmss hspan
  obtain ⟨hs, he, hhole, hhb⟩ := first_hole_total eR eM lwE row.sacked frm edge hsack.len_le
  rw [hfrm, bind_ok, hedge, bind_ok, hhole, bind_ok]; simp only [uncurry_apply_pair]
  by_cases hge : he.val ≤ hs.val
  · have hge' : hs >= he := hge
    exact ⟨none, by simp [hge'], fun plan impossible => by cases impossible⟩
  · have hge' : ¬ (hs >= he) := hge
    have hlt : hs.val < he.val := by omega
    have ⟨_, hhe_le⟩ := hhb hlt
    obtain ⟨i1, hi1, _⟩ := sub0_exists hs row.incarnation.send.una
    obtain ⟨held, hheld, heldVal⟩ := sub0_exists (UScalar.cast .U64 row.send_buffer.len) i1
    obtain ⟨room, hroom, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una row.incarnation.send.window) hs
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := he) (y := hs) (by omega))
    have hi2v' : i2.val = he.val - hs.val := by simpa using hi2v.1
    obtain ⟨i3, hi3, hi3v⟩ := min64_exists i2 held
    obtain ⟨dm, hdm, _⟩ := data_mss_total iR iM eR eM row
    obtain ⟨i6, hi6, hi6v⟩ := min64_exists i3 dm
    obtain ⟨txt, htxt, htxtv⟩ := min64_exists i6 room
    have hlim := limit_val
    have hm_u64 := uscalar_u64_max
    have hu64 := u64_max_val
    simp only [hge', ↓reduceIte, lift, bind_ok, hi1, hheld, hroom, hi2, hi3, hdm, hi6, htxt]
    by_cases hskip : ((txt = 0#u64) ||
        (core.num.U64.saturating_add hs txt >
          core.num.U64.saturating_add row.incarnation.send.una row.incarnation.congestion.cwnd)) = true
    · exact ⟨none, by simp only [hskip, ↓reduceIte], fun plan impossible => by cases impossible⟩
    · have hskip_f : ((txt = 0#u64) ||
          (core.num.U64.saturating_add hs txt >
            core.num.U64.saturating_add row.incarnation.send.una row.incarnation.congestion.cwnd)) = false :=
        Bool.eq_false_iff.mpr hskip
      obtain ⟨p, hp, textEq⟩ := plan_again_total_with_text iR iM eR eM row hs txt (by omega)
      refine ⟨some p, by simp only [hskip_f, Bool.false_eq_true, ↓reduceIte, hp, bind_ok], ?_⟩
      intro plan same
      obtain rfl := Option.some.inj same
      have castVal := cast_usize_u64_val row.send_buffer.len
      rw [textEq]
      omega

theorem plan_lost_total (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn B E)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    ∃ o, output.Conn.plan_lost iR iM eR eM row = ok o := by
  obtain ⟨o, run, _⟩ := plan_lost_total_with_buffer_bound iR iM eR eM lwE row hsack hmss hmax_lt hspan
  exact ⟨o, run⟩

private theorem zero_output_tail_not_held (row : conn.Conn B E)
    (run : (do
      let keep ← match row.incarnation.keep_alive_owed with
        | .No => ok false
        | .Owed => ok true
      if (keep && (row.incarnation.send.max = row.incarnation.send.una)) && (¬ row.incarnation.ack_owed) then
        let seq ← row.incarnation.send.next - 1#u64
        ok (output.Planned.Segment { seq := seq, text := 0#u64, flags := arrive.ACK })
      else
        let ack ← output.Conn.plan_ack iR iM eR eM row
        match ack with
        | none => ok output.Planned.Nothing
        | some plan => ok (output.Planned.Segment plan)) = ok output.Planned.Held) : False := by
  obtain ⟨keep, _, run⟩ := bind_ok_inv run
  split at run
  · obtain ⟨seq, _, run⟩ := bind_ok_inv run
    cases ok_inj run
  · obtain ⟨ack, _, run⟩ := bind_ok_inv run
    cases ack <;> cases ok_inj run

private theorem plan_ecn_hold_zero_not_held (row : conn.Conn B E)
    (run : output.Conn.plan_ecn_hold iR iM eR eM row 0#u64 = ok output.Planned.Held) : False := by
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at run
  obtain ⟨mss, _, run⟩ := bind_ok_inv run
  obtain ⟨room, _, run⟩ := bind_ok_inv run
  obtain ⟨retransmitRoom, _, run⟩ := bind_ok_inv run
  have falseZero : ¬ ((0#u64 : U64) > 0#u64) := by decide
  simp only [falseZero, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at run
  obtain ⟨fin, _, run⟩ := bind_ok_inv run
  cases fin with
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at run
    cases ok_inj run
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨reached, _, run⟩ := bind_ok_inv run
    exact zero_output_tail_not_held iR iM eR eM row run

private theorem plan_new_tx_zero_not_held (row : conn.Conn B E) (counted : Bool)
    (run : output.Conn.plan_new_tx iR iM eR eM row 0#u64 counted = ok output.Planned.Held) : False := by
  unfold output.Conn.plan_new_tx at run
  split at run
  · exact plan_ecn_hold_zero_not_held iR iM eR eM row run
  · obtain ⟨mss, _, run⟩ := bind_ok_inv run
    obtain ⟨room, _, run⟩ := bind_ok_inv run
    obtain ⟨⟨recovery, fast⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨hold, _, run⟩ := bind_ok_inv run
    have falseZero : ¬ ((0#u64 : U64) > 0#u64) := by decide
    simp only [falseZero, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, bind_ok, uncurry_apply_pair] at run
    split at run
    · obtain ⟨fin, _, run⟩ := bind_ok_inv run
      cases fin with
      | true =>
        simp only [↓reduceIte, lift, bind_ok] at run
        cases ok_inj run
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨reached, _, run⟩ := bind_ok_inv run
        exact zero_output_tail_not_held iR iM eR eM _ run
    · obtain ⟨reached, _, run⟩ := bind_ok_inv run
      exact zero_output_tail_not_held iR iM eR eM _ run

private theorem plan_new_text_zero_not_held (row : conn.Conn B E)
    (run : output.Conn.plan_new_text iR iM eR eM row 0#u64 0#u64 = ok output.Planned.Held) : False := by
  unfold output.Conn.plan_new_text at run
  have falseZero : ¬ ((0#u64 : U64) > 0#u64) := by decide
  simp only [falseZero, ↓reduceIte, bind_ok, uncurry_apply_pair] at run
  obtain ⟨fin, _, run⟩ := bind_ok_inv run
  cases fin with
  | true =>
    simp only [Bool.or_true, ↓reduceIte, lift, bind_ok] at run
    cases ok_inj run
  | false =>
    simp only [Bool.or_false, falseZero, decide_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨reached, _, run⟩ := bind_ok_inv run
    exact zero_output_tail_not_held iR iM eR eM _ run


private theorem plan_new_cold_zero_not_held (row : conn.Conn B E)
    (run : output.Conn.plan_new_cold iR iM eR eM row 0#u64 = ok output.Planned.Held) : False := by
  unfold output.Conn.plan_new_cold at run
  obtain ⟨limited, -, run⟩ := bind_ok_inv run
  cases limited with
  | some _ => cases ok_inj run
  | none =>
    simp only [lift, bind_ok] at run
    split at run
    · unfold output.Conn.plan_new_initial at run
      simp only [lift, bind_ok] at run
      split at run
      · exact plan_new_tx_zero_not_held iR iM eR eM row true run
      · simp only [show ¬ ((0#u64 : U64) > 0#u64) from by decide, ↓reduceIte,
          bind_ok, uncurry_apply_pair] at run
        exact plan_new_text_zero_not_held iR iM eR eM _ run
    · exact plan_new_tx_zero_not_held iR iM eR eM row false run

private theorem planNewBody_zero_not_held (row : conn.Conn B E)
    (run : planNewBody iR iM eR eM row 0#u64 = ok output.Planned.Held) : False := by
  unfold planNewBody at run
  simp only [lift, bind_ok] at run
  split at run
  · exact plan_new_cold_zero_not_held iR iM eR eM row run
  · simp only [show ¬ ((0#u64 : U64) > 0#u64) from by decide, ↓reduceIte,
      bind_ok, uncurry_apply_pair] at run
    exact plan_new_text_zero_not_held iR iM eR eM _ run

private theorem plan_new_held_buffer_positive (row : conn.Conn B E)
    (run : output.Conn.plan_new iR iM eR eM row = ok output.Planned.Held) :
    0 < row.send_buffer.len.val := by
  by_contra absent
  have empty : row.send_buffer.len.val = 0 := by omega
  obtain ⟨unsent, read, value⟩ := unsent_total iR iM eR eM row
  have zero : unsent = 0#u64 := UScalar.eq_of_val_eq (by rw [value, empty]; simp)
  unfold output.Conn.plan_new at run
  rw [read, bind_ok, zero] at run
  simp only [↓reduceIte] at run
  obtain ⟨⟨fin, noFin⟩, _, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨keep, keepOwed⟩, _, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨ack, _, run⟩ := bind_ok_inv run
    cases ack <;> unfold output.segment_or_nothing at run <;> cases ok_inj run
  · exact planNewBody_zero_not_held iR iM eR eM
      { row with incarnation.keep_alive_owed := keep, incarnation.send := { row.incarnation.send with fin := fin } } run

private theorem plan_owed_held_buffer_positive (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (sack : TcpLayerSackInv.SackBoardInv lwE row)
    (mss : row.incarnation.congestion.mss.val ≤ 65535) (maximum : row.incarnation.send.max.val < seq.LIMIT.val)
    (ordered : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (run : output.Conn.plan_owed iR iM eR eM row = ok output.Planned.Held) :
    0 < row.send_buffer.len.val := by
  unfold output.Conn.plan_owed at run
  obtain ⟨candidate, selected, run⟩ := bind_ok_inv run
  cases candidate with
  | none => exact plan_new_held_buffer_positive iR iM eR eM row run
  | some plan =>
    obtain ⟨held, capped, run⟩ := bind_ok_inv run
    cases held with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      cases ok_inj run
    | true =>
      have positive : 0 < plan.text.val := by
        unfold output.Conn.stamp_held at capped
        obtain ⟨room, _, capped⟩ := bind_ok_inv capped
        have both := ok_inj capped
        simp only [Bool.and_eq_true, decide_eq_true_eq] at both
        exact both.1
      have bound : plan.text.val ≤ row.send_buffer.len.val := by
        unfold output.Conn.plan_resend at selected
        cases resend : row.incarnation.resend with
        | No =>
          simp only [resend, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at selected
          have same : ({ row with incarnation.resend := .No } : conn.Conn B E) = row := by rw [← resend]
          rw [same] at selected
          obtain ⟨candidate, actual, bound⟩ := plan_first_total_with_buffer_bound iR iM eR eM lwE row sack maximum ordered
          exact bound plan (ok_inj (actual.symm.trans selected))
        | First =>
          simp only [resend, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at selected
          have same : ({ row with incarnation.resend := .First } : conn.Conn B E) = row := by rw [← resend]
          rw [same] at selected
          obtain ⟨candidate, actual, bound⟩ := plan_first_total_with_buffer_bound iR iM eR eM lwE row sack maximum ordered
          exact bound plan (ok_inj (actual.symm.trans selected))
        | Lost =>
          simp only [resend, bind_ok, uncurry_apply_pair, ↓reduceIte] at selected
          have same : ({ row with incarnation.resend := .Lost } : conn.Conn B E) = row := by rw [← resend]
          rw [same] at selected
          obtain ⟨candidate, actual, bound⟩ := plan_lost_total_with_buffer_bound iR iM eR eM lwE row sack mss maximum span
          exact bound plan (ok_inj (actual.symm.trans selected))
      exact positive.trans_le bound

private theorem plan_open_held_buffer_positive (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (sack : TcpLayerSackInv.SackBoardInv lwE row)
    (mss : row.incarnation.congestion.mss.val ≤ 65535) (maximum : row.incarnation.send.max.val < seq.LIMIT.val)
    (ordered : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (run : output.Conn.plan_open iR iM eR eM row = ok output.Planned.Held) :
    0 < row.send_buffer.len.val := by
  unfold output.Conn.plan_open at run
  split at run
  · simp only [lift, bind_ok] at run
    obtain ⟨candidate, _, run⟩ := bind_ok_inv run
    cases candidate <;> unfold output.segment_or_nothing at run <;> cases ok_inj run
  · cases resend : row.incarnation.resend with
    | No =>
      simp only [resend, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
      exact plan_new_held_buffer_positive iR iM eR eM _ run
    | First =>
      simp only [resend, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      have same : ({ row with incarnation.resend := .First } : conn.Conn B E) = row := by rw [← resend]
      rw [same] at run
      exact plan_owed_held_buffer_positive iR iM eR eM lwE row sack mss maximum ordered span run
    | Lost =>
      simp only [resend, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      have same : ({ row with incarnation.resend := .Lost } : conn.Conn B E) = row := by rw [← resend]
      rw [same] at run
      exact plan_owed_held_buffer_positive iR iM eR eM lwE row sack mss maximum ordered span run

/-- A real Held result requires buffered data; a queued empty FIN cannot take it. -/
theorem plan_held_buffer_positive {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
    (held : planOf mem row = ok output.Planned.Held) :
    0 < row.send_buffer.len.val := by
  have wf := rows.slot_wf i row slot
  have openCase (four : HasFourTuple row.incarnation.state)
      (run : output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok output.Planned.Held) :
      0 < row.send_buffer.len.val := by
    obtain ⟨_, _, _, _, _, _, sack, _, _, _, _, _, _, _, _, bounds⟩ := wf
    obtain ⟨_, _, lower, upper, maximum, span, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, congestion, _⟩ := bounds four
    exact plan_open_held_buffer_positive _ _ _ _ (runsLaw laws) row sack congestion.1 maximum
      (lower.trans upper) span run
  change output.Conn.plan _ _ _ _ row = ok output.Planned.Held at held
  unfold output.Conn.plan at held
  cases state : row.incarnation.state with
  | Closed | Listen | SynSent | TimeWait =>
    rw [state] at held
    obtain ⟨candidate, _, held⟩ := bind_ok_inv held
    cases candidate <;> unfold output.segment_or_nothing at held <;> cases ok_inj held
  | SynReceived =>
    rw [state] at held
    unfold output.Conn.plan_syn_received at held
    by_cases initial : row.incarnation.send.next = row.incarnation.send.iss
    · simp only [initial, ↓reduceIte, lift, bind_ok] at held
      obtain ⟨candidate, _, held⟩ := bind_ok_inv held
      cases candidate <;> unfold output.segment_or_nothing at held <;> cases ok_inj held
    · simp only [initial, ↓reduceIte] at held
      cases fin : row.incarnation.send.fin with
      | None | Sent at_ =>
        simp only [fin, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at held
        obtain ⟨candidate, _, held⟩ := bind_ok_inv held
        cases candidate <;> unfold output.segment_or_nothing at held <;> cases ok_inj held
      | Queued =>
        simp only [fin, bind_ok, uncurry_apply_pair, ↓reduceIte] at held
        by_cases empty : row.send_buffer.len = 0#usize
        · simp only [empty, ↓reduceIte, lift, bind_ok] at held
          cases ok_inj held
        · simp only [empty, ↓reduceIte] at held
          obtain ⟨candidate, _, held⟩ := bind_ok_inv held
          cases candidate <;> unfold output.segment_or_nothing at held <;> cases ok_inj held
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    rw [state] at held
    exact openCase (by rw [state]; trivial) held

#print axioms plan_first_total_with_buffer_bound
#print axioms plan_lost_total_with_buffer_bound
#print axioms plan_held_buffer_positive

/-- Full unconditional totality of `planOf mem row` for every well-formed slot row. -/
theorem planOf_total {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s i row) :
    ∃ p, planOf mem row = ok p := by
  have hwf := hRows.slot_wf i row hslot
  unfold planOf output.Conn.plan
  have hlim := limit_val
  have hcyc := cycle_val
  have hu64 := u64_max_val
  have husz := usize_max_le_u64_max
  have hbuf2 : 2 * row.send_buffer.len.val ≤ U64.max := by
    have h1 := hwf.2.1.1
    have h2 := hwf.2.1.2.1
    omega
  have hopen : HasFourTuple row.incarnation.state →
      ∃ p, output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p := by
    intro h4
    have h4w := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4
    simp only [conn.Conn.send, conn.Conn.congestion] at h4w
    have hsack := hwf.2.2.2.2.2.2.1
    have hnext : 1 ≤ row.incarnation.send.next.val := by omega
    have hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max := by omega
    have hiss : row.incarnation.send.iss.val < U64.max := by omega
    have hmss : row.incarnation.congestion.mss.val ≤ 65535 := h4w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    unfold output.Conn.plan_open
    by_cases hni : row.incarnation.send.next = row.incarnation.send.iss
    · simp only [hni, ↓reduceIte, lift, bind_ok]
      obtain ⟨o, ho⟩ := plan_syn_total _ _ _ _ row (arrive.SYN ||| arrive.ACK)
      rw [ho, bind_ok]; exact seg_or_nothing_total o
    · simp only [hni, ↓reduceIte]
      cases hr : row.incarnation.resend with
      | No =>
        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
        have hwith : ({ row with incarnation.resend := conn.Resend.No } : conn.Conn Bf Rn) = row := by rw [← hr]
        rw [hwith]
        exact plan_new_total _ _ _ _ row hiss hnext hwin hbuf2 hmss
      | First =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        have hwith : ({ row with incarnation.resend := conn.Resend.First } : conn.Conn Bf Rn) = row := by rw [← hr]
        rw [hwith]
        unfold output.Conn.plan_owed output.Conn.plan_resend
        simp only [hr, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        rw [hwith]
        obtain ⟨o, ho⟩ := plan_first_total _ _ _ _ (runsLaw laws) row hsack h4w.2.2.2.2.1
          (Nat.le_trans h4w.2.2.1 h4w.2.2.2.1)
        rw [ho, bind_ok]
        cases o with
        | some p =>
          obtain ⟨hb, hhb⟩ := stamp_held_total _ _ _ _ row p
          dsimp only
          rw [hhb, bind_ok]
          split
          · obtain ⟨o1, ho1, _⟩ := plan_ack_total _ _ _ _ row
            rw [ho1, bind_ok]
            cases o1 <;> exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        | none => exact plan_new_total _ _ _ _ row hiss hnext hwin hbuf2 hmss
      | Lost =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        have hwith : ({ row with incarnation.resend := conn.Resend.Lost } : conn.Conn Bf Rn) = row := by rw [← hr]
        rw [hwith]
        unfold output.Conn.plan_owed output.Conn.plan_resend
        simp only [hr, bind_ok, uncurry_apply_pair, ↓reduceIte]
        rw [hwith]
        obtain ⟨o, ho⟩ := plan_lost_total _ _ _ _ (runsLaw laws) row hsack hmss
          h4w.2.2.2.2.1 h4w.2.2.2.2.2.1
        rw [ho, bind_ok]
        cases o with
        | some p =>
          obtain ⟨hb, hhb⟩ := stamp_held_total _ _ _ _ row p
          dsimp only
          rw [hhb, bind_ok]
          split
          · obtain ⟨o1, ho1, _⟩ := plan_ack_total _ _ _ _ row
            rw [ho1, bind_ok]
            cases o1 <;> exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        | none => exact plan_new_total _ _ _ _ row hiss hnext hwin hbuf2 hmss
  cases hst : row.incarnation.state with
  | Closed | Listen =>
    obtain ⟨o, ho, _⟩ := plan_ack_total _ _ _ _ row
    rw [ho, bind_ok]; exact seg_or_nothing_total o
  | SynSent =>
    obtain ⟨o, ho⟩ := plan_syn_total _ _ _ _ row arrive.SYN
    rw [ho, bind_ok]; exact seg_or_nothing_total o
  | SynReceived => exact plan_syn_received_total _ _ _ _ row
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    exact hopen (by rw [hst]; trivial)
  | TimeWait =>
    obtain ⟨o, ho, _⟩ := plan_ack_total _ _ _ _ row
    rw [ho, bind_ok]; exact seg_or_nothing_total o

end PlanTotal

/-! ## `ack_owed = true` implies `plan ≠ Nothing` -/

section AckNotNothing

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem plan_ecn_hold_ack_owed (row : conn.Conn B E) (u : U64) (p : output.Planned)
    (h : output.Conn.plan_ecn_hold iR iM eR eM row u = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨mss, _, h⟩ := bind_ok_inv h
  obtain ⟨tsr, _, h⟩ := bind_ok_inv h
  obtain ⟨rr, _, h⟩ := bind_ok_inv h
  have htail : (do
      let b ← output.Conn.fin_goes iR iM eR eM row 0#u64 u
      if b then
        let i ← lift (arrive.ACK ||| arrive.FIN)
        ok (output.Planned.Segment { seq := row.incarnation.send.next, text := 0#u64, flags := i })
      else
        let b1 ← seq.reached row.incarnation.timers.persist row.now
        if (((((row.incarnation.send.window = 0#u64) && b1) && (row.incarnation.send.max = row.incarnation.send.una)) && (u > 0#u64)) &&
            (mss > 0#u64)) && (tsr > 0#u64) then
          let i ← output.Conn.fits iR iM eR eM row u mss
          let fits ← seq.min64 i tsr
          let i1 ← lift (arrive.ACK ||| arrive.PSH)
          if fits > 0#u64 then
            ok (output.Planned.Segment { seq := row.incarnation.send.next, text := fits, flags := i1 })
          else
            ok (output.Planned.Segment { seq := row.incarnation.send.next, text := 1#u64, flags := i1 })
        else
          let b2 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
          if (b2 && (row.incarnation.send.max = row.incarnation.send.una)) && (¬ row.incarnation.ack_owed) then
            let i ← row.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else
            let o ← output.Conn.plan_ack iR iM eR eM row
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok p →
      ∃ pl, p = output.Planned.Segment pl := by
    intro ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    split at ht
    · simp only [lift, bind_ok] at ht; obtain rfl := ok_inj ht; exact ⟨_, rfl⟩
    · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        simp only [lift, bind_ok] at ht
        split at ht <;> (obtain rfl := ok_inj ht; exact ⟨_, rfl⟩)
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        split at ht
        · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain rfl := ok_inj ht; exact ⟨_, rfl⟩
        · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
          obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM row
          rw [ho] at ho'; obtain rfl := ok_inj ho'
          obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
          rw [hp'] at ht
          obtain rfl := ok_inj ht; exact ⟨_, rfl⟩
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := ok_inj h; exact ⟨_, rfl⟩
      · obtain rfl := ok_inj h; exact ⟨_, rfl⟩
    · exact htail h
  · exact htail h

private theorem plan_new_tx_ack_owed (row : conn.Conn B E) (u : U64) (counted : Bool)
    (p : output.Planned)
    (h : output.Conn.plan_new_tx iR iM eR eM row u counted = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact plan_ecn_hold_ack_owed iR iM eR eM row u p h ha h1 h2 h3
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨tsr, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have htail : ∀ (hold : Bool) (r0 : conn.Conn B E),
        r0.incarnation.ack_owed = true → r0.incarnation.state ≠ .Closed → r0.incarnation.state ≠ .Listen → r0.incarnation.state ≠ .SynSent →
        (do
          let b ← seq.reached row.incarnation.timers.persist row.now
          if (((((¬ (in_fast && hold)) && b) && (r0.incarnation.send.max = r0.incarnation.send.una)) && (u > 0#u64)) && (mss >
            0#u64)) && (tsr > 0#u64) then
            let i ← output.Conn.fits iR iM eR eM r0 u mss
            let fits ← seq.min64 i tsr
            let i1 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64 then
              ok (output.Planned.Segment { seq := r0.incarnation.send.next, text := fits, flags := i1 })
            else
              ok (output.Planned.Segment { seq := r0.incarnation.send.next, text := 1#u64, flags := i1 })
          else
            let b1 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
            if (b1 && (r0.incarnation.send.max = r0.incarnation.send.una)) && (¬ r0.incarnation.ack_owed) then
              let i ← r0.incarnation.send.next - 1#u64
              ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
            else
              let o ← output.Conn.plan_ack iR iM eR eM r0
              match o with
              | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)) = ok p →
        ∃ pl, p = output.Planned.Segment pl := by
      intro hold r0 ha0 h10 h20 h30 ht
      obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        simp only [lift, bind_ok] at ht
        split at ht <;> (obtain rfl := ok_inj ht; exact ⟨_, rfl⟩)
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        split at ht
        · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain rfl := ok_inj ht; exact ⟨_, rfl⟩
        · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
          obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM r0
          rw [ho] at ho'; obtain rfl := ok_inj ho'
          obtain ⟨p', hp'⟩ := hsome ha0 h10 h20 h30
          rw [hp'] at ht
          obtain rfl := ok_inj ht; exact ⟨_, rfl⟩
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨fin, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · simp only [lift, bind_ok] at h; obtain rfl := ok_inj h; exact ⟨_, rfl⟩
        · obtain rfl := ok_inj h; exact ⟨_, rfl⟩
      · exact htail hold { row with incarnation.send := s, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } } ha h1 h2 h3 h
    · exact htail hold { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } ha h1 h2 h3 h

private theorem plan_new_text_ack_owed (r0 : conn.Conn B E) (u text : U64) (p : output.Planned)
    (hb : output.Conn.plan_new_text iR iM eR eM r0 u text = ok p)
    (ha0 : r0.incarnation.ack_owed = true)
    (h10 : r0.incarnation.state ≠ .Closed) (h20 : r0.incarnation.state ≠ .Listen) (h30 : r0.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold output.Conn.plan_new_text at hb
  obtain ⟨fin, _, hb⟩ := bind_ok_inv hb
  split at hb
  · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
    split at hb
    · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      obtain rfl := ok_inj hb; exact ⟨_, rfl⟩
    · obtain rfl := ok_inj hb; exact ⟨_, rfl⟩
  · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
    split at hb
    · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      split at hb <;> (obtain rfl := ok_inj hb; exact ⟨_, rfl⟩)
    · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      split at hb
      · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
        obtain rfl := ok_inj hb; exact ⟨_, rfl⟩
      · obtain ⟨o, ho, hb⟩ := bind_ok_inv hb
        obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM r0
        rw [ho] at ho'; obtain rfl := ok_inj ho'
        obtain ⟨p', hp'⟩ := hsome ha0 h10 h20 h30
        rw [hp'] at hb
        obtain rfl := ok_inj hb; exact ⟨_, rfl⟩

private theorem plan_new_cold_ack_owed (row : conn.Conn B E) (u : U64) (p : output.Planned)
    (h : output.Conn.plan_new_cold iR iM eR eM row u = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨limited, -, h⟩ := bind_ok_inv h
  cases limited with
  | some pl => exact ⟨pl, (ok_inj h).symm⟩
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact plan_new_tx_ack_owed iR iM eR eM row u true p h ha h1 h2 h3
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact plan_new_text_ack_owed iR iM eR eM { row with incarnation.agreed := a } u text p h ha h1 h2 h3
    · exact plan_new_tx_ack_owed iR iM eR eM row u false p h ha h1 h2 h3

private theorem planNewBody_ack_owed (r0 : conn.Conn B E) (u : U64) (p : output.Planned)
    (hb : planNewBody iR iM eR eM r0 u = ok p)
    (ha0 : r0.incarnation.ack_owed = true)
    (h10 : r0.incarnation.state ≠ .Closed) (h20 : r0.incarnation.state ≠ .Listen) (h30 : r0.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold planNewBody at hb
  simp only [lift, bind_ok] at hb
  split at hb
  · exact plan_new_cold_ack_owed iR iM eR eM r0 u p hb ha0 h10 h20 h30
  · obtain ⟨⟨a, text⟩, _, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
    exact plan_new_text_ack_owed iR iM eR eM { r0 with incarnation.agreed := a } u text p hb ha0 h10 h20 h30

private theorem plan_new_ack_owed (row : conn.Conn B E) (p : output.Planned)
    (h : output.Conn.plan_new iR iM eR eM row = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨o, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨oa, hoa, h⟩ := bind_ok_inv h
      obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM { row with incarnation.keep_alive_owed := o, incarnation.send := { row.incarnation.send with fin := f } }
      rw [hoa] at ho'; obtain rfl := ok_inj ho'
      obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
      rw [hp'] at h
      simp only [output.segment_or_nothing] at h
      obtain rfl := ok_inj h; exact ⟨_, rfl⟩
    · exact planNewBody_ack_owed iR iM eR eM { row with incarnation.keep_alive_owed := o, incarnation.send := { row.incarnation.send with fin := f } } u p h ha h1 h2 h3
  · exact planNewBody_ack_owed iR iM eR eM row u p h ha h1 h2 h3

/-- Whenever a synchronized or `SYN-RECEIVED` or `TIME-WAIT` row has `ack_owed = true`,
its `planOf` is a segment: neither `Nothing` nor `Held`. A retransmission held by the
timestamp byte budget gives way to the owed ACK. -/
theorem ack_owed_plan_segment {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (p : output.Planned)
    (hp : planOf mem row = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold planOf output.Conn.plan at hp
  have hopen : ∀ (h4 : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .SynSent),
      output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok p →
      ∃ pl, p = output.Planned.Segment pl := by
    intro ⟨hc, hl, hs⟩ ho
    unfold output.Conn.plan_open at ho
    by_cases hni : row.incarnation.send.next = row.incarnation.send.iss
    · simp only [hni, ↓reduceIte, lift, bind_ok] at ho
      obtain ⟨o, hoa, ho⟩ := bind_ok_inv ho
      unfold output.Conn.plan_syn at hoa
      simp only [hni, ↓reduceIte] at hoa
      obtain rfl := ok_inj hoa
      simp only [output.segment_or_nothing] at ho
      obtain rfl := ok_inj ho; exact ⟨_, rfl⟩
    · simp only [hni, ↓reduceIte] at ho
      obtain ⟨⟨r, b⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
      split at ho
      · exact plan_new_ack_owed _ _ _ _ { row with incarnation.resend := r } p ho ha hc hl hs
      · unfold output.Conn.plan_owed at ho
        obtain ⟨o, _, ho⟩ := bind_ok_inv ho
        cases o with
        | some _ =>
          obtain ⟨_, _, ho⟩ := bind_ok_inv ho
          split at ho
          · obtain ⟨o1, ho1, ho⟩ := bind_ok_inv ho
            obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ { row with incarnation.resend := r }
            rw [ho1] at ho'; obtain rfl := ok_inj ho'
            obtain ⟨p', hp'⟩ := hsome ha hc hl hs
            rw [hp'] at ho
            obtain rfl := ok_inj ho; exact ⟨_, rfl⟩
          · obtain rfl := ok_inj ho; exact ⟨_, rfl⟩
        | none => exact plan_new_ack_owed _ _ _ _ { row with incarnation.resend := r } p ho ha hc hl hs
  cases hst : row.incarnation.state with
  | Closed => exact absurd hst h1
  | Listen => exact absurd hst h2
  | SynSent => exact absurd hst h3
  | TimeWait =>
    rw [hst] at hp
    obtain ⟨o, hoa, hp⟩ := bind_ok_inv hp
    obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ row
    rw [hoa] at ho'; obtain rfl := ok_inj ho'
    obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
    rw [hp'] at hp
    simp only [output.segment_or_nothing] at hp
    obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
  | SynReceived =>
    rw [hst] at hp
    unfold output.Conn.plan_syn_received at hp
    by_cases hni : row.incarnation.send.next = row.incarnation.send.iss
    · simp only [hni, ↓reduceIte, lift, bind_ok] at hp
      obtain ⟨o, hoa, hp⟩ := bind_ok_inv hp
      unfold output.Conn.plan_syn at hoa
      simp only [hni, ↓reduceIte] at hoa
      obtain rfl := ok_inj hoa
      simp only [output.segment_or_nothing] at hp
      obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
    · simp only [hni, ↓reduceIte] at hp
      obtain ⟨⟨f, b⟩, _, hp⟩ := bind_ok_inv hp; simp only [uncurry_apply_pair] at hp
      cases b with
      | true =>
        simp only [↓reduceIte] at hp
        by_cases hbl : row.send_buffer.len = 0#usize
        · simp only [hbl, ↓reduceIte, lift, bind_ok] at hp
          obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
        · simp only [hbl, ↓reduceIte] at hp
          obtain ⟨o, hoa, hp⟩ := bind_ok_inv hp
          obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ { row with incarnation.send := { row.incarnation.send with fin := f } }
          rw [hoa] at ho'; obtain rfl := ok_inj ho'
          obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
          rw [hp'] at hp
          simp only [output.segment_or_nothing] at hp
          obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨o, hoa, hp⟩ := bind_ok_inv hp
        obtain ⟨o', ho', hsome⟩ := plan_ack_total _ _ _ _ { row with incarnation.send := { row.incarnation.send with fin := f } }
        rw [hoa] at ho'; obtain rfl := ok_inj ho'
        obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
        rw [hp'] at hp
        simp only [output.segment_or_nothing] at hp
        obtain rfl := ok_inj hp; exact ⟨_, rfl⟩
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    rw [hst] at hp
    exact hopen ⟨h1, h2, h3⟩ hp

/-- Whenever a synchronized or `SYN-RECEIVED` or `TIME-WAIT` row has `ack_owed = true`,
its `planOf` is never `output.Planned.Nothing`. -/
theorem ack_owed_plan_not_nothing {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (p : output.Planned)
    (hp : planOf mem row = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    p ≠ output.Planned.Nothing := by
  obtain ⟨_, rfl⟩ := ack_owed_plan_segment mem row p hp ha h1 h2 h3
  intro h; cases h

/-- A row that plans `Held` owes no ACK, in every state outside Closed, LISTEN and SYN-SENT:
`Held` clears `owes` without leaving an owed ACK behind it. -/
theorem held_plan_ack_not_owed {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn)
    (hp : planOf mem row = ok output.Planned.Held)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    row.incarnation.ack_owed = false := by
  cases ha : row.incarnation.ack_owed
  · rfl
  · obtain ⟨_, h⟩ := ack_owed_plan_segment mem row _ hp ha h1 h2 h3
    cases h

end AckNotNothing

/-! ## `Takes.pull` facts (`progress_step` clauses 1 & 2 and `CleanAt` report draining) -/

section PullFacts

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem pull_report_loop_ne_taken :
    ∀ (fuel : Nat) (t : Rw) (b : Bool) (count at_ : Usize) (t' : Rw) (b' : Bool),
      count.val - at_.val ≤ fuel →
      Tcp.pull_report_loop mem t b count at_ = ok (.Taken, t', b') → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro t b count at_ t' b' hfuel h
    have hge : ¬ (at_ < count) := fun hlt => by have : at_.val < count.val := hlt; omega
    rw [Tcp.pull_report_loop] at h
    simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | succ fuel ih =>
    intro t b count at_ t' b' hfuel h
    rw [Tcp.pull_report_loop] at h
    by_cases hlt : at_.val < count.val
    · have hlt' : at_ < count := hlt
      simp only [hlt', ↓reduceIte] at h
      obtain ⟨⟨o, back⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        exact ih (back none) b count at1 t' b' (by omega) h
      | some row =>
        cases hp : row.reports.pending with
        | true =>
          simp only [hp, ↓reduceIte] at h
          obtain ⟨⟨o1, c⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          cases o1 with
          | none =>
            obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
            have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
            exact ih (back (some c)) b count at1 t' b' (by omega) h
          | some rep =>
            obtain ⟨tr, _, h⟩ := bind_ok_inv h
            cases (Prod.mk.inj (ok_inj h)).1
        | false =>
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
          have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
          exact ih (back (some row)) b count at1 t' b' (by omega) h
    · have hge : ¬ (at_ < count) := hlt
      simp only [hge, ↓reduceIte] at h
      cases (Prod.mk.inj (ok_inj h)).1

/-- `Tcp`'s `Takes.pull` never returns `Pulled.Taken`. -/
theorem pull_ne_taken
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (h : (tcpTakes mem).pull s now = ok (.Taken, s')) : False := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now = ok (.Taken, s') at h
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at h
  split at h
  · unfold Tcp.pull_report_at Tcp.pull_report at h
    rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
    obtain ⟨count, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨p, t', b'⟩, hloop, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hp : p = .Taken := (Prod.mk.inj (ok_inj h)).1
    subst hp
    exact pull_report_loop_ne_taken mem count.val _ _ count 0#usize t' b' (by simp) hloop
  · cases (Prod.mk.inj (ok_inj h)).1

/-- `Tcp`'s `Takes.pull` never decreases `s.clock`. -/
theorem pull_clock_le {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {p}
    (h : (tcpTakes mem).pull s now = ok (p, s')) : s.clock.val ≤ s'.clock.val := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now = ok (p, s') at h
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at h
  split at h
  · unfold Tcp.pull_report_at Tcp.pull_report at h
    rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
    obtain ⟨count, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨p1, t', b'⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hs' : s' = { stepped s now with rows := t', reports_owed := b' } :=
      (Prod.mk.inj (ok_inj h)).2.symm
    rw [hs']
    change s.clock.val ≤ (stepped s now).clock.val
    rw [stepped_clock, effNow_val]
    exact Nat.le_max_right _ _
  · have hs' : s' = s := (Prod.mk.inj (ok_inj h)).2.symm
    rw [hs']

private theorem take_report_some_of_pending {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (c : conn.Conn B E)
    (hp : row.reports.pending = true)
    (hne : rowPendingReports row ≠ [])
    (ht : conn.Conn.take_report iR iM eR eM row = ok (none, c)) : False := by
  unfold conn.Conn.take_report conn.Conn.refresh_has_report at ht
  cases hc : row.reports.close <;> cases hu : row.reports.urgent <;>
    cases hi : row.reports.icmp.active <;> cases hr : row.reports.r1 <;>
    by_cases ha : 0 < row.reports.abandoned.val <;>
    simp [hp, hc, hu, hi, hr, ha, conn.IcmpReport.NONE, rowPendingReports] at hne ht

private theorem pull_report_loop_nothing_no_pending
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (t : Rw) (b : Bool) (count at_ : Usize) (t' : Rw) (b' : Bool),
      count.val - at_.val ≤ fuel →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count t = ok count →
      (∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) →
        row.reports.pending = true → rowPendingReports row ≠ []) →
      Tcp.pull_report_loop mem t b count at_ = ok (.Nothing, t', b') →
      ∀ (j : Usize) (row : conn.Conn Bf Rn), at_.val ≤ j.val → j.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some row) →
        row.reports.pending = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro t b count at_ t' b' hfuel _ _ _ j row h1 h2 _
    omega
  | succ fuel ih =>
    intro t b count at_ t' b' hfuel hcnt hne hloop j row h1 h2 hrow
    rw [Tcp.pull_report_loop] at hloop
    have hlt : at_.val < count.val := by omega
    have hlt' : at_ < count := hlt
    simp only [hlt', ↓reduceIte] at hloop
    obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 t at_
    rw [hmut0, bind_ok] at hloop; simp only [uncurry_apply_pair] at hloop
    have hback_same : ∀ (t1 : Rw),
        (t1 = back0 o0) →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count t1 = ok count ∧
        ∀ k, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t1 k =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row t k := by
      intro t1 ht1
      subst ht1
      cases o0 with
      | none =>
        have hbn : back0 none = t := hRows.2.2.2 t at_ back0 hmut0
        rw [hbn]; exact ⟨hcnt, fun _ => rfl⟩
      | some r0 =>
        obtain ⟨hc1, hr1⟩ := hRows.2.1 t at_ r0 back0 hmut0 r0
        refine ⟨by rw [hc1]; exact hcnt, fun k => ?_⟩
        rw [hr1 k]; split
        · rename_i heq; subst heq; exact hrow0.symm
        · rfl
    cases o0 with
    | none =>
      obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
      have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
      obtain ⟨hc1, hr1⟩ := hback_same (back0 none) rfl
      by_cases hj : j.val = at_.val
      · have hjeq : j = at_ := UScalar.eq_of_val_eq hj
        subst hjeq; rw [hrow0] at hrow; cases ok_inj hrow
      · exact ih (back0 none) b count at1 t' b' (by omega) hc1
          (fun k r hk1 hk2 hrk => hne k r (by omega) hk2 (by rw [← hr1 k]; exact hrk))
          hloop j row (by omega) h2 (by rw [hr1 j]; exact hrow)
    | some r0 =>
      cases hp0 : r0.reports.pending with
      | true =>
        simp only [hp0, ↓reduceIte] at hloop
        obtain ⟨⟨o1, c⟩, htake, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
        cases o1 with
        | none =>
          exact False.elim (take_report_some_of_pending _ _ _ _ r0 c hp0
            (hne at_ r0 (le_refl _) hlt hrow0 hp0) htake)
        | some rep =>
          obtain ⟨tr, _, hloop⟩ := bind_ok_inv hloop
          cases (Prod.mk.inj (ok_inj hloop)).1
      | false =>
        simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hloop
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hc1, hr1⟩ := hback_same (back0 (some r0)) rfl
        by_cases hj : j.val = at_.val
        · have hjeq : j = at_ := UScalar.eq_of_val_eq hj
          subst hjeq; rw [hrow0] at hrow
          have := Option.some.inj (ok_inj hrow)
          subst this; exact hp0
        · exact ih (back0 (some r0)) b count at1 t' b' (by omega) hc1
            (fun k r hk1 hk2 hrk => hne k r (by omega) hk2 (by rw [← hr1 k]; exact hrk))
            hloop j row (by omega) h2 (by rw [hr1 j]; exact hrow)

/-- If `Takes.pull s now = ok (.Nothing, s')` under `HostQueueInv`, then every slot
in `s` has `row.reports.pending = false`. -/
theorem pull_nothing_no_pending {laws : TcpStorageLaws mem} {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {now : U64}
    (hQ : HostQueueInv mem laws s l)
    (hpull : (tcpTakes mem).pull s now = ok (.Nothing, s')) :
    ∀ i row, SlotSome mem s i row → row.reports.pending = false := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now = ok (.Nothing, s') at hpull
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at hpull
  cases hro : s.reports_owed with
  | false =>
    exact hQ.reports_owed_sound hro
  | true =>
    simp only [hro, ↓reduceIte] at hpull
    unfold Tcp.pull_report_at Tcp.pull_report at hpull
    rw [step_clock_eq, bind_ok] at hpull
    simp only [uncurry_apply_pair] at hpull
    have hrs : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    rw [hrs] at hpull
    obtain ⟨count, hcnt, hpull⟩ := bind_ok_inv hpull
    obtain ⟨⟨p1, t', b'⟩, hloop, hpull⟩ := bind_ok_inv hpull
    simp only [uncurry_apply_pair] at hpull
    have hp1 : p1 = .Nothing := (Prod.mk.inj (ok_inj hpull)).1
    subst hp1
    obtain ⟨prs, _, _, hpend, _⟩ := hQ.pending_reports_match
    intro i row hslot
    obtain ⟨n, hn, hilt, hrow⟩ := hslot
    rw [hcnt] at hn; obtain rfl := ok_inj hn
    exact pull_report_loop_nothing_no_pending mem laws.rows count.val s.rows
      (stepped s now).reports_owed count 0#usize t' b' (by simp) hcnt
      (fun j r _ hjlt hrj hpendj => (hpend j r ⟨count, hcnt, hjlt, hrj⟩).mp hpendj)
      hloop i row (Nat.zero_le _) hilt hrow

end PullFacts

/-- When `row` is in an open state (`Established`..`LastAck`) and `unsent > 0`,
`output.Conn.plan` NEVER returns `Planned.Nothing` (it returns `Segment` or `Held`). -/
theorem plan_ne_nothing_of_unsent_pos {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (u : U64)
    (hst : row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 ∨
      row.incarnation.state = .CloseWait ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck)
    (hu : conn.Conn.unsent iR iM eR eM row = ok u) (hu_pos : 0 < u.val)
    (hplan : output.Conn.plan iR iM eR eM row = ok output.Planned.Nothing) :
    False := by
  have hu_ne : u ≠ 0#u64 := by intro h0; rw [h0] at hu_pos; exact Nat.lt_irrefl 0 hu_pos
  have hu_gt : u > 0#u64 := hu_pos
  have hnew_ne : ∀ (c1 : conn.Conn B E),
      conn.Conn.unsent iR iM eR eM c1 = ok u →
      output.Conn.plan_new iR iM eR eM c1 = ok output.Planned.Nothing → False := by
    intro c1 hu1 h
    have text_ne : ∀ (c2 : conn.Conn B E) (text : U64),
        output.Conn.plan_new_text iR iM eR eM c2 u text = ok output.Planned.Nothing → False := by
      intro c2 text h
      unfold output.Conn.plan_new_text at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          cases ok_inj h
        · cases ok_inj h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h <;> simp only [lift, bind_ok] at h <;> cases ok_inj h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
          · obtain ⟨o, _, h⟩ := bind_ok_inv h
            cases o with
            | some _ => cases ok_inj h
            | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
    have tx_ne : ∀ (c2 : conn.Conn B E) (counted : Bool),
        output.Conn.plan_new_tx iR iM eR eM c2 u counted = ok output.Planned.Nothing → False := by
      intro c2 counted h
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
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; simp only [lift, bind_ok] at h
            split at h <;> cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · simp only [lift, bind_ok] at h; cases ok_inj h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h
              split at h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
                simp only [lift, bind_ok] at h; split at h <;> cases ok_inj h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h
                split at h
                · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
                · obtain ⟨o, _, h⟩ := bind_ok_inv h
                  cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · simp only [lift, bind_ok] at h; cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
              simp only [lift, bind_ok] at h; split at h <;> cases ok_inj h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h
              split at h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
              · obtain ⟨o, _, h⟩ := bind_ok_inv h
                cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
      · obtain ⟨m, _, h⟩ := bind_ok_inv h
        obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨r, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨hold, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨⟨s, r1, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h <;> (try simp only [lift, bind_ok] at h) <;> cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
              simp only [lift, bind_ok] at h; split at h <;> cases ok_inj h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h
              split at h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
              · obtain ⟨o, _, h⟩ := bind_ok_inv h
                cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
            simp only [lift, bind_ok] at h; split at h <;> cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
            · obtain ⟨o, _, h⟩ := bind_ok_inv h
              cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
    have cold_ne : output.Conn.plan_new_cold iR iM eR eM c1 u = ok output.Planned.Nothing → False := by
      intro h
      unfold output.Conn.plan_new_cold at h
      obtain ⟨limited, -, h⟩ := bind_ok_inv h
      cases limited with
      | some _ => cases ok_inj h
      | none =>
        simp only [lift, bind_ok] at h
        split at h
        · unfold output.Conn.plan_new_initial at h
          simp only [lift, bind_ok] at h
          split at h
          · exact tx_ne c1 true h
          · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            exact text_ne { c1 with incarnation.agreed := a } text h
        · exact tx_ne c1 false h
    unfold output.Conn.plan_new at h
    rw [hu1, bind_ok] at h
    simp only [hu_ne, ↓reduceIte, lift, bind_ok] at h
    split at h
    · exact cold_ne h
    · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      exact text_ne { c1 with incarnation.agreed := a } text h
  have hopen : output.Conn.plan_open iR iM eR eM row = ok output.Planned.Nothing := by
    unfold output.Conn.plan at hplan
    rcases hst with h | h | h | h | h | h <;> rw [h] at hplan <;> exact hplan
  unfold output.Conn.plan_open at hopen
  split at hopen
  · rename_i hni
    simp only [lift, bind_ok] at hopen
    obtain ⟨o, ho, hopen⟩ := bind_ok_inv hopen
    unfold output.Conn.plan_syn at ho
    split at ho
    · obtain rfl := ok_inj ho; unfold output.segment_or_nothing at hopen; cases ok_inj hopen
    · rename_i hne; exact absurd hni hne
  · obtain ⟨⟨r, _⟩, _, hopen⟩ := bind_ok_inv hopen; simp only [uncurry_apply_pair] at hopen
    split at hopen
    · exact hnew_ne { row with incarnation.resend := r } hu hopen
    · unfold output.Conn.plan_owed at hopen
      obtain ⟨o, _, hopen⟩ := bind_ok_inv hopen
      cases o with
      | none => exact hnew_ne { row with incarnation.resend := r } hu hopen
      | some _ =>
        obtain ⟨_, _, hopen⟩ := bind_ok_inv hopen
        split at hopen
        · obtain ⟨ack, _, hopen⟩ := bind_ok_inv hopen
          cases ack <;> cases ok_inj hopen
        · cases ok_inj hopen

#print axioms planOf_total
#print axioms ack_owed_plan_segment
#print axioms plan_ne_nothing_of_unsent_pos

end TcpLayerTopTimersPlan

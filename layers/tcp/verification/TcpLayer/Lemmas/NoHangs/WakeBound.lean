import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.Timers.Wake.PlanClosed
import TcpLayer.Lemmas.Timers.Wake.Step.RecoverableOfRelDueAtSync
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestNearMax

/-! # The wake of a quiet host is never before a bound `B`

`wake_bound`: a host `t` whose rows owe nothing (or, CLOSED, owe only an
abort reset waiting on a full owed ring behind the deferred head reply),
whose rows not deferred have their deadline after `B`, and which, with anything deferred, was deferred at its clock `B`
and whose rows' user timeouts lie after its clock,
has the wake `FAR`, `FAR - 1` or a time after `B` (`Tcp::earliest`,
`earliest_deferred`, `earliest_near_max`).

`near_max_far`: `earliest_near_max` answers `FAR - 1` or `FAR`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerHostWalks (walk dwalk)
open TcpLayerTopTimersWake (Hot planOf MinIn walkEnd earliest_loop_spec near_max_loop_spec)
open TcpLayerTopTimersChosen (earliest_spec)
open TcpLayerTopTimersWakeStep (isDefRow HotD dwalkEnd earliest_deferred_loop_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `earliest_near_max` answers `FAR - 1` or `FAR`. -/
theorem near_max_far
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok count)
    {w : U64} (hw : Tcp.earliest_near_max mem t = ok w) :
    w.val = seq.FAR.val ∨ w.val = seq.FAR.val - 1 := by
  simp only [TcpEffect.Tcp.earliest_near_max_eq] at hw
  rw [hcnt, bind_ok] at hw
  obtain ⟨w1, hw1, h1, h2⟩ := near_max_loop_spec mem hRows t.rows count.val count 0#usize (by simp)
  rw [hw1] at hw
  obtain rfl := ok_inj hw
  by_cases hex : ∃ (j : Usize) (row : conn.Conn Bf Rn), (0#usize).val ≤ j.val ∧ j.val < count.val ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows j = ok (some row) ∧
      TcpLayerTopTimersWake.NearWork row
  · exact Or.inr (h1 hex)
  · exact Or.inl (by rw [h2 hex])

/-- How the walk ends: `FAR`, `FAR - 1`, or the least deadline `m`. -/
theorem walkEnd_far
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok count)
    {m w : U64} (hw : walkEnd mem t m = ok w) :
    w.val = seq.FAR.val ∨ w.val = seq.FAR.val - 1 ∨ w = m := by
  unfold walkEnd at hw
  split at hw
  · exact (near_max_far mem hRows t count hcnt hw).elim Or.inl (fun h => Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (ok_inj hw).symm)

/-- **The wake of a quiet host is never before `B`.** -/
theorem wake_bound
    {laws : TcpStorageLaws mem}
    (t : Tcp M Bf Rn Rw Ow) (count : Usize) (B : Nat)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok count)
    (hB : B < seq.FAR.val)
    (howed : t.owed_len = 0#usize ∨
      (0 < t.owed_len.val ∧ (t.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8))
    (hdef : t.deferred_mask ≠ 0#u8 → t.clock.val = B ∧ t.deferred_at = t.clock)
    (hplan : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p)
    (hquiet : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows j = ok (some row) →
      ¬ isDefRow ((t.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row →
      (row.owes = false ∨
        (row.incarnation.state = .Closed ∧ (t.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          ∃ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref t.owed = ok sl ∧
            sl.length ≤ t.owed_len.val)) ∧
      B < row.incarnation.timers.wake.val)
    (hcalm : t.deferred_mask ≠ 0#u8 → ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows j = ok (some row) →
      t.clock.val < row.incarnation.user_timeout_at.val)
    {w : U64} (hw : Tcp.earliest mem t = ok w) :
    w.val = seq.FAR.val ∨ w.val = seq.FAR.val - 1 ∨ B < w.val := by
  have hfarv := seq.FAR_val
  have hwle : w.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
  by_cases hdm : t.deferred_mask = 0#u8
  · -- Nothing deferred: the walk over the rows.
    have howed0 : t.owed_len = 0#usize := howed.resolve_right (fun ⟨_, hm⟩ => hm (by
      rw [hdm]; rewrite [DEFERRED_OWED_eq]; decide))
    have hnd : ∀ row : conn.Conn Bf Rn, ¬ isDefRow ((t.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := by
      intro row hc
      have h0 : (0#u8 &&& DEFERRED_ROWS) = 0#u8 := by
        apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; rewrite [DEFERRED_ROWS_eq]; decide
      have := hc.1
      rw [hdm, h0] at this
      exact absurd this (by decide)
    have hcalm : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows j = ok (some row) →
        row.owes = false ∧ B < row.incarnation.timers.wake.val := by
      intro j row hj hr
      obtain ⟨how, hwk⟩ := hquiet j row hj hr (hnd row)
      refine ⟨?_, hwk⟩
      rcases how with h | ⟨_, hm, _⟩
      · exact h
      · exact absurd (by rw [hdm]; rewrite [DEFERRED_OWED_eq]; decide) hm
    rw [earliest_spec mem t count howed0 hdm hcnt] at hw
    rcases earliest_loop_spec mem laws.rows t count.val count 0#usize seq.FAR (by simp)
        (fun j row _ hj hr _ => hplan j row hj hr) with
      ⟨hhot, _⟩ | ⟨_, m, hmin, hend⟩
    · exfalso
      obtain ⟨j, row, p, _, hj, hr, _, hhot'⟩ := hhot
      have := hhot'.1
      rw [(hcalm j row hj hr).1] at this
      cases this
    · rw [hend] at hw
      rcases walkEnd_far mem laws.rows t count hcnt hw with h | h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases hmin.2.2 with hfar | ⟨j0, row0, _, hj0, hrow0, hw0⟩
        · exact Or.inl (by rw [hfar])
        · rw [hw0]
          exact Or.inr (Or.inr (hcalm j0 row0 hj0 hrow0).2)
  · -- Something deferred: `earliest_deferred`, at the clock it was deferred at.
    have hdm_b : (t.deferred_mask != 0#u8) = true := bne_iff_ne.mpr hdm
    simp only [TcpEffect.Tcp.earliest_eq] at hw
    have how_f : ((t.owed_len > 0#usize) && ((t.deferred_mask &&& DEFERRED_OWED) = 0#u8)) = false := by
      rcases howed with h0 | ⟨_, hm⟩
      · simp [h0]
      · simp [hm]
    simp only [lift, bind_ok, how_f, Bool.false_eq_true, ↓reduceIte, hdm_b] at hw
    obtain ⟨hclkB, hda⟩ := hdef hdm
    simp only [TcpEffect.Tcp.earliest_deferred_eq] at hw
    have hclk_ne_f : (t.clock != t.deferred_at) = false := by
      rw [hda]; exact bne_self_eq_false _
    simp only [hclk_ne_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hw
    obtain ⟨far1, hfar1, hfar1v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64)
      (by rw [seq.FAR_val]; decide))
    have hfar1v' : far1.val = seq.FAR.val - 1 := by simp at hfar1v; exact hfar1v.1
    rw [hfar1, bind_ok] at hw
    obtain ⟨floor, hfloor, hw⟩ := bind_ok_inv hw
    have hfl : floor.val = min (t.deferred_at.val + 1) far1.val := by
      by_cases hlt : t.deferred_at.val < far1.val
      · have hlt' : t.deferred_at < far1 := hlt
        simp only [hlt', ↓reduceIte] at hfloor
        have := add_ok t.deferred_at 1#u64 floor hfloor
        omega
      · have hlt' : ¬ (t.deferred_at < far1) := hlt
        simp only [hlt', ↓reduceIte] at hfloor
        obtain rfl := ok_inj hfloor
        omega
    have hda_v : t.deferred_at.val = B := by rw [hda]; exact hclkB
    rw [(owedLaw laws).as_ref t.owed, bind_ok, hcnt, bind_ok] at hw
    have hloop := earliest_deferred_loop_spec mem laws.rows t far1
      ((t.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor
      (decide (t.owed_len < Slice.len ((owedLaw laws).view t.owed))) count.val count 0#usize seq.FAR
      (by simp) (fun j row _ hj hr => hplan j row hj hr)
    rcases hloop with ⟨hhot, _⟩ | ⟨_, m0, _, hm_fl, hend⟩
    · exfalso
      obtain ⟨j, row, _, hj, hr, ⟨hnd, p, hp, hhot'⟩ | ⟨_, late⟩⟩ := hhot
      swap
      · exact absurd late (Nat.not_le.mpr (hcalm hdm j row hj hr))
      rcases (hquiet j row hj hr hnd).1 with hn | ⟨hcl, _, sl, hsl, hle⟩
      · have := hhot'.1
        rw [hn] at this
        cases this
      · have hpn : p = output.Planned.Nothing := by
          have hpc := TcpLayerTopTimersWake.planOf_closed mem hcl
          rw [hp] at hpc; exact ok_inj hpc
        rcases hhot'.2 with ⟨_, hfree⟩ | hne
        · have hlt : t.owed_len < Slice.len ((owedLaw laws).view t.owed) := of_decide_eq_true hfree
          have hview := (owedLaw laws).as_ref t.owed
          rw [hsl] at hview
          obtain rfl := ok_inj hview
          have hlt' : t.owed_len.val < (Slice.len ((owedLaw laws).view t.owed)).val := hlt
          rw [Slice.len_val] at hlt'
          omega
        · exact hne hpn
    · change dwalk mem t far1 ((t.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor
        (decide (t.owed_len < Slice.len ((owedLaw laws).view t.owed))) count seq.FAR 0#usize = ok w at hw
      rw [hend] at hw
      have hm0 : floor.val ≤ m0.val :=
        hm_fl (by omega) (by omega) (fun j row _ hj hr hnd => by
          have := (hquiet j row hj hr hnd).2
          omega)
      have hm0le : m0.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
      unfold dwalkEnd at hw
      split at hw
      · obtain rfl := ok_inj hw
        exact Or.inr (Or.inl hfar1v')
      · rcases walkEnd_far mem laws.rows t count hcnt hw with h | h | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · by_cases hlt : B + 1 ≤ far1.val
          · exact Or.inr (Or.inr (by omega))
          · by_cases hfar : w.val = seq.FAR.val
            · exact Or.inl hfar
            · exact Or.inr (Or.inl (by omega))

#print axioms near_max_far
#print axioms walkEnd_far
#print axioms wake_bound

end TcpLayerNoHangs

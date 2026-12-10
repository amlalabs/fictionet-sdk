import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Effect.Tcp.Constants

/-! # A refused reset lowers `nhSilent`

`unsent_reset_silent_lt`: `unsent` on a chosen reset (`Tcp::unsent_chosen`,
`layers/tcp/src/lib.rs`) takes it off the owed ring (`take_owed`): `owed_len`
falls by one, the head's deferral mark clears, and the rows, the time the
moves run at and the rows' deferral marks stay (with no mark left, no row
is marked deferred: `deferred_rows_sync`). So `2 * owed_len` falls by 2 and
the head's bit rises by at most 1. Also `effAt_eq` and `sumRows_congr_fun`,
which the row case reads. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv sub_ok)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type}

/-- The time the moves run at is the clock `step_clock` answers. -/
theorem effAt_eq (now : U64) (s : Tcp M Bf Rn Rw Ow) : effAt now s = (effNow s now).val := by
  unfold effAt
  rw [effNow_val]
  unfold Machines.callTime
  have hf := seq.FAR_val
  have hm : U64.max = 18446744073709551615 := U64.max_eq
  have hb := now.hBounds
  split <;> omega

variable (mem : memory.Memory M Bf Rn Rw Ow)

/-- Two functions that agree on every row of a table have the same sum over it. -/
theorem sumRows_congr_fun (t : Rw) (f g : conn.Conn Bf Rn → Nat)
    (agree : ∀ (u : Usize) (r : conn.Conn Bf Rn), u.val < rowsCount mem t →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t u = ok (some r) → f r = g r) :
    sumRows mem t f = sumRows mem t g := by
  unfold sumRows
  apply list_range_sum_congr
  intro k hk
  unfold rowVal
  by_cases hx : ∃ (u : Usize) (r : conn.Conn Bf Rn), u.val = k ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t u = ok (some r)
  · simp only [hx, ↓reduceDIte]
    have sp := Classical.choose_spec (Classical.choose_spec hx)
    exact agree _ _ (by rw [sp.1]; exact hk) sp.2
  · simp only [hx, ↓reduceDIte]

/-- What `unsent_chosen` does on a chosen reset. -/
theorem unsent_chosen_reset_fields (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hp : s.prepared = Prepared.Reset) (h : Tcp.unsent_chosen mem s now = ok s') :
    s'.rows = s.rows ∧ s'.clock = effNow s now ∧ s'.owed_len.val + 1 = s.owed_len.val ∧
    s'.deferred_mask = (s.deferred_mask &&& ~~~DEFERRED_OWED) ∧
    (s'.deferred_mask ≠ 0#u8 → s'.deferred_at = s.deferred_at) := by
  simp only [TcpEffect.Tcp.unsent_chosen_eq] at h
  rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
  have hp' : (stepped s now).prepared = Prepared.Reset := by unfold stepped; split <;> exact hp
  simp only [hp'] at h
  obtain ⟨⟨owed, s2⟩, htake, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain rfl := ok_inj h
  have stRows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
  have stOwed : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
  have stMask : (stepped s now).deferred_mask = s.deferred_mask := by unfold stepped; split <;> rfl
  have stAt : (stepped s now).deferred_at = s.deferred_at := by unfold stepped; split <;> rfl
  have stClock : (stepped s now).clock = effNow s now := stepped_clock s now
  simp only [TcpEffect.Tcp.take_owed_eq] at htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨_, _, htake⟩ := bind_ok_inv htake
  obtain ⟨i2, hi2, htake⟩ := bind_ok_inv htake
  have hsub := sub_ok _ _ _ hi2
  have one : (1#usize : Usize).val = 1 := rfl
  simp only [lift, bind_ok] at htake
  split at htake
  · rename_i hz
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj htake)
    refine ⟨stRows, stClock, ?_, by rw [stMask], fun hne => ?_⟩
    · change i2.val + 1 = s.owed_len.val; rw [← stOwed]; omega
    · exfalso; apply hne; change ((stepped s now).deferred_mask &&& ~~~DEFERRED_OWED) = 0#u8; exact hz
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj htake)
    refine ⟨stRows, stClock, ?_, by rw [stMask], fun _ => stAt⟩
    change i2.val + 1 = s.owed_len.val; rw [← stOwed]; omega

private theorem clr_rows (m : U8) :
    ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS) = (m &&& DEFERRED_ROWS) := by
  apply UScalar.eq_of_val_eq
  have h1 : (~~~DEFERRED_OWED.bv) &&& DEFERRED_ROWS.bv = DEFERRED_ROWS.bv := by
    rewrite [DEFERRED_OWED_eq, DEFERRED_ROWS_eq]; decide
  have hbv : ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_ROWS).bv = (m &&& DEFERRED_ROWS).bv := by
    rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, h1]
  exact congrArg BitVec.toNat hbv

private theorem clr_owed (m : U8) : ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have hbv : ((m &&& ~~~DEFERRED_OWED) &&& DEFERRED_OWED).bv = 0#8 := by
    rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc, BitVec.not_and_self]
    simp
  exact congrArg BitVec.toNat hbv

variable {cookieKey : Option TcpCookieKey} {mem}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem unsent_reset_silent_lt {s₁ s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    (rel : TcpTopInvPlus mem laws config key cookieKey s₁ l h)
    (hp : s₁.prepared = Prepared.Reset)
    (hmove : Tcp.unsent_chosen mem s₁ now = ok s') :
    nhSilent mem now s' < nhSilent mem now s₁ := by
  classical
  obtain ⟨hrows, hclk, howed, hmask, hat⟩ := unsent_chosen_reset_fields mem s₁ s' now hp hmove
  have he : effAt now s' = effAt now s₁ := by
    rw [effAt_eq, effAt_eq, effNow_val, effNow_val, hclk, effNow_val]
    omega
  obtain ⟨_, _, rows, _, _⟩ := rel.toRel.witness
  obtain ⟨n, hcnt, _⟩ := rows.count_ok
  have hsum : sumRows mem s'.rows (rowSilent (effAt now s') (marksAt (effAt now s') s')) =
      sumRows mem s₁.rows (rowSilent (effAt now s₁) (marksAt (effAt now s₁) s₁)) := by
    rw [hrows, he]
    apply sumRows_congr_fun
    intro u r hu hr
    rw [rowsCount_of_eq mem _ n hcnt] at hu
    by_cases hm : s'.deferred_mask = 0#u8
    · have nobit : (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
        by_contra hb
        have slot : SlotSome mem s₁ u r := ⟨n, hcnt, hu, hr⟩
        by_cases hcl : r.incarnation.state = .Closed
        · exact hb ((rows.slot_wf u r slot).closed hcl).2.2
        · have sync := rel.host_queue.deferred_rows_sync ⟨u, r, slot, hcl, hb⟩
          apply sync
          rw [← clr_rows, ← hmask, hm]; rewrite [DEFERRED_ROWS_eq]; decide
      have c1 : ∀ m, coldAt m r = false := by
        intro m; unfold coldAt; simp [nobit]
      unfold rowSilent
      rw [c1, c1]
    · rw [show marksAt (effAt now s₁) s' = marksAt (effAt now s₁) s₁ by
        unfold marksAt; rw [hat hm]]
  have hsum' := hsum
  unfold nhSilent
  rw [hsum]
  have hd : ¬ owedDeferredAt (effAt now s') s' := by
    rintro ⟨_, hbit⟩
    apply hbit
    rw [hmask]
    have h0 := congrArg UScalar.val (clr_owed s₁.deferred_mask)
    rw [UScalar.val_and] at h0
    simpa using h0
  have h1 : (if 0 < s'.owed_len.val ∧ ¬ owedDeferredAt (effAt now s') s' then 1 else 0) ≤ 1 := by
    split <;> omega
  omega

end TcpLayerNoHangs

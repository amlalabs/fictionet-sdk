import TcpLayer.Lemmas.NoHangs.WakeBound
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # A due host whose clock is behind its wake moves the clock

`due_prepare_clock`: a host whose wake `w` has come at `now` (before
`U64.max / 2`) but is after its clock, polled at `now` with no output,
moves its clock to `now` at least. The wake is not `0` (it is after the
clock), so no reply is owed undeferred and no row is hot; with something
deferred `choose_len` steps the clock to `max clock now`; else the wake is
a row's deadline below `FAR` (`FAR - 1` and `FAR` are after `now`), at or
before `max clock now`, and `choose_len` steps the clock past it
(`choose_len_facts`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersWake (earliest_loop_spec)
open TcpLayerTopTimersChosen (earliest_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **A due host whose clock is behind its wake moves the clock to `now`.** -/
theorem due_prepare_clock {now : U64} {s s₁ : Tcp M Bf Rn Rw Ow} {w : U64}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (ew : (tcpTakes mem).LayerInst.wake s = ok w) (le : w.val ≤ now.val)
    (behind : s.clock.val < w.val)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s₁)) :
    now.val ≤ s₁.clock.val := by
  have hfarv := seq.FAR_val
  have hmaxv : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have hct : callTime now = now.val :=
    TcpLayerStepClock.callTime_of_lt (by rw [seq.FAR_val]; omega)
  obtain ⟨_, _, hRowsP, _, _⟩ := rel.witness
  obtain ⟨count, hcnt, _⟩ := hRowsP.1.count_ok
  have hfar := rel.clock_inv.clock_lt_far
  have hcl := prepare_none_inv mem laws.rows s s₁ now count hcnt hfar hprep
  obtain ⟨_, _, _, hnone⟩ := choose_len_facts mem laws.rows s s₁ now none count hcnt hfar hcl
  obtain ⟨_, _, _, hdefS, hhit⟩ := hnone rfl
  rw [hct] at hdefS hhit
  change Tcp.earliest mem s = ok w at ew
  by_cases hdm : s.deferred_mask = 0#u8
  · by_cases howed : s.owed_len = 0#usize
    · rw [earliest_spec mem s count howed hdm hcnt] at ew
      rcases earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp)
          (fun j row _ hj hr _ =>
            TcpLayerTopTimersPlan.planOf_total mem laws config key hRowsP.1 ⟨count, hcnt, hj, hr⟩) with
        ⟨_, h0⟩ | ⟨_, m, hmin, hend⟩
      · rw [h0] at ew
        obtain rfl := TcpLayerScoreboard.ok_inj ew
        exact absurd behind (by simp)
      · rw [hend] at ew
        rcases walkEnd_far mem laws.rows s count hcnt ew with h1 | h1 | rfl
        · omega
        · omega
        · rcases hmin.2.2 with hfar' | ⟨j0, row0, _, hj0, hrow0, hw0⟩
          · rw [hfar'] at le; omega
          · have := hhit howed hdm j0 row0 hj0 hrow0 (by rw [← hw0]; omega)
              (by rw [← hw0]; omega)
            omega
    · -- A reply owed and nothing deferred: the wake is `0`, not after the clock.
      exfalso
      have howed_t : ((s.owed_len > 0#usize) && ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8)) = true := by
        have hpos : s.owed_len > 0#usize := by
          have : s.owed_len.val ≠ 0 := fun h0 => howed (UScalar.eq_of_val_eq h0)
          show (0#usize).val < s.owed_len.val
          have h0 : (0#usize).val = 0 := rfl
          omega
        have hz : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
          rw [hdm]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; rewrite [DEFERRED_OWED_eq]; decide
        simp [hpos, hz]
      simp only [TcpEffect.Tcp.earliest_eq, lift, bind_ok, howed_t, ↓reduceIte] at ew
      obtain rfl := TcpLayerScoreboard.ok_inj ew
      exact absurd behind (by simp)
  · have := hdefS hdm
    omega

#print axioms due_prepare_clock

end TcpLayerNoHangs

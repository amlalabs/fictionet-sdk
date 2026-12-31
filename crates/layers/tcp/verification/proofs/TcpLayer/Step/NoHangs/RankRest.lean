import TcpLayer.Lemmas.NoHangs.Rank
import TcpLayer.Lemmas.NoHangs.RestWake
import TcpLayer.Lemmas.NoHangs.DueClock
import TcpLayer.Step.NoHangs.PullNotTaken
import LayerNoHangs

/-! # A due TCP's rest does not raise `nhRank`, and a quiet run ending in a
rest with a later wake lowers it

`rank_rest_le`, `rank_rest_lt`. A rest leaves the wake `FAR`, `FAR - 1` or
after `max clock now` and the clock at most there (`rest_wake_facts`), so the
host it leaves does not count its wake. With the clock moved on
`2 * (FAR - clock)` falls by 2; with it kept the wake that came was on the
clock (`due_prepare_clock`: a host behind its due wake moves its clock to
`now`), so it counted before. A quiet run of TCP is empty: `pull` takes
nothing (`pull_not_taken`) and no rest leaves a wake that has come
(`rest_wake_after`). `rank_rest_lt` does not need the rest's wake to be
after `now`: every rest leaves a wake not counted. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpProtoSpec.HostCalls (TcpHostConfig)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem rank_rest_le {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {w : U64}
    (early : now.val < U64.max / 2)
    (p : ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (ew : (tcpTakes mem).LayerInst.wake s = ok w) (le : w.val ≤ now.val)
    (rest : Rest (tcpTakes mem) now s s') : nhRank mem s' ≤ nhRank mem s := by
  obtain ⟨l, h, rel⟩ := p
  have hfarv := seq.FAR_val
  have hmaxv : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  obtain ⟨hc1, hc2, hw⟩ := rest_wake_facts early rel rest
  have hs' : s'.clock.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
  have hbit' : ¬ ∃ w', (tcpTakes mem).LayerInst.wake s' = ok w' ∧ w'.val ≤ s'.clock.val ∧
      w'.val < seq.FAR.val - 1 := by
    rintro ⟨w', ew', hle', hlt'⟩
    rcases hw w' ew' with e | e | e <;> omega
  unfold nhRank
  rw [ite_eq_right hbit']
  by_cases hkept : s'.clock.val = s.clock.val
  · -- The clock kept: the wake that came was on it, and counted.
    have hon : w.val ≤ s.clock.val := by
      by_contra hb
      obtain ⟨s₁, hprep, hpull⟩ := rest
      have h1 := due_prepare_clock early rel ew le (by omega) hprep
      have h2 := TcpLayerTopTimersPlan.pull_clock_le mem hpull
      omega
    have hbit : ∃ w, (tcpTakes mem).LayerInst.wake s = ok w ∧ w.val ≤ s.clock.val ∧
        w.val < seq.FAR.val - 1 := ⟨w, ew, hon, by omega⟩
    rw [ite_eq_left hbit]
    omega
  · split <;> omega

theorem rank_rest_lt {now : U64} {s s₁ s' : Tcp M Bf Rn Rw Ow} {n : Nat} {w w' : U64}
    (early : now.val < U64.max / 2)
    (p : ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (ew : (tcpTakes mem).LayerInst.wake s = ok w) (le : w.val ≤ now.val)
    (run : Quiet (tcpTakes mem) now s n s₁) (rest : Rest (tcpTakes mem) now s₁ s')
    (ew' : (tcpTakes mem).LayerInst.wake s' = ok w') (_lt : now.val < w'.val) :
    w'.val = U64.max ∨ nhRank mem s' < nhRank mem s := by
  -- The quiet run is empty.
  cases run with
  | taken e _ => exact (pull_not_taken p e).elim
  | rest re ew₁ le₁ ne₁ _ =>
    rcases rest_wake_after early p re ew₁ with e | e
    · exact (ne₁ e).elim
    · omega
  | nil =>
    obtain ⟨l, h, rel⟩ := p
    have hfarv := seq.FAR_val
    have hmaxv : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
    obtain ⟨hc1, hc2, hw⟩ := rest_wake_facts early rel rest
    have hs' : s'.clock.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
    -- The wake the rest leaves is after `now`, so `FAR`, `FAR - 1` or after the clock: not counted.
    have hbit' : ¬ ∃ w'', (tcpTakes mem).LayerInst.wake s' = ok w'' ∧ w''.val ≤ s'.clock.val ∧
        w''.val < seq.FAR.val - 1 := by
      rintro ⟨w'', ew'', hle', hlt'⟩
      rw [ew'] at ew''
      obtain rfl := TcpLayerScoreboard.ok_inj ew''
      rcases hw w' ew' with e | e | e <;> omega
    right
    unfold nhRank
    rw [ite_eq_right hbit']
    by_cases hkept : s'.clock.val = s.clock.val
    · -- The clock kept: the wake that came was on it, and counted.
      have hon : w.val ≤ s.clock.val := by
        by_contra hb
        obtain ⟨s₁, hprep, hpull⟩ := rest
        have h1 := due_prepare_clock early rel ew le (by omega) hprep
        have h2 := TcpLayerTopTimersPlan.pull_clock_le mem hpull
        omega
      have hbit : ∃ w, (tcpTakes mem).LayerInst.wake s = ok w ∧ w.val ≤ s.clock.val ∧
          w.val < seq.FAR.val - 1 := ⟨w, ew, hon, by omega⟩
      rw [ite_eq_left hbit]
      omega
    · split <;> omega

#print axioms rank_rest_le
#print axioms rank_rest_lt

end TcpLayerNoHangs

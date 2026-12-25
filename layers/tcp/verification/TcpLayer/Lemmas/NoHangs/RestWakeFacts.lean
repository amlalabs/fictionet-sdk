import TcpLayer.Lemmas.NoHangs.PullNothing
import TcpLayer.Lemmas.NoHangs.WakeBound
import TcpLayer.Lemmas.Late.UserTimeoutAhead
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import CoreProofs.Lemmas.NoHangs

/-! # The clock and the wake a rest leaves

`rest_wake_facts`: a poll of TCP at `now` (before `U64.max / 2`) that finds
nothing moves the clock to at most `max clock now`, never back, and leaves
the wake `FAR`, `FAR - 1` or after `max clock now`.

After `prepare` answers none every row not deferred owes nothing, or only
an abort reset waiting on a full owed ring behind the deferred head, and
has its deadline after `max clock now` (`prepare_none_quiet`); a deferral
is marked at the clock `max clock now` (`choose_len_facts`); a `pull` that
finds nothing keeps all of it but the clock, which it moves to `now` at
most (`pull_nothing_frame`). So `wake_bound` holds of the host the rest
leaves. Its rows' plans exist: the rest keeps the invariant
(`keepsRest_of_meetsRfc`), and the invariant gives every row a plan
(`planOf_total`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The clock and the wake a rest leaves.** -/
theorem rest_wake_facts {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (early : now.val < U64.max / 2)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (rest : Rest (tcpTakes mem) now s s') :
    s.clock.val ≤ s'.clock.val ∧ s'.clock.val ≤ max s.clock.val now.val ∧
    ∀ w, (tcpTakes mem).LayerInst.wake s' = ok w →
      w.val = seq.FAR.val ∨ w.val = seq.FAR.val - 1 ∨ max s.clock.val now.val < w.val := by
  have hfarv := seq.FAR_val
  have hmaxv : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have hct : callTime now = now.val :=
    TcpLayerStepClock.callTime_of_lt (by rw [seq.FAR_val]; omega)
  obtain ⟨s1, hprep, hpull⟩ := rest
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hfar := rel.clock_inv.clock_lt_far
  have hcl := prepare_none_inv mem laws.rows s s1 now count hcnt hfar hprep
  obtain ⟨hclk1, hcnt1, _, hnone⟩ := choose_len_facts mem laws.rows s s1 now none count hcnt hfar hcl
  obtain ⟨hclk1_le, howed1, hdef1, _, _⟩ := hnone rfl
  rw [hct] at hclk1_le hdef1
  have quiet := TcpLayerTopTimersQuiet.prepare_none_quiet mem now rel.toRel hprep
  -- The rest keeps the invariant, so the rows it leaves have plans.
  have hm := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus (cookieKey := cookieKey) (deviceMtu := deviceMtu)
    mem laws.buf laws.runs laws.rows laws.owed config key
  obtain ⟨_, _, _, hprep', rel1, _⟩ := hm.prepare now rel
  rw [hprep] at hprep'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hprep')
  obtain ⟨l', h', rel'⟩ := keepsRest_of_meetsRfc hm ⟨l, h, rel⟩ ⟨s1, hprep, hpull⟩
  obtain ⟨_, _, hRows', _, _⟩ := rel'.witness
  obtain ⟨hc1, hc2, ho, hol, hdm, hda, hcnt', hrows⟩ :=
    pull_nothing_frame mem laws.rows count hcnt1 hpull
  rw [hct] at hc2
  refine ⟨by omega, by omega, fun w hw => ?_⟩
  change Tcp.earliest mem s' = ok w at hw
  refine wake_bound mem (laws := laws) s' count (max s.clock.val now.val) hcnt' (by omega) ?_ ?_ ?_ ?_ ?_ hw
  · rw [hol, hdm]
    rcases howed1 with h0 | ⟨hpos, hm, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hpos, hm⟩
  · intro hdm'
    rw [hdm] at hdm'
    obtain ⟨hc, hd⟩ := hdef1 hdm'
    refine ⟨by omega, ?_⟩
    rw [hda, hd]
    exact UScalar.eq_of_val_eq (by omega)
  · intro j row hj hr
    exact TcpLayerTopTimersPlan.planOf_total mem laws config key hRows'.1 ⟨count, hcnt', hj, hr⟩
  · intro j row hj hr hnd
    obtain ⟨row0, hr0, hown, hres, hinc⟩ := hrows j row hj hr
    have hnd0 : ¬ TcpLayerTopTimersWakeStep.isDefRow ((s1.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row0 := by
      unfold TcpLayerTopTimersWakeStep.isDefRow at hnd ⊢
      rw [hdm, hinc] at hnd
      exact hnd
    obtain ⟨how, hwk, _⟩ := quiet j row0 ⟨count, hcnt1, hj, hr0⟩ hnd0
    rw [hct] at hwk
    refine ⟨?_, ?_⟩
    · rw [hown, hinc, hdm, ho, hol]
      rcases how with h0 | ⟨_, hcl, _, hm, hfull⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hcl, hm, hfull⟩
    · rw [hinc]
      exact hwk (by omega)
  · intro _ j row hj hr
    obtain ⟨row0, hr0, _, _, hinc⟩ := hrows j row hj hr
    have ahead := TcpLayerLetGo.user_timeout_ahead rel.toRel hprep rel1.toRel ⟨count, hcnt1, hj, hr0⟩
    rw [hct] at ahead
    rw [hinc]
    by_contra late
    have := ahead (by omega)
    omega

#print axioms rest_wake_facts

end TcpLayerNoHangs

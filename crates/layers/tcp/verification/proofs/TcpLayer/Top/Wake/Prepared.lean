import TcpLayer.Lemmas.NoHangs.WakeBound
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Wake.IdleOffer
import TcpLayer.Top.Join.SettleRel
import TcpLayer.Top.Wake.ReachedRow

/-! # A segment TCP would send now is due now

With nothing deferred, the time `wake` answers is not after the time at which `prepare` has a segment, or TCP's own
clock if that is later. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerStepClock TcpLayerNoHangs

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- When `prepare` at `now` has a segment and nothing is deferred, TCP is due by then. The relation may be of the host
with another device MTU: neither call depends on it for this. -/
theorem prepared_is_due {s s1 : Tcp M Bf Rn Rw Ow} {log : List TcpLayerTopJoin.TcpSettleEv}
    {h : List TcpLayerTopJoin.LayerEvSettle} {now w : U64} {unit}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with device_mtu := deviceMtu } log h)
    (free : s.deferred_mask = 0#u8)
    (ready : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (some unit, s1))
    (wake : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok w) :
    w.val ≤ max s.clock.val now.val := by
  obtain ⟨-, _, rel, -⟩ := rel
  have low := callTime_le now
  by_contra late
  have far : s.clock.val < seq.FAR.val := rel.clock_inv.clock_lt_far
  have below := callTime_lt_far now
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.1.count_ok
  change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count at counted
  change Tcp.earliest mem s = ok w at wake
  have none_ : s.owed_len = 0#usize := by
    by_contra some_
    have waits : TcpEffect.chosenOwed s < s.owed_len := by
      by_contra none_
      exact some_ (TcpEffect.owed_none_of_free free (Nat.not_lt.mp none_))
    rw [TcpEffect.Tcp.earliest_eq, ite_eq_left waits] at wake
    cases Library.ok_inj wake
    exact late (Nat.zero_le _)
  have plans : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      ∃ p, TcpLayerTopTimersWake.planOf mem row = ok p := fun j row inside read =>
    TcpLayerTopTimersPlan.planOf_total mem laws _ key rows.1 ⟨count, counted, inside, read⟩
  rw [TcpLayerTopTimersChosen.earliest_spec mem s count none_ free counted] at wake
  rcases TcpLayerTopTimersWake.earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp)
      (fun j row _ inside read _ => plans j row inside read) with ⟨-, zero⟩ | ⟨cold, m, least, done⟩
  · rw [zero] at wake
    cases Library.ok_inj wake
    exact late (Nat.zero_le _)
  rw [done] at wake
  have beyond : max s.clock.val (callTime now) < m.val := by
    rcases walkEnd_far mem laws.rows s count counted wake with isFar | nearFar | rfl
    · unfold TcpLayerTopTimersWake.walkEnd at wake
      split at wake
      · rename_i both
        rw [both.1]; omega
      · cases Library.ok_inj wake
        omega
    · unfold TcpLayerTopTimersWake.walkEnd at wake
      split at wake
      · rename_i both
        rw [both.1]; omega
      · cases Library.ok_inj wake
        omega
    · omega
  have idle : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      IdleRow mem (max s.clock.val (callTime now)) row := fun j row inside read =>
    { cold := fun p planned hot => cold ⟨j, row, p, Nat.zero_le _, inside, read, planned, hot⟩
      plan := fun _ => plans j row inside read
      later := lt_of_lt_of_le beyond (least.2.1 j row (Nat.zero_le _) inside read)
      sound := TcpTop.row_sound rel.toRel ⟨count, counted, inside, read⟩ }
  have chosen := ((TcpEffect.Tcp.prepare_effect mem s now _ _).1 ready).offered
  rw [TcpEffect.Tcp.choose_len_eq, clock_at_eq, Std.bind_ok] at chosen
  have quiet : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by simp [none_, free]
  simp only [quiet, Bool.false_eq_true, ↓reduceIte, counted, Std.bind_ok] at chosen
  split at chosen
  · rename_i some_
    obtain ⟨start, starts, chosen⟩ := Library.bind_ok_inv chosen
    have some_ : 0 < count.val := some_
    have inside : start.val < count.val := by
      split at starts
      · rename_i less
        rw [← Library.ok_inj starts]
        exact less
      · rw [← Library.ok_inj starts]
        exact some_
    rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 mem s now count start start inside inside] at chosen
    cases choose_len_loop0_idle mem laws now count start _ inside _ s _ start _ inside (Nat.le_refl _) (Nat.le_refl _)
      (fun j row below _ read => idle j row below read) chosen
  · cases (Library.ok_pair_inj chosen).1

#print axioms prepared_is_due

end TcpLayerTop

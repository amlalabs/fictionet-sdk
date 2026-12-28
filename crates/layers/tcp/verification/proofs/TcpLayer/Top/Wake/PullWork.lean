import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.NoHangs.Deferred.WorkLe
import TcpLayer.Lemmas.NoHangs.RowSums
import TcpLayer.Lemmas.Timers.Burst.SteppedRetryBurstLe

/-! # Pulling a report leaves TCP no more to send

A pull steps the clock forward and writes only the reports of the rows, which no count of the egress work reads. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerNoHangs TcpLayerTopClosePull TcpLayerStepClock

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s next : Tcp M Bf Rn Rw Ow}

/-- What a walk over the rows wrote is nothing a function reads that does not read the reports. -/
private theorem skimmed_agrees (laws : TcpStorageLaws mem) {f : conn.Conn Bf Rn → Nat}
    (blind : ∀ r reports, f { r with reports } = f r) {t t' : Rw} {hi : Nat} (walk : Skimmed mem t t' 0 hi)
    (u : Usize) :
    ∃ o o', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t u = ok o ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' u = ok o' ∧ o.map f = o'.map f := by
  by_cases inside : u.val < hi
  · obtain ⟨o, prior, -, late⟩ := (walk.2 u).1 (Nat.zero_le _) inside
    refine ⟨o, skim o, prior, late, ?_⟩
    cases o with
    | none => rfl
    | some r => simp only [skim]; split_ifs <;> simp only [Option.map_some, blind]
  · obtain ⟨o, _, seen, _⟩ := laws.rows.1 t u
    exact ⟨o, o, seen, ((walk.2 u).2 fun both => inside both.2).trans seen, rfl⟩

/-- Neither does the step of the clock. -/
private theorem _root_.TcpLayerNoHangs.WorkLe.stepped (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) : WorkLe mem (stepped s now) s :=
  .inr ⟨retryBurst_stepped_le mem s now, le_of_eq (by unfold TcpLayerStepClock.stepped; split <;> rfl)⟩

/-- **Pulling a report leaves no more egress work.** -/
theorem pull_work_le (laws : TcpStorageLaws mem) {now : U64} {up : _}
    (run : (tcpTakes mem).pull s now = ok (up, next)) :
    WorkLe mem next s := by
  have spec := takes_pull_spec mem s now
  change (tcpTakes mem).pull s now = _ at spec
  rw [spec] at run
  split at run
  swap
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    unfold quietClock
    split
    · exact .refl mem _
    · rw [← stepped_eq]; exact .stepped mem s now
  change Tcp.pull_report mem (stepped s now) = _ at run
  refine WorkLe.trans mem ?_ (.stepped mem s now)
  generalize stepped s now = mid at run
  obtain ⟨count, counted⟩ : ∃ count,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count mid.rows = ok count := by
    have native := run
    rw [TcpEffect.Tcp.pull_report_eq] at native
    obtain ⟨count, counted, _⟩ := Library.bind_ok_inv native
    exact ⟨count, counted⟩
  obtain ⟨_, table, _, pulled, out⟩ := pull_report_spec mem laws.rows mid count counted
  rw [pulled] at run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  have total : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count table = ok count := by
    rcases out with ⟨-, -, walk⟩ | ⟨_, _, _, _, _, -, -, walk, -, -, -, -, total, -⟩
    · exact walk.1.trans counted
    · exact (total.trans walk.1).trans counted
  have sums (f : conn.Conn Bf Rn → Nat) (blind : ∀ r reports, f { r with reports } = f r) :
      sumRows mem table f = sumRows mem mid.rows f := by
    refine sumRows_congr mem mid.rows table f count counted total fun u _ => ?_
    rcases out with ⟨-, -, walk⟩ | ⟨j, r, _, reports, _, -, -, walk, prior, -, -, -, -, reads, -⟩
    · exact skimmed_agrees laws blind walk u
    · by_cases here : u = j
      · subst here
        exact ⟨some r, some { r with reports }, prior, (reads u).trans (ite_eq_left rfl), by simp [blind]⟩
      · obtain ⟨o, o', seen, late, same⟩ := skimmed_agrees laws blind walk u
        exact ⟨o, o', seen, ((reads u).trans (ite_eq_right here)).trans late, same⟩
  have progress := sums rowSendProgress fun _ _ => rfl
  have resets := sums resetBit fun _ _ => rfl
  have timers := sums (tickingCount mid.clock) fun _ _ => rfl
  have probes := sums probeAnsBit fun _ _ => rfl
  have sizes := sums rowMssBudget fun _ _ => rfl
  have repairs := sums (fun row => TcpLayerFlight.flightRetryWork row.flight) fun _ _ => rfl
  have cold := sums coldOwesBit fun _ _ => rfl
  refine .inr ⟨le_of_eq ?_, le_of_eq ?_⟩
  · simp only [retryBurst, burst, mssBudget, repairBudget, L1, L2, L3, L4, L5, L6, progress, resets, timers, probes,
      sizes, repairs]
  · simp only [tailHead, owedLive, TcpEffect.chosenOwed, coldOwes, L2, resets, cold]

end TcpTop

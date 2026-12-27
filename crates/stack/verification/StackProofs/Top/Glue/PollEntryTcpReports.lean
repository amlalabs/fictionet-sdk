import StackProofs.Top.Glue.PollEntryTcpRows

/-! TCP report delivery may step the clock. Any later tick before the
cached deadline still witnesses a quiet host with no reservation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open Machines.Storage TcpLayerTopClosePull TcpLayerStepClock

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : memory.Memory TM B G C O}
  {s next : Tcp TM B G C O} {now tick : U64}

local notation "ops" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private def beforeWake (mem : memory.Memory TM B G C O) (s : Tcp TM B G C O) (tick : U64) : Prop :=
  s.prepared = .Nothing ∧ s.clock ≤ tick ∧ TcpQuietReason mem s tick

private theorem report {p clock}
    (rows : RowsLawful ops) (live : beforeWake mem s tick)
    (below : clock ≤ tick) (deferred : clockAt tick ≤ s.clock → clock = s.clock)
    (run : Tcp.pull_report mem { s with clock } = ok (p, next)) :
    beforeWake mem next tick := by
  have expanded := run
  unfold Tcp.pull_report at expanded
  obtain ⟨n, size, _⟩ := Library.bind_ok_inv expanded
  obtain ⟨_, _, _, read, changed⟩ := pull_report_spec mem rows { s with clock } n size
  cases (Library.ok_pair_inj (read.symm.trans run)).2
  have kept := ReportRows.of_loop changed
  exact ⟨live.1, below, kept.quiet (host := s) live.2.2 below deferred⟩

private theorem beforeWake.pull {p}
    (rows : RowsLawful ops) (live : beforeWake mem s tick)
    (later : now.val ≤ tick.val) (run : (tcpLayerTakes mem).pull s now = ok (p, next)) :
    beforeWake mem next tick := by
  dsimp only [tcpLayerTakes] at run
  rw [takes_pull_spec] at run
  split at run
  · split at run
    · rename_i advanced
      apply report rows live _ _ run
      · change (clockAt now).val ≤ tick.val
        rw [clockAt_val]
        exact (min_le_left _ _).trans later
      · intro late
        change (clockAt tick).val ≤ s.clock.val at late
        rw [clockAt_val] at late advanced
        unfold Machines.callTime at late advanced
        omega
    · exact report (clock := s.clock) rows live live.2.1 (fun _ => rfl) run
  · cases (Library.ok_pair_inj run).2
    refine ⟨live.1, ?_, ReportRows.quiet (host := s) ⟨rfl, fun _ row at_ => ⟨row, row.reports, at_, rfl⟩⟩ live.2.2 ?_ ?_⟩
    · exact (quietClock_between s now).2.trans (max_le live.2.1 ((Nat.min_le_left _ _).trans later))
    · exact (quietClock_between s now).2.trans (max_le live.2.1 ((Nat.min_le_left _ _).trans later))
    · intro late
      have between := quietClock_between s now
      change (clockAt tick).val ≤ s.clock.val at late
      rw [clockAt_val] at late
      unfold Machines.callTime at late between
      exact UScalar.eq_of_val_eq (by omega)

private theorem beforeWake.drain
    (rows : RowsLawful ops) (live : beforeWake mem s tick)
    (later : now.val ≤ tick.val) (run : TcpPullRun mem now s next) :
    beforeWake mem next tick := by
  induction run with
  | stop read => exact live.pull rows later read
  | step _ read _ ih => exact ih (live.pull rows later read)

theorem tcp_pull_reports_cache {TE : Type}
    (tcp : sockets.TcpMemory TM TE B G C O)
    (rows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {ts out : sockets.tcp.TcpSockets TM TE B G C O} {pulled}
    (live : TcpDueCacheOk tcp ts tick) (later : now.val ≤ tick.val)
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (pulled, out)) :
    TcpDueCacheOk tcp out tick := by
  obtain ⟨trace, _, _, due⟩ := tcp_pull_reports_fields tcp run
  unfold TcpDueCacheOk at *
  rw [due]
  rcases live with expired | ⟨early, quiet⟩
  · exact .inl expired
  · exact .inr ⟨early, beforeWake.drain rows quiet later trace⟩

#print axioms tcp_pull_reports_cache

end StackGlue.Poll

import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollClosingSweepSettle

/-! # Every native read of `TcpSockets.pull_reports`

`TcpPullReportReads` lists the reports in native order, each with the socket
table after it was kept, and ends with the read that found nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- What native TCP hands its user. -/
abbrev TcpNotice :=
  fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError

/-- The reports pulled from `s` to `out`. `one` is the native call that pulled a
report and wrote it to its socket's entry. `last` is the read that answered
`Nothing`. -/
inductive TcpPullReportReads (tcp : sockets.TcpMemory TM TE B G C O) (now : U64) :
    TcpSocks → List (TcpNotice × TcpSocks) → TcpSocks → Prop
  | last {s : TcpSocks} {host : fictionet_layer_tcp.Tcp TM B G C O}
      (read : (tcpLayerTakes tcp.fictionet_layer_tcpmemoryMemoryInst).pull s.host now = ok (.Nothing, host)) :
      TcpPullReportReads tcp now s [] { s with host }
  | step {s mid out : TcpSocks} {notice : TcpNotice} {reads : List (TcpNotice × TcpSocks)}
      (read : (tcpLayerTakes tcp.fictionet_layer_tcpmemoryMemoryInst).pull s.host now = ok (.Up notice, mid.host))
      (one : sockets.tcp.TcpSockets.pull_one tcp s now = ok (true, mid))
      (rest : TcpPullReportReads tcp now mid reads out) :
      TcpPullReportReads tcp now s ((notice, mid) :: reads) out

/-- Native TCP never answers `Taken`: each pull has a report or nothing. -/
theorem tcp_pull_not_taken (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    {host next : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {p : layer.Pulled TcpNotice}
    (run : (tcpLayerTakes mem).pull host now = ok (p, next)) : p ≠ .Taken := by
  have loop : ∀ (b : Bool) (count : Usize) (t : C) (at_ : Usize) (res : layer.Pulled TcpNotice × C × Bool),
      fictionet_layer_tcp.Tcp.pull_report_loop mem t b count at_ = ok res → res.1 ≠ .Taken := by
    intro b count
    apply fictionet_layer_tcp.Tcp.pull_report_loop.fixpoint_induct mem b count
      (motive := fun loop => ∀ t at_ res, loop t at_ = ok res → res.1 ≠ .Taken)
    · exact Loop.answers_admissible2 (fun (_ : C) (_ : Usize) (out : layer.Pulled TcpNotice × C × Bool) => out.1 ≠ .Taken)
    · intro loop ih t at_ res run
      dsimp only at run
      split at run
      · obtain ⟨⟨o, back⟩, _, run⟩ := Library.bind_ok_inv run
        cases o with
        | none =>
          obtain ⟨at1, _, run⟩ := Library.bind_ok_inv run
          exact ih (back none) at1 res run
        | some row =>
          change (if row.reports.pending = true then _ else _) = ok res at run
          split at run
          · obtain ⟨⟨o1, c⟩, _, run⟩ := Library.bind_ok_inv run
            cases o1 with
            | none =>
              obtain ⟨at1, _, run⟩ := Library.bind_ok_inv run
              exact ih (back (some c)) at1 res run
            | some report =>
              obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              cases Library.ok_inj run; intro h; cases h
          · obtain ⟨at1, _, run⟩ := Library.bind_ok_inv run
            exact ih (back (some row)) at1 res run
      · cases Library.ok_inj run; intro h; cases h
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
    mem host now = ok (p, next) at run
  rw [TcpEffect.Tcp.takes_pull_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · rw [TcpEffect.Tcp.pull_report_at_eq] at run
    obtain ⟨⟨_, stepped⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    rw [TcpEffect.Tcp.pull_report_eq] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _, _⟩, native, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
    exact loop _ _ _ _ _ native
  · cases Library.ok_inj run; intro h; cases h

/-- One native `pull_one`: a report that it kept, or the read that found none. -/
private theorem tcp_pull_one_read (tcp : sockets.TcpMemory TM TE B G C O) {s s' : TcpSocks} {now : U64}
    {b : Bool} (run : sockets.tcp.TcpSockets.pull_one tcp s now = ok (b, s')) :
    (b = true ∧ ∃ notice : TcpNotice,
      (tcpLayerTakes tcp.fictionet_layer_tcpmemoryMemoryInst).pull s.host now = ok (.Up notice, s'.host)) ∨
    (b = false ∧ ∃ host, s' = { s with host } ∧
      (tcpLayerTakes tcp.fictionet_layer_tcpmemoryMemoryInst).pull s.host now = ok (.Nothing, host)) := by
  unfold sockets.tcp.TcpSockets.pull_one at run
  obtain ⟨⟨p, t⟩, native, run⟩ := Library.bind_ok_inv run
  cases p with
  | Nothing => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .inr ⟨rfl, t, rfl, native⟩
  | Taken => exact (tcp_pull_not_taken _ native rfl).elim
  | Up notice =>
    cases notice with
    | Readable _ | Refused _ =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .inl ⟨rfl, _, native⟩
    | Report report =>
      obtain ⟨s1, keep, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      refine .inl ⟨rfl, .Report report, ?_⟩
      have host : s1.host = t := by
        unfold sockets.tcp.TcpSockets.keep_report at keep
        obtain ⟨⟨_, _⟩, _, keep⟩ := Library.bind_ok_inv keep
        obtain ⟨⟨o, _⟩, _, keep⟩ := Library.bind_ok_inv keep
        cases o with
        | none => cases Library.ok_inj keep; rfl
        | some entry =>
          obtain ⟨b, _, keep⟩ := Library.bind_ok_inv keep
          cases b with
          | false => cases Library.ok_inj keep; rfl
          | true =>
            cases kind : report.report with
            | Icmp _ _ _ | Abandoned _ =>
              rw [kind] at keep
              obtain ⟨_, _, keep⟩ := Library.bind_ok_inv keep
              cases Library.ok_inj keep; rfl
            | _ => rw [kind] at keep; cases Library.ok_inj keep; rfl
      rw [host]; exact native

/-- The host's reads of a run of reports. -/
theorem TcpPullReportReads.steps {tcp : sockets.TcpMemory TM TE B G C O} {s out : TcpSocks} {now : U64}
    {reads : List (TcpNotice × TcpSocks)} (run : TcpPullReportReads tcp now s reads out) :
    out.host.reports_owed = false ∧
    TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst now s.host
      (reads.map (fun r => .Up r.1) ++ [.Nothing]) out.host := by
  induction run with
  | last read => exact ⟨tcp_pull_nothing_reports_false _ read, .cons read (.nil _)⟩
  | step read _ _ ih => exact ⟨ih.1, .cons read ih.2⟩

/-- What native `pull_reports` read. -/
theorem tcp_pull_report_reads (tcp : sockets.TcpMemory TM TE B G C O)
    {s out : TcpSocks} {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp s now = ok (pulled, out)) :
    ∃ reads, TcpPullReportReads tcp now s reads out ∧ pulled = !reads.isEmpty ∧
      out.host.reports_owed = false ∧
      TcpPullSteps tcp.fictionet_layer_tcpmemoryMemoryInst now s.host
        (reads.map (fun r => .Up r.1) ++ [.Nothing]) out.host := by
  suffices ∃ reads, TcpPullReportReads tcp now s reads out ∧ pulled = !reads.isEmpty from
    let ⟨reads, run, some_⟩ := this; ⟨reads, run, some_, run.steps⟩
  have keep : ∀ st st', sockets.tcp.TcpSockets.keep_reports_loop tcp st now = ok st' →
      ∃ reads, TcpPullReportReads tcp now st reads st' := by
    apply sockets.tcp.TcpSockets.keep_reports_loop.fixpoint_induct tcp now
      (motive := fun loop => ∀ st st', loop st = ok st' → ∃ reads, TcpPullReportReads tcp now st reads st')
    · exact Loop.answers_admissible1 _
    · intro loop ih st st' run
      obtain ⟨⟨b, st1⟩, one, run⟩ := Library.bind_ok_inv run
      rcases tcp_pull_one_read tcp one with ⟨rfl, notice, read⟩ | ⟨rfl, host, rfl, read⟩
      · obtain ⟨reads, rest⟩ := ih st1 st' run
        exact ⟨_, .step read one rest⟩
      · cases Library.ok_inj run
        exact ⟨[], .last read⟩
  unfold sockets.tcp.TcpSockets.pull_reports at run
  obtain ⟨⟨b, s1⟩, one, run⟩ := Library.bind_ok_inv run
  rcases tcp_pull_one_read tcp one with ⟨rfl, notice, read⟩ | ⟨rfl, host, rfl, read⟩
  · obtain ⟨s2, loop, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨reads, rest⟩ := keep s1 _ loop
    exact ⟨_, .step read one rest, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], .last read, rfl⟩

#print axioms tcp_pull_report_reads

end StackGlue.Poll

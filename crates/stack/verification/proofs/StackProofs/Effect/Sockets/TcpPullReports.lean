import FictionetStack.Groups.sockets_tcp_icmp_message
import CoreProofs.Lemmas.Loop.Admissible
import Library
import FictionetInterfaceStreams.Groups.tcp_TcpName
import FictionetInterfaceStreams.Groups.tcp_TcpReport
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_762c20a9d01ab500
import FictionetStack.Groups.sockets_ListenEndpoint
import FictionetStack.Groups.sockets_layout_TcpBuffers
import FictionetStack.Groups.sockets_tcp_TcpSockets_keep_report
import FictionetStack.Groups.sockets_tcp_TcpSockets_keep_reports_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_pull_one
import FictionetStack.Groups.sockets_tcp_TcpSockets_pull_reports

/-! The reports of the TCP layer, from the layer to the entries: `keep_report`, `pull_one`,
`keep_reports` and `pull_reports`, the one place proofs read them. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The entry after a report on the connection `socketName`. An entry opened for another generation, or
for none, stays as it is; so does one told of anything but an ICMP message or octets given up. -/
def entryReported (e : sockets.TcpEntry) (socketName : fictionet_interface_streams.tcp.TcpName)
    (report : fictionet_interface_streams.tcp.TcpReport) : sockets.TcpEntry :=
  if e.opened = some socketName.generation then
    match report with
    | .Icmp _ kind code => { e with icmp := some { kind, code, rest := Array.repeat 4#usize 0#u8 } }
    | .Abandoned octets => { e with abandoned := core.num.U64.saturating_add e.abandoned octets }
    | .ClosedNormally | .Aborted | .Refused | .UserTimeout | .Closing | .ExcessiveRetransmission | .Urgent _ => e
  else e

/-- A report leaves the entry in the use it was in. -/
theorem entryReported_state (e : sockets.TcpEntry) (socketName report) :
    (entryReported e socketName report).state = e.state := by
  unfold entryReported
  split
  · cases report <;> rfl
  · rfl

variable {s b : sockets.tcp.TcpSockets TM TE B G C O} {now : U64}

private theorem keep_report_eq {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut s.entries = ok (es, back))
    (socketName : fictionet_interface_streams.tcp.TcpName) (report : fictionet_interface_streams.tcp.TcpReport) :
    sockets.tcp.TcpSockets.keep_report tcp s socketName report =
      ok { s with entries := back (es.set_opt socketName.row
        (es[socketName.row]?.map fun e => entryReported e socketName report)) } := by
  unfold sockets.tcp.TcpSockets.keep_report
  simp only [lent, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut]
  cases es[socketName.row]? with
  | none => rfl
  | some e =>
    unfold entryReported
    cases opened : e.opened with
    | none => simp [opened]
    | some generation =>
      by_cases same : generation = socketName.generation
      · cases report <;> simp [opened, same, sockets.tcp.icmp_message, lift]
      · simp [opened, same]

/-- The entry at the row of `socketName` takes the report, if the slice has one there. -/
theorem tcpSockets_keep_report_iff {socketName : fictionet_interface_streams.tcp.TcpName}
    {report : fictionet_interface_streams.tcp.TcpReport} :
    sockets.tcp.TcpSockets.keep_report tcp s socketName report = ok b ↔
      ∃ es back, tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut s.entries = ok (es, back) ∧
        b = { s with entries := back (es.set_opt socketName.row
          (es[socketName.row]?.map fun e => entryReported e socketName report)) } := by
  constructor
  · intro run
    have native := run
    unfold sockets.tcp.TcpSockets.keep_report at native
    obtain ⟨⟨es, back⟩, lent, _⟩ := Library.bind_ok_inv native
    exact ⟨es, back, lent, Library.ok_inj (run.symm.trans (keep_report_eq lent socketName report))⟩
  · rintro ⟨es, back, lent, rfl⟩
    exact keep_report_eq lent socketName report

/-- One report is pulled from the layer and kept. The answer says whether there was one. -/
theorem tcpSockets_pull_one_iff {more : Bool} :
    sockets.tcp.TcpSockets.pull_one tcp s now = ok (more, b) ↔
      ∃ pulled host,
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
          tcp.fictionet_layer_tcpmemoryMemoryInst s.host now = ok (pulled, host) ∧
        match pulled with
        | .Nothing => more = false ∧ b = { s with host }
        | .Taken | .Up (.Readable _) | .Up (.Refused _) => more = true ∧ b = { s with host }
        | .Up (.Report told) =>
          more = true ∧ sockets.tcp.TcpSockets.keep_report tcp { s with host } told.name told.report = ok b := by
  unfold sockets.tcp.TcpSockets.pull_one
  constructor
  · intro run
    obtain ⟨⟨pulled, host⟩, pull, run⟩ := Library.bind_ok_inv run
    refine ⟨pulled, host, pull, ?_⟩
    rcases pulled with notice | _ | _
    all_goals try rcases notice with _ | told | _
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨rfl, rfl⟩)
      | (obtain ⟨after, keep, run⟩ := Library.bind_ok_inv run
         obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
         exact ⟨rfl, keep⟩)
  · rintro ⟨pulled, host, pull, told⟩
    rw [pull, Std.bind_ok, uncurry_apply_pair]
    rcases pulled with notice | _ | _
    all_goals try rcases notice with _ | _ | _
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := told; rfl)
      | (obtain ⟨rfl, keep⟩ := told; dsimp only; rw [keep, Std.bind_ok])

/-- Reports are pulled and kept until the layer has none. -/
inductive ReportsTaken (tcp : sockets.TcpMemory TM TE B G C O) (now : U64) : TcpSocks → TcpSocks → Prop
  | last {s b : TcpSocks} (none_ : sockets.tcp.TcpSockets.pull_one tcp s now = ok (false, b)) : ReportsTaken tcp now s b
  | more {s mid b : TcpSocks} (one : sockets.tcp.TcpSockets.pull_one tcp s now = ok (true, mid))
      (rest : ReportsTaken tcp now mid b) : ReportsTaken tcp now s b

private theorem keep_reports_loop_iff :
    sockets.tcp.TcpSockets.keep_reports_loop tcp s now = ok b ↔ ReportsTaken tcp now s b := by
  constructor
  · revert s b
    apply sockets.tcp.TcpSockets.keep_reports_loop.fixpoint_induct tcp now
      (motive := fun loop => ∀ s b, loop s = ok b → ReportsTaken tcp now s b)
    · exact Loop.answers_admissible1 _
    · intro loop ih s b run
      obtain ⟨⟨more, mid⟩, one, run⟩ := Library.bind_ok_inv run
      cases more with
      | false => cases Library.ok_inj run; exact .last one
      | true => exact .more one (ih mid b run)
  · intro taken
    induction taken with
    | last none_ =>
      rw [sockets.tcp.TcpSockets.keep_reports_loop.eq_def]
      simp only [none_, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | more one _ ih =>
      rw [sockets.tcp.TcpSockets.keep_reports_loop.eq_def]
      simp only [one, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, ih]

theorem tcpSockets_keep_reports_iff :
    sockets.tcp.TcpSockets.keep_reports tcp s now = ok b ↔ ReportsTaken tcp now s b := keep_reports_loop_iff

/-- The answer says whether the layer had a report at all. -/
theorem tcpSockets_pull_reports_iff {more : Bool} :
    sockets.tcp.TcpSockets.pull_reports tcp s now = ok (more, b) ↔
      (more = false ∧ sockets.tcp.TcpSockets.pull_one tcp s now = ok (false, b)) ∨
      (more = true ∧ ∃ mid, sockets.tcp.TcpSockets.pull_one tcp s now = ok (true, mid) ∧
        ReportsTaken tcp now mid b) := by
  unfold sockets.tcp.TcpSockets.pull_reports
  constructor
  · intro run
    obtain ⟨⟨had, mid⟩, one, run⟩ := Library.bind_ok_inv run
    cases had with
    | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .inl ⟨rfl, one⟩
    | true =>
      obtain ⟨after, rest, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .inr ⟨rfl, mid, one, tcpSockets_keep_reports_iff.mp rest⟩
  · rintro (⟨rfl, one⟩ | ⟨rfl, mid, one, rest⟩)
    · simp only [one, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    · simp only [one, tcpSockets_keep_reports_iff.mpr rest, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]

/-- Whether or not the layer had a report, all it had were taken. -/
theorem tcpSockets_pull_reports_taken {more : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp s now = ok (more, b)) : ReportsTaken tcp now s b := by
  rcases tcpSockets_pull_reports_iff.mp run with ⟨_, one⟩ | ⟨_, _, one, rest⟩
  · exact .last one
  · exact .more one rest

end StackEffect

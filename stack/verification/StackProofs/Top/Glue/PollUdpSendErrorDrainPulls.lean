import StackProofs.Top.Glue.PollUdpRetainedBundleDrain

/-! # One native pull of a drain

`UdpSendErrorDrainReports` lists the reports of a whole drain.
`UdpReportPulled` is one of them with UDP's own pull that answered it: the
pulls before it, the state it read, and the rest of the same drain. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section UdpReportPull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- The first pulls of a drain, with their answers in order. Each reads a state
that owes a report. -/
inductive UdpReportPulls (mem : memory.Memory UM U P Rows Addr) (now : U64) :
    UdpState → UdpState → List Ab → Prop where
  | nil (u : UdpState) : UdpReportPulls mem now u u []
  | cons {u mid out : UdpState} {report : Ab} {reports : List Ab}
      (owed : u.send_error ≠ none)
      (pulled : (UdpTakes mem).pull u now = ok (.Up report, mid))
      (rest : UdpReportPulls mem now mid out reports) :
      UdpReportPulls mem now u out (report :: reports)

/-- Pull number `k`, from 0, of the native drain from `u` to `out` answered
`report`. `reports` are all the answers of that drain. -/
def UdpReportPulled (mem : memory.Memory UM U P Rows Addr) (now : U64) (u out : UdpState)
    (reports : List Ab) (k : Nat) (report : Ab) : Prop :=
  ∃ before after at_ mid why, reports = before ++ report :: after ∧ before.length = k ∧
    UdpReportPulls mem now u at_ before ∧
    at_.send_error = some why ∧ report = .IpResult (some at_.send_error_at) (.Refused why) ∧
    (UdpTakes mem).pull at_ now = ok (.Up report, mid) ∧
    UdpSendErrorDrainReports mem now mid out after

/-- Every report of a drain is the answer of the pull with its number. -/
theorem UdpSendErrorDrainReports.pulled {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {u out : UdpState} {reports : List Ab}
    (drain : UdpSendErrorDrainReports mem now u out reports)
    {k : Nat} {report : Ab} (here : reports[k]? = some report) :
    UdpReportPulled mem now u out reports k report := by
  induction drain generalizing k with
  | done => simp at here
  | ipRefusal pending pulled rest ih =>
    cases k with
    | zero =>
      obtain rfl := Option.some.inj here
      exact ⟨[], _, _, _, _, rfl, rfl, .nil _, pending, rfl, pulled, rest⟩
    | succ k =>
      obtain ⟨before, after, at_, mid, why, rfl, rfl, pulls, facts⟩ := ih here
      exact ⟨_ :: before, after, at_, mid, why, rfl, rfl, .cons (by simp [pending]) pulled pulls, facts⟩

/-- The last of a list of pulls. -/
theorem UdpReportPulls.last {mem : memory.Memory UM U P Rows Addr} {now : U64} {u v : UdpState}
    {answers : List Ab} (pulls : UdpReportPulls mem now u v answers) {k : Nat}
    (count : answers.length = k + 1) :
    ∃ prior before report, UdpReportPulls mem now u prior before ∧ before.length = k ∧
      prior.send_error ≠ none ∧ (UdpTakes mem).pull prior now = ok (.Up report, v) := by
  induction pulls generalizing k with
  | nil => cases count
  | @cons u mid out report reports owed pulled rest ih =>
    cases reports with
    | nil =>
      cases rest
      exact ⟨u, [], report, .nil u, by simpa using count, owed, pulled⟩
    | cons r rs =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at count; omega⟩
      obtain ⟨prior, before, last, pulls, len, owed', pulled'⟩ := ih (k := k) (by simpa using count)
      exact ⟨prior, report :: before, last, .cons owed pulled pulls, by simp [len], owed', pulled'⟩

/-- The same number of pulls reaches the same state. -/
theorem UdpReportPulls.unique {mem : memory.Memory UM U P Rows Addr} {now : U64} {u v v' : UdpState}
    {answers answers' : List Ab} (one : UdpReportPulls mem now u v answers)
    (two : UdpReportPulls mem now u v' answers') (count : answers.length = answers'.length) :
    v = v' := by
  induction one generalizing answers' with
  | nil => cases two with
    | nil => rfl
    | cons => simp at count
  | cons _ pulled _ ih => cases two with
    | nil => simp at count
    | cons _ pulled' rest' =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (pulled.symm.trans pulled')
      exact ih rest' (by simpa using count)

/-- A native drain gives one list of reports and one last state. -/
theorem UdpSendErrorDrainReports.unique {mem : memory.Memory UM U P Rows Addr} {now : U64} {u v v' : UdpState}
    {reports reports' : List Ab} (one : UdpSendErrorDrainReports mem now u v reports)
    (two : UdpSendErrorDrainReports mem now u v' reports') : reports = reports' ∧ v = v' :=
  two.toPulls.unique one.toPulls

/-- The native drain is a function of the state it starts at. -/
theorem UdpSendErrorDrain.unique {mem : memory.Memory UM U P Rows Addr} {now : U64} {u v v' : UdpState}
    (one : UdpSendErrorDrain mem now u v) (two : UdpSendErrorDrain mem now u v') : v = v' := by
  obtain ⟨_, first⟩ := one.pulls
  obtain ⟨_, second⟩ := two.pulls
  exact (second.unique first).2

end UdpReportPull

#print axioms UdpSendErrorDrainReports.pulled
#print axioms UdpReportPulls.last
#print axioms UdpReportPulls.unique
#print axioms UdpSendErrorDrainReports.unique
#print axioms UdpSendErrorDrain.unique

end StackGlue.Poll

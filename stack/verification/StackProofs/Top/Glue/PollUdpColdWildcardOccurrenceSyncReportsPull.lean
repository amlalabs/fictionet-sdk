import StackProofs.Top.Glue.PollUdpRetainedBundleDrain

/-! # One native pull of a drain

`UdpSendErrorDrainReports` lists the reports of a whole drain.
`UdpReportPulled` is one of them with the native call that answered it: the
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
  ∃ before after at_ mid why had, reports = before ++ report :: after ∧ before.length = k ∧
    UdpReportPulls mem now u at_ before ∧
    at_.send_error = some why ∧ (report = .Sent (.Refused .DoesNotFit) ↔ at_.send_error_at = UNFIT) ∧
    sockets.udp.pull_once mem at_ now = ok (had, mid) ∧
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
  | unfit pending atUnfit once pulled rest ih =>
    cases k with
    | zero =>
      obtain rfl := Option.some.inj here
      exact ⟨[], _, _, _, _, _, rfl, rfl, .nil _, pending, by simp [atUnfit], once, pulled, rest⟩
    | succ k =>
      obtain ⟨before, after, at_, mid, why, had, rfl, rfl, pulls, facts⟩ := ih here
      exact ⟨_ :: before, after, at_, mid, why, had, rfl, rfl, .cons (by simp [pending]) pulled pulls, facts⟩
  | ipRefusal pending atRow once pulled rest ih =>
    cases k with
    | zero =>
      obtain rfl := Option.some.inj here
      exact ⟨[], _, _, _, _, _, rfl, rfl, .nil _, pending, by simp [atRow], once, pulled, rest⟩
    | succ k =>
      obtain ⟨before, after, at_, mid, why, had, rfl, rfl, pulls, facts⟩ := ih here
      exact ⟨_ :: before, after, at_, mid, why, had, rfl, rfl, .cons (by simp [pending]) pulled pulls, facts⟩

end UdpReportPull

#print axioms UdpSendErrorDrainReports.pulled

end StackGlue.Poll

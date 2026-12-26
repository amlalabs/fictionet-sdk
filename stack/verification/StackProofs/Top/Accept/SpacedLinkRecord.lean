import LinkLayer.Top.Form.Agree
import StackProofs.Acceptance.Sent
import StackProofs.Top.Accept.LinkLog

/-! # Solicitation history in the Link reading used for a spaced wake -/

open LinkLayerForm Machines.Rfc

set_option autoImplicit false

namespace StackAccept

/-- A forgotten solicitation on the stack's Link record is also forgotten in the reached Link reading. -/
theorem forgot6_of_record {cfg : _root_.Link.Calls.Config} {log : List LinkConfigEv}
    {cs : LinkConfigState} {q : LinkHost} {now : Nat} {hop : List UInt8}
    (reached : Runs (· = linkConfigInit cfg) (LinkConfigStep cfg) log cs)
    (recorded : Runs (· = LinkHost.first cfg) (LinkStep cfg) (log.map LinkEvent.of) q)
    (forgot : Forgot6 q.state.nd now hop) : Forgot6 cs.state.nd now hop := by
  obtain ⟨other, rfl, reads⟩ := runs_back reached recorded
  have agree := (linkConfigRuns_agree reads reached).2
  unfold Forgot6 at forgot ⊢
  simpa only [LinkHost.of, agree.cache_eq, agree.sent_eq, agree.since_eq,
    agree.retransTimer_eq, agree.lost_eq] using forgot

#print axioms forgot6_of_record

end StackAccept

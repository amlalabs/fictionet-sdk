import StackProofs.Top.Accept.LinkTakes
import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.RefusedOwn
import StackProofs.Top.Glue.EgressRows
import StackProofs.Top.Glue.PollNetTraceLinkBareIp

/-! # Link never refuses a SEND of IP as too large

A transport asks IP to send only in the egress loop of a call, which starts with nothing owed to IP and in which Link reads no
frame. So `link_takes` holds of each SEND, and `LinkCarries` says it of all that is on record. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerForm StackGlue.Poll StackAcceptJoin
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after state : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- Where Link owes IP no report, IP has the link's MTU. -/
private theorem mtu_told (same : SameMtu m) (reached : PublicReached p state m)
    (empty : state.ifaceState.stack.link.owed_up_len = 0#usize) : MtuTold m.base.linkCfg m.linkLog := by
  obtain ⟨_, -, held⟩ := reached.link_log_held
  have bare := reached.bareIp
  have none_ : (unlimitedStack state.ifaceState.stack).link.owed_up_len.val = 0 :=
    congrArg UScalar.val ((LinkLayerTop.limited_owed_up_len ..).trans empty)
  cases medium : m.base.medium with
  | Ip => exact .of_bare same.bound (by rw [bare, medium])
  | Ethernet =>
    by_cases six : 1280 ≤ m.base.mtu.val <;>
      simp only [medium, configuredLinkLogRelForMedium, six, ↓reduceIte] at held <;>
      obtain ⟨_, runs, reads⟩ := held.1.reads <;>
      first | exact .of_none same.bound same.room runs (reads.reports none_) |
          exact .of_none same.bound same.room runs (reads.1.reports none_)

/-- If the event asks Link to carry a SEND of a transport, Link does not refuse it as too large. -/
def CarriedByLink (c : fictionet_layer_ip.Config) (e : IpNativeRoutedEv) : Prop :=
  ∀ request hop bytes tos, .request request ∈ ipNativeRoutedAbove c e → ipNativeRoutedDown c e = [.request hop bytes tos] →
    ipNativeRoutedBelow c e ≠ [.unsent .tooLarge]

/-- **In a call.** -/
private theorem carried_in (same : SameMtu m) (reached : PublicReached p before m) (there : PublicReached p after next)
    {call : PublicCall p before after} (valid : call.Valid p m next seen) :
    ∀ e ∈ PublicObservation.ipSteps seen, CarriedByLink m.base.ipCfg e := by
  obtain ⟨_, made, rows⟩ := valid.ipSteps
  intro e here request hop bytes tos asked gave
  obtain none_ | ⟨_, _, _, _, _, _, _, _, begins, listed, none_, egress⟩ := made.egress_or_none
  · exact (no_request_above reached there valid.follows (rows.models.unasked none_) here asked).elim
  · obtain ⟨_, _, _, _, rfl, first, rest, unasked, unread, begun⟩ :=
      rows.models.egress_parts listed none_ egress.no_frames egress.settles
    rw [PublicObservation.ipSteps_append] at here
    rcases List.mem_append.mp here with here | here
    · exact (no_request_above reached begun first unasked here asked).elim
    · have base := first.base
      rw [← base] at asked gave ⊢
      refine link_takes ⟨base ▸ same.bound, base ▸ same.first, base ▸ same.room⟩ begun there rest unread
        (mtu_told ⟨base ▸ same.bound, base ▸ same.first, base ▸ same.room⟩ begun (begins.pulled reached).2)
            (fun e here why => ?_) here
        asked gave
      rw [base]
      exact run_not_refused reached valid there (by rw [PublicObservation.linkSteps_append]; exact List.mem_append_right _ here) why

/-- What stands between two calls: Link refused as too large nothing that IP offered it for a transport. -/
structure LinkCarries (m : PublicModel p) : Prop where
  same : SameMtu m
  carried : ∀ e ∈ m.ipLog, CarriedByLink m.base.ipCfg e

theorem LinkCarries.start {start : PublicNetStart p before} (made : p.InitialModel start m) : LinkCarries m where
  same := by constructor <;> rw [(link_as_made start made).1] <;> rfl
  carried := by rw [made.ipLog]; exact List.forall_mem_nil _

/-- **Every public call keeps it.** -/
theorem LinkCarries.step (stand : LinkCarries m) (reached : PublicReached p before m) (there : PublicReached p after next)
    {call : PublicCall p before after} (valid : call.Valid p m next seen) : LinkCarries next where
  same := ⟨valid.follows.base ▸ stand.same.bound, valid.follows.base ▸ stand.same.first, valid.follows.base ▸ stand.same.room⟩
  carried := by
    rw [valid.follows.base, valid.follows.ipLog]
    exact List.forall_mem_append.mpr ⟨stand.carried, carried_in stand.same reached there valid⟩

#print axioms LinkCarries.start
#print axioms LinkCarries.step

end StackAccept

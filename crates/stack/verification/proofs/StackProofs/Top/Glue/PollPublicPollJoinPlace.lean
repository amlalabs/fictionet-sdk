import LinkLayer.Top.Reading
import LinkLayer.Top.ReachedClock
import StackProofs.Top.Glue.PollPublicPollJoinLinkArpLaws
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.PollPublicPollJoinTurnLimit

/-! # A lookup put off takes its place

Link is asked for the neighbor, as in a step of a transport that waits for it. No other layer is called. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

/-- Asked from the clock its log came to, Link answers the same. -/
private theorem PublicLinkFrom.want {link : p.link.State} {request : fictionet_interface_packets.Frame U32}
    (from_ : PublicLinkFrom m before link) (ethernet : m.base.medium = .Ethernet)
    (medium : before.ifaceState.stack.link.medium = .Ethernet) :
    p.link.takes.LayerInst.want link before.ifaceState.stack.last_now request =
      p.link.takes.LayerInst.want (unlimitedStack before.ifaceState.stack).link before.ifaceState.stack.last_now request := by
  obtain rfl | ⟨_, staged, early, rfl⟩ := from_
  · rfl
  · rw [m.base.ethernet_atTarget ethernet]
    exact (LinkLayerTop.ReachedClock.want (m.base.linkClock.clock_le staged) early
      ((LinkLayerTop.limited_medium ..).trans medium) request).symm

/-- A device of bare IP puts no lookup off. -/
private theorem PublicPollAt.put_off_ethernet (at_ : PublicPollAt p before m)
    (off : StackEffect.Tx.putOff before.ifaceState.stack.lookups) : before.ifaceState.stack.link.medium = .Ethernet := by
  cases is : before.ifaceState.stack.link.medium with
  | Ethernet => rfl
  | Ip => rw [at_.lower.bare is] at off; cases off

/-- Link answers where a lookup put off asks it. -/
theorem PublicPollAt.want_returns (at_ : PublicPollAt p before m) (off : StackEffect.Tx.putOff before.ifaceState.stack.lookups)
    (request : fictionet_interface_packets.Frame U32) :
    ∃ link, p.link.layer.want before.ifaceState.stack.link before.ifaceState.stack.last_now request = ok link := by
  have medium := at_.put_off_ethernet off
  obtain ⟨_, from_, -, since⟩ := at_.link_since (T := before.ifaceState.stack.last_now) (takes := False)
  obtain ⟨_, ran, -⟩ := publicLink_lawful.want before.ifaceState.stack.last_now rfl request since
  obtain ⟨_, want, -⟩ := Library.bind_ok_inv ((LinkLayerTop.want_any_limit ..).symm.trans ((from_.want (at_.lower.medium.symm.trans medium) medium).symm.trans ran))
  exact ⟨_, want⟩

theorem public_place_law (p : PublicProfile) : PublicPlaceLaw p := by
  intro before stack taken m at_ synced
  have ready := (taken.keeps_ready at_.lower.ready).1
  cases taken with
  | none => exact .still at_ ⟨synced, PublicBookStill.sent .same⟩
  | @asked hop link _ _ off want due =>
  have unlimited := LinkLayerTop.want_any_limit before.ifaceState.stack.link core.num.Usize.MAX before.ifaceState.stack.last_now
    ⟨.V6 hop, 0#u32, 0#u8⟩
  rw [want, bind_tc_eq, Std.bind_ok] at unlimited
  replace want : p.link.layer.want before.ifaceState.stack.link before.ifaceState.stack.last_now ⟨.V6 hop, 0#u32, 0#u8⟩ =
    ok link := want
  have medium := at_.put_off_ethernet off
  have eth := at_.lower.medium.symm.trans medium
  have same : link.medium = .Ethernet := (LinkLayerTop.Later.want want).medium.trans medium
  obtain ⟨_, from_, -, since⟩ := at_.link_since (T := before.ifaceState.stack.last_now) (takes := False)
  obtain ⟨_, ran, since⟩ := publicLink_lawful.want before.ifaceState.stack.last_now rfl _ since
  obtain rfl := Library.ok_inj (ran.symm.trans ((from_.want (request := ⟨.V6 hop, 0#u32, 0#u8⟩) eth medium).trans unlimited))
  rw [← show stack.link = link from (StackEffect.sync_link_due_frame due).1] at since
  obtain ⟨es, left, -, -⟩ := PublicLinkSince.left (after := { before.ifaceState with stack }) since
  have addresses := (held4_keeps (LinkAddress4.held4 before.ifaceState.stack.link)).want (request := ⟨.V6 hop, 0#u32, 0#u8⟩) rfl want
  have alone : LowerAlone [] [] := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  rw [StackEffect.sync_link_due_run] at due
  cases Library.ok_inj due
  have lower := left.lower at_.lower.lower.ip (at_.lower.lower.elim (·.clock) (·.clock))
  refine .lower_alone (owed := m.owed) (applied := m.applied) (target := m.linkTarget) (le := es) (ie := []) at_
    { at_.lower with
      sources := { at_.lower.sources with }
      lower := by simpa only [PublicModel.lowerWent, List.append_nil] using lower
      ready, owed := ⟨at_.lower.owed.layer⟩, medium := same.trans eth.symm, bare := fun ip => nomatch same.symm.trans ip
      called := linkCalled_calls.want at_.lower.called want
      held := .quiet (m := m) (target := m.linkTarget) (le := es) (ie := []) (ihe := []) at_.lower
        (by simpa only [List.append_nil] using lower) addresses left.normal alone.linked (List.forall_mem_nil _)
      arp := left.arp }
    (by rw [List.append_nil]; exact id) alone rfl (LinkLayerTop.want_keeps_receive_limit want) rfl rfl (List.forall_mem_nil _)
    left.normal left.stamped (by rw [List.append_nil]; exact .refl _ _) nofun
    ⟨synced, (ipOwedOutputs_append _ _).trans (List.append_nil _), alone.unasked rfl⟩

end StackGlue.Poll

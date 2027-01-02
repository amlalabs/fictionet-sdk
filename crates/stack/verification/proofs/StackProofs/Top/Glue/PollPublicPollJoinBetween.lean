import LinkLayer.Top.PullSettles
import StackProofs.Top.Glue.LowerInside
import StackProofs.Top.Glue.PollAppliedHeldQuiet
import StackProofs.Top.Glue.PollEntryIpNativeCacheClock
import StackProofs.Top.Glue.PollLinkAddressesKept
import StackProofs.Top.Glue.PollNativeUnifiedIpCallsInTime
import StackProofs.Top.Glue.PollNativeUnifiedIpClocks
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollPublicPollJoinLinkClock
import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollPublicPollJoinStackClock
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet

/-! # The clocks of a public poll before the transports' turn between two frames

Link is told the time, IP is told the time and drops what can't go any more, and TCP's table has the clock of the stack. Link
and IP log what is on that clock, nothing passes between the layers, and the transports may have a turn. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop
open LinkLayerForm (LinkConfigEv LinkArpRecord LinkPlacesHeard)
open LinkEffect (advancedLink advancedNow_val)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- Link is told the time of the poll, wherever its own clock stood. -/
private theorem PublicPollAt.link_clocked (at_ : PublicPollAt p state m) :
    ∃ es, m.base.link.Rel₁ (LinkLayerTop.limited core.num.Usize.MAX (advancedLink state.ifaceState.stack.link state.ifaceState.stack.last_now))
        (m.linkLog ++ es) m.linkEvents ∧
      (∀ e ∈ es, LinkEvNormal e) ∧ Stamped m.linkRules m.linkLog state.ifaceState.stack.last_now (m.linkLog ++ es) ∧
      (m.base.medium = .Ethernet → LinkArpRecord m.base.linkCfg
        (LinkLayerTop.limited core.num.Usize.MAX (advancedLink state.ifaceState.stack.link state.ifaceState.stack.last_now)) (m.linkLog ++ es)) ∧
      LinkPlacesHeard m.base.linkCfg m.linkLog es := by
  obtain ⟨link, from_, rel⟩ : ∃ link, PublicLinkFrom m state link ∧ m.base.link.Rel₁ link m.linkLog m.linkEvents := by
    rcases at_.lower.lower with staged | aligned
    · exact ⟨_, .inr ⟨_, staged.link, staged.targetTime, rfl⟩, m.base.linkClock.at_target staged.link⟩
    · exact ⟨_, .inl rfl, aligned.link⟩
  have same : advancedLink link state.ifaceState.stack.last_now =
      advancedLink (unlimitedStack state.ifaceState.stack).link state.ifaceState.stack.last_now := by
    rcases from_ with rfl | ⟨_, stage, early, rfl⟩
    · rfl
    · exact Library.ok_inj ((LinkEffect.advance_eq ..).symm.trans
        ((m.base.linkClock.advance_bridge stage early).symm.trans (LinkEffect.advance_eq ..)))
  obtain ⟨es, after, normal, stamped, record, placed⟩ := m.base.link_clock_step rel state.ifaceState.stack.last_now
  rw [same, LinkLayerTop.advanced_limited] at after record
  exact ⟨es, after, normal, stamped, fun eth => (at_.link_arp_at from_ rel eth).elim (record eth), placed⟩

/-- **The clocks before a turn between two frames are a step of the model**, and leave the state ready for the turn. -/
theorem public_between_law (p : PublicProfile) : PublicBetweenLaw p := by
  rintro before _ (@⟨_, ticked, dropped, linked, ticks, drops⟩) settled m at_ synced
  cases Library.ok_inj ((LinkEffect.advance_eq ..).symm.trans linked)
  obtain ⟨small, -, most⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  have laws := StackDriven.ipMem_laws (im := p.ip)
  have was := at_.ip_at
  have behind := at_.lower.ready.ipClock
  have early : before.ifaceState.stack.ip.host.now.val ≤ callTime before.ifaceState.stack.last_now := most ▸ behind
  obtain ⟨le, link, normal, linkStamped, record, placed⟩ := at_.link_clocked
  obtain ⟨ie, ip, quiet, timed, clock, head⟩ := ipNativeUnifiedRel_clocks (apart := m.Apart) was behind small ticks drops
  have onClock : m.ipRules.At (callTime before.ifaceState.stack.last_now) ie :=
    ipOwnClock_at_outside (fun e here => (quiet e here).2.1) (was.clock early ▸ timed)
  have ipStamped : PublicIpAt m before.ifaceState.stack.last_now (m.ipLog ++ ie) :=
    .call onClock (ipOwnClock_onTime.1 (was.calledInTime ip onClock).onTime)
  have same : SameSettled before.ifaceState.stack.ip { before.ifaceState.stack.ip with host := dropped } :=
    .trans (b := { before.ifaceState.stack.ip with host := ticked }) (.of (local_reads laws (.ticks ticks)))
      (.of (local_reads laws (.drops drops)))
  let stack : stackOn! p.link p.ip := { before.ifaceState.stack with
    link := advancedLink before.ifaceState.stack.link before.ifaceState.stack.last_now
    ip := { before.ifaceState.stack.ip with host := dropped } }
  have ingress : ColdWildcardIngressLower m.base.link m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      (unlimitedStack stack) (m.linkLog ++ le) m.linkEvents (m.ipLog ++ ie) m.ipEvents :=
    ⟨link, ip, ((congrArg (·.val) clock).trans most.symm).le⟩
  have inside : InsideSettled stack :=
    .kept was ip rfl rfl (.one (.clocks ticks drops)) (List.forall_mem_singleton.mpr ⟨rfl, .inl trivial⟩) settled
  have turn : IpTurnReadyAt stack.last_now stack.ip := by
    obtain ⟨time, fresh⟩ := ipNative_last6Fresh_of_set_now early ticks
    have ready : IpEgressClockReadyAt stack.last_now { before.ifaceState.stack.ip with host := ticked } :=
      ⟨time.le, fun _ => time, fresh⟩
    exact { ready.of_local small (.drops drops) with head := most ▸ head }
  have lower : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      (unlimitedStack stack) m.linkTarget (m.linkLog ++ le) (m.linkEvents ++ []) (m.ipLog ++ ie) (m.ipEvents ++ []) := by
    rw [List.append_nil, List.append_nil]; exact .inr ingress
  have alone : LowerAlone [] [] := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have sets := fun e here => (quiet e here).1
  have after : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart stack.ip (m.ipLog ++ ie)
      (m.ipEvents ++ []) := by rw [List.append_nil]; exact ip
  obtain ⟨_, owes, leaves⟩ := settled
  refine PublicPollRan.then (b := before.withStack stack) (d₁ := PublicNoDevice before (before.withStack stack))
    (d₂ := PublicNoDevice (before.withStack stack) _)
    (e₁ := fun next => PublicSynced p (before.withStack stack) next ∧ PublicReceived m next ∧
      PublicTurnReady p (before.withStack stack) next)
    (.lower_alone (owed := ⟨stack.ip⟩) (applied := m.applied) (target := m.linkTarget) at_ ?_
      (fun stays => stays.lower was ipStamped most at_.lower.medium (fun e here => (quiet e here).2.2) owes leaves
        (.of_silent was.kept after.kept sets (fun _ => nofun) .nil ⟨rfl, rfl⟩))
      alone rfl rfl rfl rfl sets normal linkStamped ipStamped nofun
      ⟨synced, ⟨⟨by
          change ipOwedOutputs (m.ipLog ++ ie) = _
          rw [ipOwedOutputs_append, ipOwed_quiet was after rfl, List.append_nil], alone.unasked rfl⟩, rfl,
          fun _ _ => ⟨le, rfl, placed⟩⟩,
        ⟨turn.toIpEgressClockReadyAt, by simpa only [PublicModel.lowerWent, List.append_nil] using ingress, inside,
          fun _ => turn.head⟩⟩)
    (fun _ there ⟨synced, received, ready⟩ =>
      .of_same_model rfl rfl rfl rfl (there.tcpFacade rfl) ⟨synced.withTcp rfl, received, { ready with }⟩)
    (fun _ _ ⟨x, dev⟩ ⟨y, dev'⟩ => ⟨by rw [x, y]; rfl, dev'.trans dev⟩)
  exact { at_.lower with
    lower
    ready := ⟨at_.lower.ready.linkDue, by
      change (LinkEffect.advancedNow _ _).val ≤ _
      rw [advancedNow_val]
      exact max_le (min_le_left ..) at_.lower.ready.linkClock, (congrArg (·.val) clock).le⟩
    sources := { at_.lower.sources with }
    anyIpCopied := at_.lower.anyIpCopied.trans same.anyIp.symm
    installed := at_.lower.installed.of_same same
    owed := ⟨rfl⟩
    called := linkCalled_calls.advance (now := before.ifaceState.stack.last_now) at_.lower.called linked
    held := .quiet (m := m) at_.lower (target := m.linkTarget) lower
      ((held4_keeps _).advance (now := before.ifaceState.stack.last_now) rfl linked) normal alone.linked sets
    arp := PublicArpRecorded.of_aligned (by rw [PublicModel.lowerWent, List.append_nil]; exact link) record }

#print axioms public_between_law

end StackGlue.Poll

import IpLayer.Top.Inside.SameHost
import IpLayer.Top.Runs.SentTwice
import IpLayer.Top.Settings.Failure
import IpLayer.Top.Settings.Unreachable
import StackProofs.Top.Glue.PollIpCallsLog
import StackProofs.Top.Glue.PollNativeUnifiedCapNotices

/-! Link failure and unreachable receipts on the unified native relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerTop IpLayerHost IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

theorem ipNativeUnifiedRel_notice_failure_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ s l h}
    (now : U64) (f : fictionet_interface_packets.LinkFailure)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Failure f)) := by
  obtain ⟨⟨_, _, _, _, _, st, atSt⟩, tail⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨_, read, ran, logged⟩ := arrive_failure (ipMem im) c₀ s st now f
  exact atSt.notice_arrives_quiet tail (ipEvQuiet_of_normal _) rfl ran (atSt.goes_quietly here counted here
    (.one logged (.still rfl)) ⟨(congrArg (· :: []) (read _)).symm, rfl, .nil, .nil⟩
    (atSt.untimed (latest_singleton_none _ _ rfl)) (atSt.control.step logged) (atSt.passed.append (by simp [answer])))

theorem ipNativeUnifiedRel_notice_unreachable_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ s l h}
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    (rel : IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Unreachable u) := by
  obtain ⟨⟨_, _, _, _, _, st, atSt⟩, tail⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨s', es, q, _, _, ran, steps, after, -, -, times⟩ := here.arrive_unreachable now u
  let lost : IpNativeRoutedEv :=
    .evolved (.normal (.linkUnreachable (RfcFormIpReading.ipAddrOf u.next_hop) (u.reason matches .NoAnswer)))
  have run := steps.mono And.left
  have below : ipNativeRoutedBelow c₀ lost =
      tookBelow RfcFormIpReading.ipReading h (.below (.Unreachable u) :: Machines.Calls.answer .Done) := by
    rcases u with ⟨_, reason, _⟩; cases reason <;> rfl
  obtain ⟨at_, latest⟩ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) (es ++ [lost]) ∧
      q.aged = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ (es ++ [lost])) := by
    have untimed : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest [lost] = 0 := latest_singleton_none _ _ rfl
    have last : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) [lost] :=
      List.forall_mem_singleton.mpr nofun
    rcases times with ⟨rfl, rfl⟩ | ⟨⟨keep4, keep6, rfl⟩, aged⟩
    · exact ⟨last, atSt.untimed untimed⟩
    · have each : ∀ e ∈ [.evolved (.normal (.age (st.clock now) keep4 keep6))], ipMovesTo c₀ e = some (st.clock now) :=
        List.forall_mem_singleton.mpr rfl
      refine ⟨List.forall_mem_append.mpr ⟨atSt.at_time each, last⟩, ?_⟩
      rw [← List.append_assoc, IpLayerTop.latest_append, untimed, Nat.max_zero, ← atSt.timed (List.cons_ne_nil _ _) each]
      exact aged
  have loopback : (hopLost u.next_hop q).loopback = st.q.loopback := by
    obtain ⟨_, start, step⟩ := SentTwice.runs_last run.runs
    exact (step.same_loopback nofun nofun nofun).trans
      (runs_same_loopback start (by rcases times with ⟨rfl, -⟩ | ⟨⟨_, _, rfl⟩, -⟩ <;> rfl))
  rcases times with ⟨rfl, -⟩ | ⟨⟨keep4, keep6, rfl⟩, -⟩ <;>
    exact atSt.notice_done_quiet tail (by simp [ipEvQuiet_of_normal, lost]) at_ ran
      (atSt.goes_on here after run ⟨(List.append_nil _).trans below, rfl, .nil, .nil⟩ latest
        (by rw [errorTimes4_append]; exact counted.trans (List.append_nil _).symm)
        (atSt.redirects_on here fun _ is => (Option.filter_eq_some_iff.mp is).1)
        (atSt.hops_after run.runs) (atSt.control.after run.runs) (atSt.passed.append (by simp [answer])) loopback)

#print axioms ipNativeUnifiedRel_notice_failure_quiet
#print axioms ipNativeUnifiedRel_notice_unreachable_quiet

end StackGlue.Poll

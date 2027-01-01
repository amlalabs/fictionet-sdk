import IpLayer.Top.Settings.Time
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollControlRunSteps
import StackProofs.Top.Glue.PollIpCallsLog
import StackProofs.Top.Glue.PollNativeDefaultHops4
import StackProofs.Top.Glue.PollNativeRoutedLiftExpire
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! # Time passes between two packets, on IP's log -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop} {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s s' : StackDriven.IpState im} {l es : List IpNativeRoutedEv} {h : List IpEv} {st st' : IpEvolvedState}
  {limits : memory.Limits} {hosted hosted' : Hosted} {k k' : Carried} {now : U64}

/-- **Where only time passes in a call**, the log goes on by quiet events at the time of the call. -/
theorem IpNativeUnifiedAt.passes (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (here : CallsAt (ipMem im) c₀ limits hosted k s st) (counted : k.errors4 = errorTimes4 l)
    (time : TimePasses c₀ (st.clock now) st k.ids es st' k'.ids) (after : CallsAt (ipMem im) c₀ limits hosted' k' s' st')
    (errors : k'.errors4 = k.errors4 := by rfl) (redirect : k'.redirect = k.redirect := by rfl) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor hosted'.config hosted'.addresses4 hosted'.addresses6 hosted'.routes4 hosted'.routes6
        s' (l ++ es) h st' ∧
      k'.errors4 = errorTimes4 (l ++ es) ∧ (∀ e ∈ es, IpEvQuiet apart e) ∧ AccountedRun c₀ st es st' ∧ r.At (r.clock l now) es := by
  intro r
  have accounted : AccountedRun c₀ st es st' :=
    runs_step_mem time.run.runs fun e inside _ _ one => accountedStep_of_reasoned one (time.between e inside)
  have silent := fun e inside => (time.between e inside).silent (c₀ := c₀)
  have outside := outside_of_each fun e inside => outside_of_between (time.between e inside)
  have moves : ∀ e ∈ es, ipMovesTo c₀ e = some (st.clock now) := fun e inside =>
    (ipMovesTo_outside (taken_of_outside (outside_of_between (time.between e inside)))).trans (silent e inside).2.2.2.2
  have run := time.run.mono And.left
  have latest : st'.q.aged = r.latest (l ++ es) := by
    by_cases none_ : es = []
    · rw [time.run.stays none_]
      exact atSt.untimed (by rw [none_]; rfl)
    · rw [time.clock none_]
      exact atSt.timed none_ moves
  have quiet4 : errorTimes4 (l ++ es) = errorTimes4 l := by
    rw [errorTimes4_append, errorTimes4_silent (atSt.runs.append (here.ids ▸ run)).runs (List.subset_append_right _ _)
      (List.flatMap_eq_nil_iff.mpr fun e inside => (silent e inside).2.1), List.append_nil]
  have gone := atSt.goes_on (xs := []) here after run
    ⟨List.flatMap_eq_nil_iff.mpr fun e inside => (silent e inside).1,
      List.flatMap_eq_nil_iff.mpr fun e inside => (silent e inside).2.1,
      by rw [List.flatMap_eq_nil_iff.mpr fun e inside => (silent e inside).2.2.1]; exact .nil,
      by rw [List.flatMap_eq_nil_iff.mpr fun e inside => (silent e inside).2.2.2.1]; exact .nil⟩
    latest (by rw [errors, counted, quiet4]) (by rw [redirect, ← here.redirect]; exact atSt.redirects_after)
    (fun plain =>
      have ⟨old, new⟩ := List.forall_mem_append.mp plain
      (accounted.hops4 (fun e inside => .of_between (time.between e inside)) (exempt_of_outside outside) new
        (fitsClock_of_latest (after.aged.symm.trans latest) fun e inside =>
          taken_of_outside (outside_of_between (time.between e inside)))
        (atSt.defaultHops old)).hops)
    (atSt.control.longer accounted.steps (.inl fun e inside => handsNone_of_silent (silent e inside).2.1) accounted.extends outside)
    (by rw [List.append_nil]; exact atSt.passed.append_log) (by rw [time.rest])
  rw [List.append_nil] at gone
  exact ⟨gone, by rw [errors, counted, quiet4], fun e inside => ipEvQuiet_of_between c₀ (time.between e inside), accounted,
    ipOwnClock_at (atSt.at_time moves)⟩

/-- **`Ip::expire` keeps the relation**, by quiet events at the time of the call. -/
theorem IpNativeUnifiedRel.expires (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (now : U64) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, Ip.expire (ipMem im) s now = ok s' ∧ IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      (∀ e ∈ es, IpEvQuiet apart e) ∧ r.At (r.clock l now) es := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨s', es, _, _, ran, time, after, -⟩ := here.expire now
  obtain ⟨next, -, quiet, -, at_⟩ := atSt.passes here counted time after
  exact ⟨s', es, ran, ⟨_, _, _, _, _, _, next⟩, quiet, at_⟩

/-- So does the clock of IP's host when it moves alone. -/
theorem IpNativeUnifiedRel.ticks {host} (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (run : Host.set_now (ipMem im) s.host now = ok host) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor { s with host } (l ++ es) h ∧
      (∀ e ∈ es, IpEvQuiet apart e) ∧ r.At (r.clock l now) es := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨es, _, time, after⟩ := here.ticks run
  obtain ⟨next, -, quiet, -, at_⟩ := atSt.passes here counted time after
  exact ⟨es, ⟨_, _, _, _, _, _, next⟩, quiet, at_⟩

#print axioms IpNativeUnifiedAt.passes

end StackGlue.Poll

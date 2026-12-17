import StackProofs.Top.Glue.PollNativeIpTimeoutSet
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting

/-! # `set_reassembly_timeout_ms` on the relation the final trace reads

It is the one event `.set` of the routed rule. The host stores the timeout for the next
reassembly; each that is open keeps the one it was opened under, and nothing goes out. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop IpLayerReassemble

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The stack stores the timeout, and that is all it does. -/
theorem stack_set_reassembly_timeout {before out : Stack R MB} {ms : U64}
    (run : Stack.set_reassembly_timeout_ms before ms = ok out) :
    out = { before with ip := withTimeout before.ip ms } := (Library.ok_inj run).symm

/-- The event `.set` shows nothing and takes no time, so the history stays. -/
theorem IpNativeUnifiedAt.kept_timeout
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st} {ms : U64}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [.timed (.set ms)]) (st.setTimeout ms) ∧
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ [.timed (.set ms)]) h ∧
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ [.timed (.set ms)]) =
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l := by
  have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [.timed (.set ms)]) (st.setTimeout ms) := .snoc atSt.runs rfl
  have init : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.timed (.set ms)]) (st.setTimeout ms) :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      runs
  refine ⟨runs, ⟨⟨_, init⟩,
      by simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedBelow, IpTimedEv.plain,
          List.flatMap_append] using atSt.kept.below,
      by simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedAbove, IpTimedEv.plain,
          List.flatMap_append] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedUp,
          IpTimedEv.plain, List.flatMap_append] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedDown,
          IpTimedEv.plain, List.flatMap_append] using atSt.kept.down⟩, ?_⟩
  rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]

/-- `set_reassembly_timeout_ms` on the relation, for any value, zero too. The settings now name
the smallest timeout set so far. -/
theorem IpNativeUnifiedAt.timeout_step
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l h st} {before out : Stack R MB} {ms : U64}
    (run : Stack.set_reassembly_timeout_ms before ms = ok out)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor
      { c with reassembly_timeout_ms := leastTimeoutAfter c.reassembly_timeout_ms ms } e4 e6 r4 r6 out.ip
      (l ++ [.timed (.set ms)]) h (st.setTimeout ms) := by
  obtain rfl := stack_set_reassembly_timeout run
  obtain ⟨runs, history, latest⟩ := atSt.kept_timeout (ms := ms)
  have inv : IpNativeRoutedInv (times := (st.setTimeout ms).times)
      { c with reassembly_timeout_ms := leastTimeoutAfter c.reassembly_timeout_ms ms } e4 e6 r4 r6
      st.groups4 st.groups6 (withTimeout before.ip ms) st.q :=
    atSt.inv.toRoutedInv.with_timeout ms (fun _ _ inside => st.setTimeout_lifetime ms inside) fun _ _ _ _ => rfl
  exact {
    cfgBase := by
      show { c with reassembly_timeout_ms := leastTimeoutAfter c.reassembly_timeout_ms ms } = _
      rw [atSt.cfgBase]; rfl
    addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
    runs := runs, inv := IpNativeRoutedInv.toUnified inv
    noStale4 := atSt.noStale4, clean6 := atSt.clean6, lt1280NoV6 := atSt.lt1280NoV6
    v6_entries := atSt.v6_entries
    kept := history
    now_eq := by rw [latest]; exact atSt.now_eq
    aged := atSt.aged }

theorem ipNativeUnifiedRel_timeout {c₀ e4₀ g4 g6 six₀ ctor l h} {before out : Stack R MB} {ms : U64}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.set_reassembly_timeout_ms before ms = ok out) :
    IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ [.timed (.set ms)]) h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨_, _, _, _, _, _, atSt.timeout_step run⟩

#print axioms IpNativeUnifiedAt.kept_timeout
#print axioms IpNativeUnifiedAt.timeout_step
#print axioms ipNativeUnifiedRel_timeout

end StackGlue.Poll

import StackProofs.Top.Glue.PollEntryIpNativePrepareStages
import StackProofs.Top.Glue.PollIpExpireStep
import StackProofs.Top.Glue.PollIpPrepareIdleLeaves

/-! # The end of the reassemblies past their deadline, on the native relation

`Ip.expire` keeps the relation: each reassembly it ends is a silent event at the clock it is given. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerHost IpLayerTop IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `Ip.expire` at a clock not before IP's own keeps the relation and the clean static routes. -/
theorem ipNativeEvolvedCleanRel_expire
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} (now : U64)
    (plain4 : s.host.config.any_ip = false ∨ triedRoutes4 s = [])
    (rel : IpNativeEvolvedCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hClk : s.host.now.val ≤ callTime now) :
    ∃ s' es, Ip.expire (ipMem R MB) s now = ok s' ∧
      IpNativeEvolvedCleanRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt, clean4⟩ := rel
  rw [atSt.inv.cfgEq, atSt.inv.routes4Take] at plain4
  have below : (callNow now).val < U64.max := by
    have some_ : 0 < U64.max := by simp [U64.max, U64.numBits]
    rw [callNow_val]; omega
  have open_ : ∀ kr ∈ st.q.reasm, ¬ ∃ n z, Finished kr.2 n z := fun kr member ⟨n, z, finished⟩ => by
    have held := (ipNativeEvolvedRuns_specInv atSt.runsInit).2 kr.1 kr.2 n z member finished
    rw [atSt.inv.heldNone] at held; simp at held
  obtain ⟨post, last, events, sp⟩ := ipNativeEvolvedInv_expire (plain4 := plain4) (callNow now)
    (by rw [atSt.cfgBase]) atSt.hostConfig_eq atSt.routes4Eq atSt.routes6Eq atSt.inv atSt.v6_entries
    clean4.noStaleRoute4 clean4.toRoutes4NoBcastTie open_ (by rw [callNow_val]; exact hClk) below
  have same : last.SameSettings st := ipNativeEvolvedRuns_same sp.runs
    fun ev member => ⟨_, (sp.silent ev member).2.2.2.2⟩
  have steps : NativeTimedSteps c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l st now post last events := {
    limits := (SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws sp.run)).settled.limits
    runs_E := runs_append_native atSt.runs sp.runs
    sil_E := sp.silent
    meta_eq := ⟨sp.sameMeta.1, sp.sameMeta.2.1, sp.sameMeta.2.2.1, sp.sameMeta.2.2.2.1, sp.sameMeta.2.2.2.2.1⟩
    same := same
    aged_nil := fun _ => sp.sameMeta.2.2.2.2.2.1
    hostConfig2 := by
      rw [same.groups4, same.groups6]
      exact (same.hostConfig sp.sameMeta.1 sp.sameMeta.2.1 sp.sameMeta.2.2.2.2.1).trans atSt.hostConfig_eq
    inv3 := by rw [same.groups4, same.groups6]; exact sp.inv
    inv6_2 := by rw [same.groups4, same.groups6]; exact sp.inv6
    clean3 := clean4.of_same_redir_routes sp.redir_eq (congrArg HostPaths.routes sp.sameMeta.2.2.2.2.2.2)
    now_or := by
      by_cases none_ : events = []
      · exact .inl (congrArg (·.host.now) (sp.none_expired none_).1)
      · exact .inr (sp.now_eq none_)
    moves_now := sp.now_eq }
  obtain ⟨es, final, reached, clean, _⟩ := atSt.timed_tail hClk steps
  exact ⟨post, es, (ip_expire_callNow s now).trans sp.run, c, e4, e6, r4, r6, final, reached, clean⟩

/-- The same with no static IPv4 route. -/
theorem ipNativeEvolvedRel_expire_of_routes4_empty
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} (now : U64)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hClk : s.host.now.val ≤ callTime now) (empty : s.host.routes4_len = 0#usize) :
    ∃ s' es, Ip.expire (ipMem R MB) s now = ok s' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h := by
  obtain ⟨s', es, ran, after⟩ := ipNativeEvolvedCleanRel_expire now (.inr (triedRoutes4_empty.mp empty))
    (IpNativeEvolvedCleanRel.of_routes4_empty rel empty) hClk
  exact ⟨s', es, ran, after.toNative⟩

#print axioms ipNativeEvolvedCleanRel_expire
#print axioms ipNativeEvolvedRel_expire_of_routes4_empty

end StackGlue.Poll

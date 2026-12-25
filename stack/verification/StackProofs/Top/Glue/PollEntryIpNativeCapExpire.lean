import StackProofs.Top.Glue.PollEntryIpNativeCapPrepareStages
import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame
import StackProofs.Top.Glue.PollEntryIpNativeExpire
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveOps

/-! # The end of the reassemblies past their deadline, with the native IPv6 capacity -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerHost IpLayerTop IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `Ip.expire` at a clock not before IP's own keeps the relation with no static route. -/
theorem ipNativeEmptyRoutesCapRel_expire
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} (now : U64)
    (rel : IpNativeEmptyRoutesCapRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hClk : s.host.now.val ≤ callTime now) :
    ∃ s' es, Ip.expire (ipMem R MB) s now = ok s' ∧
      IpNativeEmptyRoutesCapRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, hEmpty, hLowSix⟩ := rel
  have hr4 : r4 = [] := atSt.inv.shadowInv.routes4Take.symm.trans hEmpty.1
  have hr6 : r6 = [] := atSt.inv.shadowInv.routes6Take.symm.trans hEmpty.2
  subst hr4; subst hr6
  let stSh : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  obtain ⟨hHeld, hRouter, hConfig⟩ := atSt.shadow_config
  have below : (callNow now).val < U64.max := by
    have some_ : 0 < U64.max := by simp [U64.max, U64.numBits]
    rw [callNow_val]; omega
  have open_ : ∀ kr ∈ stSh.q.reasm, ¬ ∃ n z, Finished kr.2 n z := fun kr member ⟨n, z, finished⟩ => by
    have held := (ipNativeEvolvedRuns_specInv atSt.runsInit).2 kr.1 kr.2 n z member finished
    have none_ : st.q.held = none := atSt.inv.shadowInv.heldNone
    rw [none_] at held; simp at held
  obtain ⟨postSh, lastSh, events, sp⟩ := ipNativeEvolvedInv_expire (st := stSh) (callNow now)
    atSt.cfgBase hConfig atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq atSt.inv.shadowInv atSt.v6_entries
    (IpNativeStaticRoutes4Clean.of_empty e4 _ _) open_ (by rw [callNow_val]; exact hClk) below (.inr rfl)
  obtain ⟨post, run, hSix, hLim, hShadow⟩ := sixLim_transport
    (f := fun ip => Std.bind (Ip.expire (ipMem R MB) ip (callNow now)) fun next => ok ((), next))
    (fun s0 x lim => by
      rw [ip_expire_sixLim]
      simp only [Std.bind_assoc, Std.bind_ok])
    (rSh := postSh) (a := ()) (by rw [sp.run, Std.bind_ok])
  obtain ⟨post', ran, same_⟩ := Library.bind_ok_inv run
  obtain rfl : post' = post := (Library.ok_pair_inj same_).2
  obtain ⟨hSixLast, suffixReal⟩ := ipNativeEvolvedRuns_lift_six
    (fun ev member => IpEvolvedEv.preservesSix_of_time_some (sp.silent ev member).2.2.2.2)
    hHeld hRouter sp.runs
  let last : IpEvolvedState := { lastSh with q := { lastSh.q with six := st.q.six } }
  have same : last.SameSettings st := ipNativeEvolvedRuns_same suffixReal
    fun ev member => ⟨_, (sp.silent ev member).2.2.2.2⟩
  have samePost : post'.host.now = postSh.host.now := congrArg (·.host.now) hShadow
  have fitted := (SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ran))
  have steps : CapTimedSteps c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l st now post' last events := {
    limits := fitted.settled.limits
    runs_E := runs_append_native atSt.runs suffixReal
    sil_E := sp.silent
    meta_eq := ⟨sp.sameMeta.1, sp.sameMeta.2.1, sp.sameMeta.2.2.1, sp.sameMeta.2.2.2.1, rfl⟩
    same := same
    aged_nil := fun _ => sp.sameMeta.2.2.2.2.2.1
    hostConfig2 := by
      rw [same.groups4, same.groups6]
      exact (same.hostConfig sp.sameMeta.1 sp.sameMeta.2.1 rfl).trans atSt.hostConfig_eq
    inv3 := by
      rw [same.groups4, same.groups6]
      exact atSt.inv.of_shadowStep hSix hLim hSixLast (hShadow.symm ▸ sp.inv)
    inv6_2 := by rw [same.groups4, same.groups6]; exact sp.inv6
    now_or := by
      rw [samePost]
      by_cases none_ : events = []
      · exact .inl (congrArg (·.host.now) (sp.none_expired none_).1)
      · exact .inr (sp.now_eq none_)
    moves_now := fun some_ => samePost.trans (sp.now_eq some_) }
  obtain ⟨es, final, reached, _⟩ := atSt.timed_tail hClk steps
  exact ⟨post', es, (ip_expire_callNow s now).trans ran, ⟨c, e4, e6, [], [], final, reached⟩,
    hEmpty.of_sameRouteLens fitted.settled, fun low => by rw [hSix]; exact hLowSix low⟩

#print axioms ipNativeEmptyRoutesCapRel_expire

end StackGlue.Poll

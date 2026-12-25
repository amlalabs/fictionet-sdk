import StackProofs.Top.Glue.PollEntryIpNativeExpire
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepareStages
import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! # The end of the reassemblies past their deadline, on the unified relation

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

/-- `Ip.expire` at a clock not before IP's own keeps the relation, by events that keep `q.six`. -/
theorem ipNativeUnifiedAt_expire
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now) :
    ∃ s' es st', Ip.expire (ipMem R MB) s now = ok s' ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) h st' ∧
      ∀ e ∈ es, e.PreservesSix := by
  let stSh : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  obtain ⟨hHeld, hRouter, hConfig⟩ := atSt.shadow_config
  have hSpec := ipNativeRoutedRuns_specInv atSt.runsInit
  have below : (callNow now).val < U64.max := by
    have some_ : 0 < U64.max := by simp [U64.max, U64.numBits]
    rw [callNow_val]; omega
  have open_ : ∀ kr ∈ stSh.q.reasm, ¬ ∃ n z, Finished kr.2 n z := fun kr member ⟨n, z, finished⟩ => by
    have held := hSpec.2 kr.1 kr.2 n z member finished
    have none_ : st.q.held = none := atSt.inv.shadowRouted.heldNone
    rw [none_] at held; simp at held
  obtain ⟨postSh, lastSh, events, sp⟩ := ipNativeRoutedInv_expire (st := stSh) (callNow now)
    atSt.cfgBase hConfig atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq atSt.inv.shadowRouted atSt.v6_entries
    atSt.noStale4 open_ (by rw [callNow_val]; exact hClk) below
  obtain ⟨post, run, hSix, hLim, hShadow⟩ := sixLim_transport
    (f := fun ip => Std.bind (Ip.expire (ipMem R MB) ip (callNow now)) fun next => ok ((), next))
    (fun s0 x lim => by
      rw [ip_expire_sixLim]
      simp only [Std.bind_assoc, Std.bind_ok])
    (rSh := postSh) (a := ()) (by rw [sp.run, Std.bind_ok])
  obtain ⟨post', ran, same_⟩ := Library.bind_ok_inv run
  obtain rfl : post' = post := (Library.ok_pair_inj same_).2
  obtain ⟨hSixLast, suffixReal⟩ := ipNativeRoutedRuns_lift_six
    (fun ev member => IpNativeRoutedEv.preservesSix_of_time_some (sp.silent ev member).2.2.2.2)
    hHeld hRouter sp.runs
  let last : IpEvolvedState := { lastSh with q := { lastSh.q with six := st.q.six } }
  have same : last.SameSettings st := ipNativeRoutedRuns_same suffixReal
    fun ev member => ⟨_, (sp.silent ev member).2.2.2.2⟩
  have samePost : post'.host.now = postSh.host.now := congrArg (·.host.now) hShadow
  have steps : UnifiedTimedSteps c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l st now post' last events := {
    limits := hLim
    six_eq := hSix
    runs_E := ipNativeRouted_runs_append atSt.runs suffixReal
    sil_E := sp.silent
    meta_eq := ⟨sp.sameMeta.1, sp.sameMeta.2.1, sp.sameMeta.2.2.1, sp.sameMeta.2.2.2.1, rfl,
      congrArg HostPaths.routes sp.sameMeta.2.2.2.2.2.2⟩
    same := same
    aged_nil := fun _ => sp.sameMeta.2.2.2.2.2.1
    hostConfig2 := (same.hostConfig sp.sameMeta.1 sp.sameMeta.2.1 rfl).trans atSt.hostConfig_eq
    inv3 := atSt.inv.of_shadowStep hSix hLim hSixLast (hShadow.symm ▸ sp.inv)
    inv6_2 := sp.inv6
    redir_eq := by have kept := sp.redir_eq; rw [← hShadow] at kept; exact kept
    now_or := by
      rw [samePost]
      by_cases none_ : events = []
      · exact .inl (congrArg (·.host.now) (sp.none_expired none_).1)
      · exact .inr (sp.now_eq none_)
    moves_now := fun some_ => samePost.trans (sp.now_eq some_)
    not_due := sp.not_due }
  obtain ⟨es, final, reached, keeps, _⟩ := atSt.timed_tail hClk steps
  exact ⟨post', es, final, (ip_expire_callNow s now).trans ran, reached, keeps⟩

/-- `Ip.expire` keeps the relation, and every event it logs is quiet. -/
theorem ipNativeUnifiedRel_expireAt_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (clock : s.host.now.val ≤ callTime now) :
    ∃ s' es, Ip.expire (ipMem R MB) s now = ok s' ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, reached⟩, tail⟩ := rel
  obtain ⟨s', es, st', ran, after, keeps⟩ := ipNativeUnifiedAt_expire now reached clock
  exact ⟨s', es, ran, .step tail ⟨c, e4, e6, r4, r6, st', after⟩
    fun e member => ipEvQuiet_of_preservesSix (keeps e member)⟩

theorem ipNativeUnifiedRel_expireAt
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (clock : s.host.now.val ≤ callTime now) :
    ∃ s' es, Ip.expire (ipMem R MB) s now = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h := by
  obtain ⟨s', es, ran, after, _⟩ := ipNativeUnifiedRel_expireAt_quiet now ⟨rel, .refl⟩ clock
  exact ⟨s', es, ran, after⟩

/-- The same of a call that returned, with the clock it left and its quiet events. -/
theorem ipNativeUnifiedRel_expired
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s s' : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {now : U64}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (clock : s.host.now.val ≤ callTime now)
    (ran : Ip.expire (ipMem R MB) s now = ok s') :
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧ s'.host.now.val ≤ callTime now ∧
      ∀ e ∈ es, IpEvQuiet e := by
  obtain ⟨_, es, again, after, tail⟩ := ipNativeUnifiedRel_expireAt_quiet (l₀ := l) now ⟨rel, .refl⟩ clock
  cases Library.ok_inj (again.symm.trans ran)
  exact ⟨es, after, ip_expire_clock_le ran clock (Nat.le_refl _), tail.extract⟩

#print axioms ipNativeUnifiedAt_expire
#print axioms ipNativeUnifiedRel_expireAt_quiet
#print axioms ipNativeUnifiedRel_expireAt

end StackGlue.Poll

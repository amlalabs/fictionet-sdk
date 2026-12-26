import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNativeRoutedLiftPrepareStages
import StackProofs.Top.Glue.PollNativeUnifiedIpTimed

/-! # The end of the reassemblies past their deadline, on the unified relation

`Ip.expire` keeps the relation: each reassembly it ends is a silent event at the clock it is given. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `Ip.expire` at a clock not before IP's own keeps the relation, by quiet events at the clock of the call. -/
theorem ipNativeUnifiedAt_expire
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now) :
    ∃ s' es st', Ip.expire (ipMem R MB) s now = ok s' ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) h st' ∧
      (∀ e ∈ es, IpEvQuiet e) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) es := by
  have open_ : ∀ kr ∈ st.q.reasm, ¬ ∃ n z, Finished kr.2 n z := fun kr member ⟨n, z, finished⟩ => by
    have held := (ipNativeRoutedRuns_specInv atSt.runsInit).2 kr.1 kr.2 n z member finished
    rw [atSt.inv.heldNone] at held; simp at held
  obtain ⟨post, events, last, ran, ended⟩ := expire_routed
    (atSt.inv.at_ atSt.v6_entries open_ atSt.hostConfig_eq (by rw [atSt.cfgBase]) atSt.addrs4Eq
      atSt.routes4Eq atSt.routes6Eq atSt.noStale4 atSt.clean6) now (by rw [callNow_val]; exact hClk)
  have rest {α : Type} (read : IpEvolvedState → α) := congrArg read ended.rest
  obtain ⟨es, final, reached, quiet, -, -, timed, -⟩ := atSt.timed_tail hClk (s3 := post) (st2 := last) (E := events) {
    fitted := SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ran)
    runs_E := ipNativeRouted_runs_append atSt.runs ended.runs
    between := ended.between
    meta_eq := ⟨rest (·.gateway4), rest (·.addrs4), rest (·.routes4), rest (·.routes6), rest (·.q.six),
      rest (·.q.paths.routes)⟩
    same := ipNativeRoutedRuns_same ended.runs fun ev member => ⟨_, (ended.between ev member).timed⟩
    aged_nil := fun _ => rest (·.q.aged)
    hostConfig2 := ended.at_.host
    inv3 := ended.native atSt.inv
    inv6_2 := ended.at_.stored
    redir_eq := ended.redirect
    now_or := ended.idle.imp (fun same => congrArg (·.host.now) same.2) (·.2)
    moves_now := ended.now_eq
    explained := ended.accounted }
  exact ⟨post, es, final, ran, reached, quiet, timed⟩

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
  obtain ⟨s', es, st', ran, after, quiet, -⟩ := ipNativeUnifiedAt_expire now reached clock
  exact ⟨s', es, ran, .step tail ⟨c, e4, e6, r4, r6, st', after⟩ quiet⟩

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

/-- The same of a call that returned, with the clock it left and its quiet events, at the clock of the call. -/
theorem ipNativeUnifiedRel_expired
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s s' : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {now : U64}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (clock : s.host.now.val ≤ callTime now)
    (ran : Ip.expire (ipMem R MB) s now = ok s') :
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧ s'.host.now.val ≤ callTime now ∧
      (∀ e ∈ es, IpEvQuiet e) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) es := by
  obtain ⟨c, e4, e6, r4, r6, st, reached⟩ := rel
  obtain ⟨_, es, st', again, after, quiet, timed⟩ := ipNativeUnifiedAt_expire now reached clock
  cases Library.ok_inj (again.symm.trans ran)
  exact ⟨es, ⟨c, e4, e6, r4, r6, st', after⟩, (ip_expire_keeps ran clock (Nat.le_refl _)).1, quiet, timed⟩


end StackGlue.Poll

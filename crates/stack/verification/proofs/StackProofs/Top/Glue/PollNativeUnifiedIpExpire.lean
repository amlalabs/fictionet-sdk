import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNativeUnifiedIpRouted
import StackProofs.Top.Glue.PollNativeUnifiedIpTimed

/-! # The end of the reassemblies past their deadline, on the unified relation

`Ip.expire` keeps the relation: each reassembly it ends is a silent event at the clock it is given. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

/-- `Ip.expire` at a clock not before IP's own keeps the relation, by quiet events at the clock of the call. -/
theorem ipNativeUnifiedAt_expire
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now) :
    ∃ s' es st', Ip.expire (ipMem im) s now = ok s' ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) h st' ∧
      (∀ e ∈ es, IpEvQuiet apart e) ∧
      (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).At ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) es := by
  obtain ⟨post, _, _, ran, ended⟩ := expire_routed atSt.routedAt now
    (max_eq_left (by rw [callNow_val]; exact hClk : s.host.now.val ≤ (callNow now).val)).symm
  obtain ⟨es, final, reached, quiet, -, -, timed, -⟩ :=
    atSt.timed_tail hClk (.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ran)) (IpLayerTop.expire_groups ran) ended.readied
  exact ⟨post, es, final, ran, reached, quiet, timed⟩

/-- `Ip.expire` keeps the relation, and every event it logs is quiet. -/
theorem ipNativeUnifiedRel_expireAt_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (clock : s.host.now.val ≤ callTime now) :
    ∃ s' es, Ip.expire (ipMem im) s now = ok s' ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, reached⟩, tail⟩ := rel
  obtain ⟨s', es, st', ran, after, quiet, -⟩ := ipNativeUnifiedAt_expire now reached clock
  exact ⟨s', es, ran, .step tail ⟨c, e4, e6, r4, r6, st', after⟩ quiet⟩

theorem ipNativeUnifiedRel_expireAt
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (clock : s.host.now.val ≤ callTime now) :
    ∃ s' es, Ip.expire (ipMem im) s now = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h := by
  obtain ⟨s', es, ran, after, _⟩ := ipNativeUnifiedRel_expireAt_quiet (apart := True) now ⟨rel, .refl⟩ clock
  exact ⟨s', es, ran, after⟩

/-- The same of a call that returned, with the clock it left and its quiet events, at the clock of the call. -/
theorem ipNativeUnifiedRel_expired
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s s' : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {now : U64}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (clock : s.host.now.val ≤ callTime now)
    (ran : Ip.expire (ipMem im) s now = ok s') :
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧ s'.host.now.val ≤ callTime now ∧
      (∀ e ∈ es, IpEvQuiet apart e) ∧
      (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).At ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) es := by
  obtain ⟨c, e4, e6, r4, r6, st, reached⟩ := rel
  obtain ⟨_, es, st', again, after, quiet, timed⟩ := ipNativeUnifiedAt_expire now reached clock
  cases Library.ok_inj (again.symm.trans ran)
  exact ⟨es, ⟨c, e4, e6, r4, r6, st', after⟩, (ip_expire_keeps ran clock (Nat.le_refl _)).1, quiet, timed⟩


end StackGlue.Poll

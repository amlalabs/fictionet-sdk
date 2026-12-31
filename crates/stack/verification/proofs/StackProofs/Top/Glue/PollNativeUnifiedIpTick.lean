import StackProofs.Top.Glue.PollNativeUnifiedIpRouted
import StackProofs.Top.Glue.PollNativeUnifiedIpTimed

/-! # IP's clock moves on alone, on the unified relation -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerHost IpLayerTop
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

/-- `Host::set_now` at a time not before IP's clock keeps the relation, by quiet events at the time of the call. -/
theorem ipNativeUnifiedRel_ticked {im : IpMemory} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop} {s : StackDriven.IpState im}
    {l : List IpNativeRoutedEv} {h : List IpEv} {now : U64} {host}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (clock : s.host.now.val ≤ callTime now)
    (run : Host.set_now (ipMem im) s.host now = ok host) :
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor { s with host } (l ++ es) h ∧ (∀ e ∈ es, IpEvQuiet apart e) ∧
      (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).At ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) es := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  have forward : s.host.now.val ≤ (callNow now).val := by rwa [callNow_val]
  cases Library.ok_inj ((set_now_route_cache_eq_of_le (ipMem im) s.host now forward).symm.trans run)
  obtain ⟨es, last, reached, quiet, -, -, timed, -⟩ :=
    atSt.timed_tail clock (.of (set_now_reads StackDriven.ipMem_laws run)) (local_groups (.ticks run))
      (.still (atSt.routedAt.set_now run) (IpLayerId4.hostIds_idle rfl forward) rfl (.inr rfl))
  exact ⟨es, ⟨_, _, _, _, _, last, reached⟩, quiet, timed⟩

#print axioms ipNativeUnifiedRel_ticked

end StackGlue.Poll

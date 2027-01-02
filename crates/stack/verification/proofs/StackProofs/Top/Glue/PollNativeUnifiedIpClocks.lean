import IpLayer.Top.Settings.Time
import StackProofs.Top.Glue.PollNativeUnifiedIpTimed

/-! # IP's clock between two frames, on the unified relation -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerHost IpLayerTop
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

/-- `Host::set_now` and then `Host::settle_owed` at one time not before IP's clock keep the relation, by quiet events at
that time, and leave IP ready for a packet of a transport. -/
theorem ipNativeUnifiedRel_clocks {im : IpMemory} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop} {s : StackDriven.IpState im}
    {l : List IpNativeRoutedEv} {h : List IpEv} {now : U64} {ticked settled}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (clock : s.host.now.val ≤ now.val) (small : now.val < U64.max)
    (ticks : Host.set_now (ipMem im) s.host now = ok ticked)
    (drops : Host.settle_owed (ipMem im) ticked now = ok settled) :
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor { s with host := settled } (l ++ es) h ∧
      (∀ e ∈ es, IpEvQuiet apart e) ∧
      (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).At ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) es ∧
      settled.now = now ∧ HeadReady (ipMem im) now.val settled := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨es, _, time, after, reached, head⟩ := here.clocks clock small ticks drops
  obtain ⟨atEnd, -, quiet, -, timed⟩ := atSt.passes here counted time after
  exact ⟨es, ⟨_, _, _, _, _, _, atEnd⟩, quiet, timed, reached, head⟩

#print axioms ipNativeUnifiedRel_clocks

end StackGlue.Poll

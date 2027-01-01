import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory

/-! A notice of the link that IP answers `Done`, on the unified native IP relation. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

/-- Quiet-tail arrival clause of a notice that answers `Done` and adds quiet events. -/
theorem IpNativeUnifiedAt.notice_done_quiet
    {c₀ c c' e4₀ e4 e4' e6 e6' r4 r4' r6 r6' g4 g6 six₀ ctor l₀ s s' l h st st' now b es}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l) (hquiet : ∀ ev ∈ es, IpEvQuiet apart ev)
    (at_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) es)
    (run : (ipTakes im).arrive s now b = ok (.Done, s'))
    (next : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c' e4' e6' r4' r6' s'
      (l ++ es) (h ++ .below b :: Machines.Calls.answer .Done) st') :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now b :=
  ⟨.Done, s', run, trivial, .inl ⟨es, fun _ => ⟨⟨_, _, _, _, _, _, next⟩, htail.append hquiet⟩, ipOwnClock_at at_,
    atSt.onTime next at_, nofun, fun _ => nofun⟩⟩

/-- Quiet-tail arrival clause of a notice that answers `Done` and adds one quiet untimed event. -/
theorem IpNativeUnifiedAt.notice_arrives_quiet
    {c₀ c c' e4₀ e4 e4' e6 e6' r4 r4' r6 r6' g4 g6 six₀ ctor l₀ s s' l h st st' now b ev}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l) (hquiet : IpEvQuiet apart ev)
    (untimed : ipNativeRoutedTime c₀ ev = none)
    (run : (ipTakes im).arrive s now b = ok (.Done, s'))
    (next : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c' e4' e6' r4' r6' s'
      (l ++ [ev]) (h ++ .below b :: Machines.Calls.answer .Done) st') :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now b :=
  atSt.notice_done_quiet htail (List.forall_mem_singleton.mpr hquiet)
    (List.forall_mem_singleton.mpr fun _ timed => by cases untimed.symm.trans timed) run next

end StackGlue.Poll

import IpLayer.Top.Routed.Prepares
import StackProofs.Top.Glue.PollNativeUnifiedIpRouted
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory

/-! # A message that waits in the ring can go -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerHost IpLayerTop IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The reached native prepare call can service an arrival's pending owed
frame, after the native release call when the link is holding it back. -/
theorem IpNativeUnifiedAt.waiting_of_leftOwed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clock : s.host.now.val ≤ callTime now)
    (left : LeftOwed (ipMem im) s.host (callNow now)) :
    OwesPrepare (ipTakes im) s now ∨ HeldBack (ipTakes im) s now := by
  have openOwes {state : StackDriven.IpState im}
      (related : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 state l h st)
      (hostEq : state.host = s.host)
      (deadline : state.deferred_at = core.num.U64.MAX) (retry : state.retry = none) :
      OwesPrepare (ipTakes im) state now := by
    obtain ⟨out, s3, _, _, ran, prepared⟩ := related.routedAt.prepares (now := now) (call := callNow now)
        (max_eq_left (by rw [hostEq, callNow_val]; exact clock)).symm
    cases out with
    | none => exact (prepared.goes (by rw [callNow_val, U64.max_eq]; omega) deadline retry
      (prepared.left (by rw [hostEq]; exact left)) rfl).elim
    | some hdr => exact ⟨hdr, s3, ran⟩
  by_cases openLink : s.deferred_at = core.num.U64.MAX ∧ s.retry = none
  · exact Or.inl (openOwes atSt rfl openLink.1 openLink.2)
  · let cleared := { s with deferred_at := core.num.U64.MAX, retry := none }
    have inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 cleared st.q :=
      atSt.inv.with_retry _ _
    have related : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 cleared l h st :=
      { atSt with inv := inv }
    exact Or.inr ⟨cleared, IpEffect.ip_unblocked_effect (ipMem im) s,
      openOwes related rfl rfl rfl⟩

end StackGlue.Poll

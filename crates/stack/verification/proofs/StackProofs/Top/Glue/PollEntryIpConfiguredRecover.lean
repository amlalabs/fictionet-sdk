import IpLayer.Lemmas.Queue.Pop
import IpLayer.Lemmas.Queue.Front
import StackProofs.Top.Glue.PollEntryIpConfiguredInv

/-! The ordinary IP operations on `IpConfiguredControlAt`: next-hop lookups with static routes, `pull` and
`wake`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section OrdinaryOperations

variable {im : IpMemory}

namespace IpConfiguredControlAt

variable {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {ip : StackDriven.IpState im} {g₂ : List IpConfigEv} {h₂ : List IpControlEv} {q : Whole.State}

/-- Native `ipTakes.pull` step on `IpConfiguredControlAt`. -/
theorem pull_step
    (live : IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip g₂ h₂ q) (now : U64) :
    (StackDriven.Prepare.ipTakes im).pull ip now = ok (.Nothing, ip) ∧
    IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip g₂ h₂ q :=
  ⟨IpLayerSend.pull_spec (StackEffect.Tx.ipMem im) ip now, live⟩

/-- Native `Ip.wake` step on `IpConfiguredControlAt`: returns exact `WakePost`
unconditionally, honoring nonempty routes, live IPv4/IPv6 owed ICMP, and live
IPv4/IPv6 reassemblies. -/
theorem wake_step
    (live : IpConfiguredControlAt hosts ctor c e4 e6 r4 r6 g4 g6 ip g₂ h₂ q) :
    ∃ w : U64, WakePost (StackEffect.Tx.ipMem im) ip q w := by
  obtain ⟨rCfg, hReasm⟩ := live.inv.reasm
  obtain ⟨_, hiff, _⟩ := reasm_wake_spec (StackEffect.Tx.ipMem im) rCfg ip.reasm q.reasm hReasm
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨w, hw_ok, hrun⟩ := IpEffect.ip_wake_effect (StackEffect.Tx.ipMem im) ip (Or.inr ⟨⟨_, rfl⟩, _, rfl⟩)
    live.inv.owed
  refine ⟨w, {
    wake_eq := hw_ok, effect := hrun
    owed_zero := hrun.owed
    owed_deferred := hrun.deferred_le
    want_zero := fun h0 => by
      have hw0 : ip.host.want_wake.val = 0 := by rw [h0]; rfl
      have := hrun.bounded; rw [hw0] at this; omega
    le_earliest := hrun.le_earliest
    max_idle := fun hnil hwmax => by
      have hw := hrun.bounded; rw [hwmax] at hw
      have h1 : ip.host.want_wake.val ≤ U64.max := by scalar_tac
      have h2 : ip.reasm.earliest.val ≤ U64.max := by scalar_tac
      exact ⟨hiff.mpr (by omega), UScalar.eq_of_val_eq (by rw [hmax64]; omega)⟩ }⟩

end IpConfiguredControlAt

end OrdinaryOperations

#print axioms IpConfiguredControlAt.pull_step
#print axioms IpConfiguredControlAt.wake_step
end StackGlue.Poll

import IpLayer.Lemmas.Id4.IdsOwe
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.IpRelCore
import IpLayer.Step.Send

/-! Preserve the ordinary IP relation across a one-way acquisition command. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open Machines.Calls
open FictionetSpec.Ip.Host
open RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

/-- The native acquisition write appends one command to the layer history and one
    event to the IP host log. It uses the existing clock and emits no answer. -/
theorem ipRelHosts_set_acquiring4
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEv}
    (live : IpRelHosts mem hosts c₀ e4 g4 g6 ct ip log calls)
    (enabled : Bool) :
    ∃ written, Ip.set_acquiring4 mem ip enabled = ok written ∧
      IpRelHosts mem hosts c₀ e4 g4 g6 ct written
        (log ++ [.setAcquiring4 enabled]) (calls ++ [.above (.call (.acquiring enabled))]) := by
  obtain ⟨c, e6, cfg, q, live⟩ := live
  obtain ⟨written, q', post⟩ := IpLayerSend.set_acquiring4_spec mem c e4 e6 g4 g6 ip q live.inv enabled
  have next : q' = { q with acquiring4 := enabled } := post.step
  have sameClock : written.host.now = ip.host.now := by
    have native := post.set_eq
    unfold Ip.set_acquiring4 at native
    split at native <;> rw [← Library.ok_inj native]
  obtain ⟨runs, host⟩ := live.snoc post.step (by simp [Whole.Ev.Reconfig]) (by simp [Whole.Ev.SetsHost])
    (.kept rfl post.ident4_eq sameClock)
  have kept := kept_step
    (xs := [.above (.call (.acquiring enabled))])
    (runs.runs) live.kept
    (by simp [tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [tookAbove, ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [ups, Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [downs, Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
  refine ⟨written, post.set_eq, c, e6, cfg, q', ⟨⟨runs, host, post.inv, ?_, kept, ?_⟩, ?_⟩⟩
  · rw [next]
    exact live.v6_entries
  · rw [sameClock, live.now_eq, latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
  · rw [next, sameClock]
    exact live.aged

#print axioms ipRelHosts_set_acquiring4

end IpLayerTop

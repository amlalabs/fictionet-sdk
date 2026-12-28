import IpLayer.Lemmas.Queue.Pop
import IpLayer.Step.Expire
import IpLayer.Top.Routed.Prepares

/-! # What IP has left to do falls with each frame that leaves

`ipBurst` counts the reassemblies that can end and the frames owed. `prepare` does not raise it, and a frame that `emit`
writes or `unsent` drops lowers it. On a host with any static routes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerExpire IpLayerQueue Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config} {h : Hosted} {now : U64}
  {s s' s'' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}
  {o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
  {unit : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}

private theorem RoutedAt.prepare_owes (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s')) :
    ipBurst mem s' ≤ ipBurst mem s ∧ ∃ owed, Owes mem s'.host.icmp owed ∧ (o ≠ none → owed ≠ []) := by
  obtain ⟨_, _, _, _, ran, prepared⟩ := at_.prepares forward
  cases Library.ok_inj (ran.symm.trans run)
  refine ⟨?_, _, prepared.at_.inv.owed, mt prepared.offers⟩
  unfold ipBurst
  rw [prepared.at_.inv.owed.framesOwed, at_.inv.owed.framesOwed]
  exact prepared.work

theorem RoutedAt.prepare_burst (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s')) :
    ipBurst mem s' ≤ ipBurst mem s :=
  (at_.prepare_owes forward run).1

/-- The frame that was offered leaves the queue. -/
private theorem RoutedAt.popped_burst (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (some unit, s'))
    (pop : s'.host.icmp.len ≠ 0#usize → icmp.Icmp.pop mem s'.host.icmp = ok s''.host.icmp)
    (table : s''.reasm = s'.reasm) :
    ipBurst mem s'' < ipBurst mem s := by
  obtain ⟨le, owed, owes, some_⟩ := at_.prepare_owes forward run
  obtain ⟨f, rest, rfl⟩ := List.exists_cons_of_ne_nil (some_ nofun)
  obtain ⟨_, popped⟩ := pop_spec mem at_.inv.memLaws _ f rest owes
  have after := popped.owes
  have some_ : s'.host.icmp.len ≠ 0#usize :=
      fun none_ => List.cons_ne_nil f rest (owes.nil_iff.mpr (congrArg UScalar.val none_))
  rw [← Library.ok_inj ((pop some_).symm.trans popped.run)] at after
  refine Nat.lt_of_lt_of_le ?_ le
  unfold ipBurst activeSlots
  rw [table, after.framesOwed, owes.framesOwed, List.length_cons]
  omega

theorem RoutedAt.emit_burst {out out' : Slice U8} (at_ : RoutedAt mem c₀ h s st)
    (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (some unit, s'))
    (emit : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s' now out = ok (s'', out')) :
    ipBurst mem s'' < ipBurst mem s := by
  obtain ⟨⟨_, _⟩, tick, emit⟩ := Library.bind_ok_inv emit
  iterate 2 obtain ⟨_, -, emit⟩ := Library.bind_ok_inv emit
  obtain ⟨⟨_, _⟩, pop, emit⟩ := Library.bind_ok_inv emit
  cases Library.ok_inj emit
  cases Library.ok_inj ((IpLayerHost.host_tick_spec mem s'.host now).symm.trans tick)
  refine at_.popped_burst forward run (fun some_ => ?_) rfl
  unfold icmp.Icmp.pop_into at pop
  rw [ite_eq_right some_] at pop
  iterate 4 obtain ⟨_, -, pop⟩ := Library.bind_ok_inv pop
  obtain ⟨_, popped, pop⟩ := Library.bind_ok_inv pop
  cases Library.ok_inj pop
  exact popped

theorem RoutedAt.unsent_burst {why : fictionet_interface_datagrams.SendRefusal} (at_ : RoutedAt mem c₀ h s st)
    (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (some unit, s'))
    (unsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s' now why = ok s'') :
    ipBurst mem s'' < ipBurst mem s := by
  obtain ⟨_, pop, unsent⟩ := Library.bind_ok_inv unsent
  cases Library.ok_inj unsent
  exact at_.popped_burst forward run (fun _ => pop) rfl

#print axioms RoutedAt.prepare_burst
#print axioms RoutedAt.emit_burst
#print axioms RoutedAt.unsent_burst

end IpLayerTop

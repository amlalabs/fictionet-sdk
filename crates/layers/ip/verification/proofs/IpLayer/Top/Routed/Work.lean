import IpLayer.Step.Expire
import IpLayer.Top.FrameGone
import IpLayer.Top.ReasmKept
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
private theorem RoutedAt.gone_burst {left : List StackBoundary.Frame → List StackBoundary.Frame} (at_ : RoutedAt mem c₀ h s st)
    (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (some unit, s'))
    (gone : ∀ {frames}, Owes mem s'.host.icmp frames → Owes mem s''.host.icmp (left frames))
    (fewer : ∀ frames, (left frames).length ≤ frames.tail.length) (table : s''.reasm = s'.reasm) :
    ipBurst mem s'' < ipBurst mem s := by
  obtain ⟨le, owed, owes, some_⟩ := at_.prepare_owes forward run
  have := List.length_pos_of_ne_nil (some_ nofun)
  have := fewer owed
  rw [List.length_tail] at this
  refine Nat.lt_of_lt_of_le ?_ le
  unfold ipBurst activeSlots
  rw [table, (gone owes).framesOwed, owes.framesOwed]
  omega

theorem RoutedAt.emit_burst {out out' : Slice U8} (at_ : RoutedAt mem c₀ h s st)
    (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (some unit, s'))
    (emit : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s' now out = ok (s'', out')) :
    ipBurst mem s'' < ipBurst mem s :=
  at_.gone_burst forward run (fun owes => (emit_owes at_.inv.memLaws owes emit).1) (fun _ => le_rfl) (emit_reasm emit)

theorem RoutedAt.unsent_burst {why : fictionet_interface_datagrams.SendRefusal} (at_ : RoutedAt mem c₀ h s st)
    (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (some unit, s'))
    (unsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s' now why = ok s'') :
    ipBurst mem s'' < ipBurst mem s :=
  at_.gone_burst forward run (fun owes => (unsent_owes owes unsent).1) (fun _ => (List.dropWhile_sublist _).length_le)
    (unsent_reasm unsent)

#print axioms RoutedAt.prepare_burst
#print axioms RoutedAt.emit_burst
#print axioms RoutedAt.unsent_burst

end IpLayerTop

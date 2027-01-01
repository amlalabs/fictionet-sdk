import IpLayer.Lemmas.Multicast.Reports
import IpLayer.Lemmas.PrepareMoves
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
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now = ok (o, s')) :
    ipBurst mem s' ≤ ipBurst mem s ∧ (∃ owed, Owes mem s'.host.icmp owed) ∧ (o ≠ none → ¬ IpEffect.OwesNone s'.host) := by
  obtain ⟨_, _, _, _, ran, prepared⟩ := at_.prepares (max_eq_left forward).symm
  cases Library.ok_inj (ran.symm.trans run)
  refine ⟨?_, ⟨_, prepared.at_.inv.owed⟩, mt prepared.offers⟩
  have reports := prepare_reports at_.inv.memLaws run
  unfold ipBurst
  rw [prepared.at_.inv.owed.framesOwed, at_.inv.owed.framesOwed, reports]
  exact Nat.add_le_add_right prepared.work _

theorem RoutedAt.prepare_burst (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now = ok (o, s')) :
    ipBurst mem s' ≤ ipBurst mem s :=
  (at_.prepare_owes forward run).1

/-- The packet that was offered, a report or a frame, is owed no more. -/
private theorem RoutedAt.gone_burst {left : List StackBoundary.Frame → List StackBoundary.Frame} (at_ : RoutedAt mem c₀ h s st)
    (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now = ok (some unit, s'))
    (report : IpEffect.FrontGone s'.host s''.host)
    (gone : ∀ {frames}, s'.host.reports.len = 0#usize → Owes mem s'.host.icmp frames → Owes mem s''.host.icmp (left frames))
    (fewer : ∀ frames, (left frames).length ≤ frames.tail.length) (table : s''.reasm = s'.reasm) :
    ipBurst mem s'' < ipBurst mem s := by
  obtain ⟨le, ⟨owed, owes⟩, some_⟩ := at_.prepare_owes forward run
  refine Nat.lt_of_lt_of_le ?_ le
  unfold ipBurst activeSlots
  rw [table]
  rcases report with ⟨due, dropped, kept⟩ | ⟨none_, kept⟩
  · have less := Library.usize_saturating_sub_val s'.host.reports.len 1#usize
    rw [kept, IpLayerMulticast.drop_first_len dropped]
    scalar_tac
  · have := List.length_pos_of_ne_nil (mt (owes.none_iff none_).mpr (some_ nofun))
    have := fewer owed
    rw [List.length_tail] at this
    rw [(gone none_ owes).framesOwed, owes.framesOwed, kept]
    omega

theorem RoutedAt.emit_burst {out out' : Slice U8} (at_ : RoutedAt mem c₀ h s st)
    (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now = ok (some unit, s'))
    (emit : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem s' now out = ok (s'', out')) :
    ipBurst mem s'' < ipBurst mem s :=
  at_.gone_burst forward run (IpEffect.emit_gone emit) (fun quiet owes => (emit_owes at_.inv.memLaws quiet owes emit).2.2)
    (fun _ => le_rfl) (emit_reasm emit)

theorem RoutedAt.unsent_burst {why : fictionet_interface_datagrams.SendRefusal} (at_ : RoutedAt mem c₀ h s st)
    (forward : s.host.now.val ≤ (callNow now).val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now = ok (some unit, s'))
    (unsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem s' now why = ok s'') :
    ipBurst mem s'' < ipBurst mem s :=
  at_.gone_burst forward run (IpEffect.unsent_gone unsent) (fun quiet owes => (unsent_owes quiet owes unsent).2)
    (fun _ => (List.dropWhile_sublist _).length_le) (unsent_reasm unsent)

#print axioms RoutedAt.prepare_burst
#print axioms RoutedAt.emit_burst
#print axioms RoutedAt.unsent_burst

end IpLayerTop

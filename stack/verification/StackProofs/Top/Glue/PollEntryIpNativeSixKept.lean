import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Top.Arrive.Packet

/-! A packet, a refusal or a release leaves the IPv6 address table of the IP host alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section SixKept

variable {R MB : Usize}

private theorem keeps_six {s s' : StackDriven.IpState R MB}
    (kept : s' = withSixLimIp s' s.host.six s.host.address_limits) : s'.host.six = s.host.six :=
  congrArg (fun ip => ip.host.six) kept

/-- Only the link's report on an address and its parameters change the table. -/
theorem ip_arrive_keeps_six {s s' : StackDriven.IpState R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (other : match below with | .Address _ | .Parameters _ => False | _ => True)
    (run : (ipTakes R MB).arrive s now below = ok (a, s')) : s'.host.six = s.host.six := by
  cases below with
  | Address _ => exact other.elim
  | Parameters _ => exact other.elim
  | Packet _ => exact (IpLayerTop.arrive_packet StackDriven.ipMem_laws run).2
  | Unreachable _ =>
    dsimp only [ipTakes] at run
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at run
    obtain ⟨clock, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨dropped, drop, run⟩ := Library.bind_ok_inv run
    obtain ⟨cleared, lower, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    have table : dropped.host.six = s.host.six := by
      unfold Ip.unreachable at drop
      iterate 2 obtain ⟨_, -, drop⟩ := Library.bind_ok_inv drop
      split at drop <;> (cases Library.ok_inj drop; rfl)
    rcases IpEffect.ip_lower_progress_effect (ipMem R MB) dropped with kept | reset
    · cases Library.ok_inj (kept.symm.trans lower); exact table
    · cases Library.ok_inj (reset.symm.trans lower); exact table

theorem ip_refused_keeps_six {s s' : StackDriven.IpState R MB} {now : U64} {why}
    (run : (ipTakes R MB).refused s now why = ok s') : s'.host.six = s.host.six := by
  have frame := ip_takes_refused_sixLim (ipMem R MB) s now why s.host.six s.host.address_limits
  change (ipTakes R MB).refused s now why = Std.bind ((ipTakes R MB).refused s now why) _ at frame
  rw [run, Std.bind_ok, ok.injEq] at frame
  exact keeps_six frame

theorem ip_release_keeps_six {s s' : StackDriven.IpState R MB} {now : U64} {refused}
    (run : (ipTakes R MB).HoldsInst.release s now refused = ok s') : s'.host.six = s.host.six := by
  have frame := ip_release_sixLim (ipMem R MB) s now refused s.host.six s.host.address_limits
  change (ipTakes R MB).HoldsInst.release s now refused =
    Std.bind ((ipTakes R MB).HoldsInst.release s now refused) _ at frame
  rw [run, Std.bind_ok, ok.injEq] at frame
  exact keeps_six frame

end SixKept

#print axioms ip_arrive_keeps_six
#print axioms ip_refused_keeps_six
#print axioms ip_release_keeps_six

end StackGlue.Poll

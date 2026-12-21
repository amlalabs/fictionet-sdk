import StackProofs.Top.Glue.PollEntryIpNativeCapSixFrame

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

/-- Setting the route clock on arrival leaves the IPv6 address table alone. -/
private theorem clock_keeps_six {host start : StackDifftest.StackHost R MB} {clock : U64} {routes : Bool}
    (set : (if routes = true then Host.set_now (ipMem R MB) start clock else ok start) = ok host) :
    host.six = start.six := by
  split at set
  · have frame := host_set_now_sixLim (ipMem R MB) start clock start.six start.address_limits
    change Host.set_now (ipMem R MB) start clock = _ at frame
    rw [set, Std.bind_ok, ok.injEq] at frame
    exact congrArg (fun h => h.six) frame
  · cases Library.ok_inj set; rfl

/-- Only the link's report on an address and its parameters change the table. -/
theorem ip_arrive_keeps_six {s s' : StackDriven.IpState R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (other : match below with | .Address _ | .Parameters _ => False | _ => True)
    (run : (ipTakes R MB).arrive s now below = ok (a, s')) : s'.host.six = s.host.six := by
  dsimp only [ipTakes] at run
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at run
  obtain ⟨clock, -, run⟩ := Library.bind_ok_inv run
  cases below with
  | Address _ => exact other.elim
  | Parameters _ => exact other.elim
  | Packet packet =>
    cases packet with
    | Failure _ => cases (Library.ok_pair_inj run).2; rfl
    | Ipv4 bytes link =>
      dsimp only at run
      obtain ⟨host, set, run⟩ := Library.bind_ok_inv run
      have table : host.six = s.host.six := clock_keeps_six set
      have frame := v4_arrive_sixLim (ipMem R MB) { s with host := host } clock link bytes host.six host.address_limits
      change v4.arrive (ipMem R MB) { s with host := host } clock link bytes = _ at frame
      rw [run, Std.bind_ok, ok.injEq] at frame
      exact (congrArg (fun ip => ip.host.six) (Prod.mk.inj frame).2).trans table
    | Ipv6 bytes _ =>
      dsimp only at run
      obtain ⟨host, set, run⟩ := Library.bind_ok_inv run
      obtain ⟨link, -, run⟩ := Library.bind_ok_inv run
      have table : host.six = s.host.six := clock_keeps_six set
      have frame := v6_arrive_sixLim (ipMem R MB) { s with host := host } clock link bytes host.six host.address_limits
      change v6.arrive (ipMem R MB) { s with host := host } clock link bytes = _ at frame
      rw [run, Std.bind_ok, ok.injEq] at frame
      exact (congrArg (fun ip => ip.host.six) (Prod.mk.inj frame).2).trans table
  | Unreachable _ =>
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

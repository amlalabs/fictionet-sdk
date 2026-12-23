import IpLayer.Effect.Configured
import IpLayer.Effect.HostNew
import IpLayer.Effect.IcmpNew
import IpLayer.Effect.Ip.Wake
import IpLayer.Effect.New
import IpLayer.Lemmas.NativeApply6Owed

/-! # An IP with nothing to wait for

`Idle` is an IP that owes no ICMP message and whose timers are all off. Its wake is "never". A new
IP is idle, and configuring one keeps it idle. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Nothing owed, and no timer runs. -/
structure Idle (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  icmp : s.host.icmp.len = 0#usize
  identification : s.host.ident4_wake = 0#u64
  resolution : s.host.want_wake = core.num.U64.MAX
  reassembly : s.reasm.earliest = core.num.U64.MAX

namespace Idle

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem wake (idle : Idle s) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok core.num.U64.MAX := by
  obtain ⟨w, run, value⟩ := IpEffect.ip_wake_quiet mem s (congrArg UScalar.val idle.icmp)
  have none_ : IpEffect.identificationWake s.host.ident4_wake = U64.max := by rw [idle.identification]; rfl
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  rw [none_, idle.resolution, idle.reassembly, top, Nat.min_self, Nat.min_self] at value
  rw [run, UScalar.eq_of_val_eq (value.trans top.symm)]

theorem of_new {config : Config} {limits : memory.Limits} {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Ip.new mem config limits arenas = ok (some s)) : Idle s := by
  cases (IpEffect.ip_new_effect mem _ _ _ _).mp run with
  | created _ _ _ icmpNew hostNew reasmNew hostEq reasmEq =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect mem _ _ _ _ _ _ _ _).mp hostNew
    obtain ⟨_, owed⟩ := (IpEffect.icmp_new_effect mem _ _ _ _).mp icmpNew
    have off : s.reasm.earliest = core.num.U64.MAX := by
      rw [reasmEq]
      unfold reasm.Reassembly.new at reasmNew
      obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
      obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
      obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
      rw [← Result.ok_injective reasmNew]
    refine ⟨?_, ?_, ?_, off⟩ <;> rw [hostEq, host.outEq] <;> simp [IpEffect.hostNewState, owed.lenEq]

theorem configured (idle : Idle s) (run : Ip.configured mem s = ok out) : Idle out := by
  obtain ⟨_, run⟩ := IpEffect.configured_to_run mem s out run
  rw [run.outEq]
  exact ⟨idle.icmp, idle.identification, idle.resolution, idle.reassembly⟩

theorem configure6 (idle : Idle s) {now : U64} {addrs : Slice Cidr6} {gateway : U128}
    (run : Ip.configure6 mem s now addrs gateway = ok out) : Idle out := by
  obtain ⟨_, _, _, run⟩ := (IpLayerSix.configure6_stages mem).mp run
  obtain ⟨preferred, installed, rechecked, prefers, installs, recheck, rfl⟩ := (IpLayerSix.apply6_stages mem).mp run
  have first := IpLayerDropTo.native_hold6_address_frame mem prefers
  have second := IpLayerDropTo.native_hold6_address_frame mem installs
  rw [first] at second
  have empty : installed.icmp.len = 0#usize := by rw [second]; exact idle.icmp
  simp only [empty, ↓reduceIte] at recheck
  rw [recheck, second]
  exact ⟨idle.icmp, idle.identification, idle.resolution, idle.reassembly⟩

end Idle

#print axioms Idle.wake
#print axioms Idle.of_new
#print axioms Idle.configured
#print axioms Idle.configure6

end IpLayerTop

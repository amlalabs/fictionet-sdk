import IpLayer.Top.Given.Lists
import NetProofs.Lemmas.Calls.GivenList

/-! # `Net::set_ip_addrs` is the stack's `set_ip_addrs` on the user's list -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- `net` keeps one place more than the stack holds. -/
theorem one_more_addrs : ∃ holds, fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok holds ∧ (9#usize).val = holds.val + 1 :=
  ⟨8#usize, IpGiven.addr_count, rfl⟩

/-- What the stack is given: the user's cidrs, each converted, in order, cut
after nine, one more than the stack holds. -/
def givenCidrs (cidrs : Slice fictionet_net.wire.IpCidr) : Slice fictionet_layer_ip.given.GivenCidr :=
  firstOf 9#usize givenCidr cidrs

/-- As lists: the first nine entries, converted. -/
theorem givenCidrs_val (cidrs : Slice fictionet_net.wire.IpCidr) :
    (givenCidrs cidrs).val = (cidrs.val.take 9).map givenCidr :=
  firstOf_val _ _ _

/-- A list the stack can hold is given whole. -/
theorem givenCidrs_whole {cidrs : Slice fictionet_net.wire.IpCidr} (fits : cidrs.length ≤ 8) :
    (givenCidrs cidrs).val = cidrs.val.map givenCidr :=
  firstOf_whole _ (Nat.le_succ_of_le fits)

/-- The stack sees more than it holds exactly when the user gave more. -/
theorem givenCidrs_too_long (cidrs : Slice fictionet_net.wire.IpCidr) :
    8 < (givenCidrs cidrs).length ↔ 8 < cidrs.length :=
  firstOf_too_long _ _ rfl

/-- The loop returns for every list, with its first `count` entries converted
in order. -/
theorem set_ip_addrs_loop_returns (cidrs : Slice fictionet_net.wire.IpCidr)
    (list : Array fictionet_layer_ip.given.GivenCidr 9#usize) (count : Usize)
    (given : count.val ≤ cidrs.length) (room : count.val ≤ 9) :
    ∃ filled, fictionet_net.iface.InterfaceOf.set_ip_addrs_loop cidrs list count 0#usize = ok filled ∧
      filled.val.take count.val = (cidrs.val.take count.val).map givenCidr := by
  refine fill_loop cidrs givenCidr count
    (fun list at_ => fictionet_net.iface.InterfaceOf.set_ip_addrs_loop cidrs list count at_) ?_ given room list 0#usize
    (Nat.zero_le _) (by simp)
  intro list at_
  rw [fictionet_net.iface.InterfaceOf.set_ip_addrs_loop]
  simp only [given_of_eq, Std.bind_ok]

/-- The user's answer: `Ok` when the stack took the list. -/
def addrsAnswer : Bool → core.result.Result Unit fictionet_net.net.error.Error
  | true => .Ok ()
  | false => .Err .Address

/-- `Net::set_ip_addrs` runs the stack's `set_ip_addrs` on that list and nothing else. -/
theorem set_ip_addrs_eq {p : PublicProfile} (n : NetOf p) (cidrs : Slice fictionet_net.wire.IpCidr) :
    fictionet_net.net.Net.set_ip_addrs p.tcp p.udp n cidrs = (do
      let r ← iface.InterfaceOf.set_ip_addrs n.iface.core (givenCidrs cidrs)
      ok (addrsAnswer r.1, { n with iface := { core := r.2 } })) := by
  obtain ⟨filled, loop, holds⟩ := set_ip_addrs_loop_returns cidrs
    (Array.repeat 9#usize fictionet_layer_ip.given.NO_GIVEN_CIDR)
    (core.cmp.impls.OrdUsize.min (Slice.len cidrs)
      (Slice.len (Array.to_slice (Array.repeat 9#usize fictionet_layer_ip.given.NO_GIVEN_CIDR))))
    (by simp) (by simp [Array.to_slice])
  have read := read_back (by simp [Array.to_slice]) holds
  simp only [fictionet_net.net.Net.set_ip_addrs, fictionet_net.iface.InterfaceOf.set_ip_addrs, lift, Std.bind_ok, loop, read,
    core.option.Option.unwrap_or_some, Std.bind_assoc]
  congr 1
  funext ⟨took, next⟩
  cases took <;> simp [addrsAnswer, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fictionet_net.net.error.Error.Insts.CoreConvertFromAddressRefused.from]

/-- So it is one public `set_ip_addrs` with that list, whose answer the user gets. -/
theorem set_ip_addrs {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {cidrs : Slice fictionet_net.wire.IpCidr} {answer}
    (ran : fictionet_net.net.Net.set_ip_addrs p.tcp p.udp n cidrs = ok (answer, n')) :
    ∃ took next below, answer = addrsAnswer took ∧
      Leaves (before := stateOf n dev) (one (.setIpAddrs (givenCidrs cidrs) took next below)) (stateOf n' dev) := by
  rw [set_ip_addrs_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, run, rfl, rfl⟩

end NetCalls

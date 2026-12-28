import NetProofs.Lemmas.Calls.Base

/-! # `Net::set_ip_addrs` is the stack's `set_ip_addrs` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- `Net::set_ip_addrs` runs the stack's `set_ip_addrs` on the list. -/
theorem set_ip_addrs_eq {p : PublicProfile} (n : NetOf p) (cidrs : Slice fictionet_core.addresses.Cidr) :
    fictionet_net.net.Net.set_ip_addrs p.tcp p.udp n cidrs = (do
      let r ← iface.InterfaceOf.set_ip_addrs p.tcp p.udp n.iface.core cidrs n.sockets
      ok (if r.1 then .Ok () else .Err .Address, { iface := { core := r.2.1 }, sockets := r.2.2 })) := by
  simp only [fictionet_net.net.Net.set_ip_addrs, fictionet_net.iface.InterfaceOf.set_ip_addrs,
    Std.bind_assoc]
  congr 1
  funext ⟨took, next, told⟩
  cases took
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      fictionet_net.net.error.Error.Insts.CoreConvertFromAddressRefused.from]
  · simp [core.result.Result.Insts.CoreOpsTry.branch]

/-- The stack call of `net.set_ip_addrs(cidrs)` and the user's answer: `Err Address` when the stack refused the
list, `Ok ()` when it took it. -/
inductive SetIpAddrsCalls {p : PublicProfile} (cidrs : Slice fictionet_core.addresses.Cidr)
    (before : p.State) : {after : p.State} → PublicTrace p before after →
      core.result.Result Unit fictionet_net.net.error.Error → Prop
  /-- The stack refused the list. -/
  | refused (next : p.Iface) (told : p.Sockets) (below) :
      SetIpAddrsCalls cidrs before
        (one (.setIpAddrs cidrs false next told below))
        (.Err .Address)
  /-- The stack took the list. -/
  | taken (next : p.Iface) (told : p.Sockets) (below) :
      SetIpAddrsCalls cidrs before
        (one (.setIpAddrs cidrs true next told below))
        (.Ok ())

/-- Whatever `net.set_ip_addrs(cidrs)` answered, it made the one stack call of its case
and nothing else, and that call leaves the network it left. -/
theorem set_ip_addrs {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {cidrs : Slice fictionet_core.addresses.Cidr} {answer}
    (ran : fictionet_net.net.Net.set_ip_addrs p.tcp p.udp n cidrs = ok (answer, n')) :
    ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev),
      SetIpAddrsCalls cidrs (stateOf n dev) calls answer := by
  rw [set_ip_addrs_eq] at ran
  obtain ⟨⟨took, next, told⟩, below, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
  cases took with
  | false => exact ⟨_, .refused next told below⟩
  | true => exact ⟨_, .taken next told below⟩

end NetCalls

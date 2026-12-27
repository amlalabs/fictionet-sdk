import NetProofs.Lemmas.Calls.Base
import StackProofs.Effect.Time.FromMicros

/-! # `Net::set_ip_addrs` is the stack's `set_ip_addrs`, then maintenance on acceptance -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- `Net::set_ip_addrs` runs the stack's `set_ip_addrs` on the list, and when
the stack took it, `poll_maintenance` at `0` so the link's immediate address
notices reach IP. -/
theorem set_ip_addrs_eq {p : PublicProfile} (n : NetOf p) (cidrs : Slice fictionet_core.addresses.Cidr) :
    fictionet_net.net.Net.set_ip_addrs p.tcp p.udp n cidrs = (do
      let r ← iface.InterfaceOf.set_ip_addrs p.tcp p.udp n.iface.core cidrs n.sockets
      if r.1 then
        let m ← iface.InterfaceOf.poll_maintenance p.tcp p.udp r.2.1 ⟨0#i64⟩ r.2.2
        ok (.Ok (), { iface := { core := m.1 }, sockets := m.2 })
      else
        ok (.Err .Address, { iface := { core := r.2.1 }, sockets := r.2.2 })) := by
  simp only [fictionet_net.net.Net.set_ip_addrs, fictionet_net.iface.InterfaceOf.set_ip_addrs,
    Std.bind_assoc]
  congr 1
  funext ⟨took, next, told⟩
  cases took
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      fictionet_net.net.error.Error.Insts.CoreConvertFromAddressRefused.from]
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      fictionet_net.iface.InterfaceOf.poll_maintenance, StackTime.from_micros_eq, Std.bind_assoc]
    congr 1
    funext ⟨io, ss⟩
    simp

/-- The stack calls of `net.set_ip_addrs(cidrs)`, in order, and the user's answer:
on refusal, `set_ip_addrs` alone and `Err Address`; on acceptance, `set_ip_addrs`
followed by `poll_maintenance` at `0`, and `Ok ()`. -/
inductive SetIpAddrsCalls {p : PublicProfile} (cidrs : Slice fictionet_core.addresses.Cidr)
    (before : p.State) : {after : p.State} → PublicTrace p before after →
      core.result.Result Unit fictionet_net.net.error.Error → Prop
  /-- The stack refused the list. -/
  | refused (next : p.Iface) (told : p.Sockets) (below) :
      SetIpAddrsCalls cidrs before
        (one (.setIpAddrs cidrs false next told below))
        (.Err .Address)
  /-- The stack took the list, then maintenance pulled the link's immediate notices into IP. -/
  | taken (mid : p.Iface) (told : p.Sockets) (below) (next : p.Iface) (nextSockets : p.Sockets) (maint) :
      SetIpAddrsCalls cidrs before
        (.cons (.setIpAddrs cidrs true mid told below)
          (one (.pollMaintenance ⟨0#i64⟩ next nextSockets maint)))
        (.Ok ())

/-- Whatever `net.set_ip_addrs(cidrs)` answered, it made the stack calls of one
of the cases and nothing else, and they leave the network it left. -/
theorem set_ip_addrs {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {cidrs : Slice fictionet_core.addresses.Cidr} {answer}
    (ran : fictionet_net.net.Net.set_ip_addrs p.tcp p.udp n cidrs = ok (answer, n')) :
    ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev),
      SetIpAddrsCalls cidrs (stateOf n dev) calls answer := by
  rw [set_ip_addrs_eq] at ran
  obtain ⟨⟨took, mid, told⟩, below, rest⟩ := Counted.bind_ok_inv ran
  cases took with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨_, .refused mid told below⟩
  | true =>
    simp only [↓reduceIte] at rest
    obtain ⟨⟨next, nextSockets⟩, maint, rest⟩ := Counted.bind_ok_inv rest
    simp only [ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨_, .taken mid told below next nextSockets maint⟩

end NetCalls

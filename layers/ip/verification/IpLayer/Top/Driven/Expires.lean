import IpLayer.Step.Driven.ExpireRel
import IpLayer.Top.Rfc.IpRelCore

/-! # The end of the reassemblies past their deadline, for the stack

The stack calls `Ip::expire` itself where a poll stops before it asks IP for a packet. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerTop
open FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerDriven

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip::expire` at a time not before its own clock returns and keeps the relation to the hosts:
what it ends is silent, so the call history stays. -/
theorem ip_hosts_expire
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} (now : U64)
    (rel : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) (clock : s.host.now.val ≤ now.val) :
    ∃ s' es, Ip.expire mem s now = ok s' ∧ IpRelHosts mem H c₀ e4 g4 g6 ct s' (l ++ es) h := by
  obtain ⟨c, e6, gateway, core⟩ := rel
  obtain ⟨s', es, ran, after, _⟩ := ip_expire_keeps mem H c e4 e6 g4 g6 now core clock
  exact ⟨s', es, ran, c, e6, gateway, after⟩

#print axioms ip_hosts_expire

end IpLayerDriven

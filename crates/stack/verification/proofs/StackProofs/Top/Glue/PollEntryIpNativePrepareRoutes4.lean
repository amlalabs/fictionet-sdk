import StackProofs.Top.Glue.PollEntryIpNativePrepareOwed
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Top.Error4.Key
import IpLayer.Top.Routed.PathsHop
import IpLayer.Top.Error4.TimeExceeded

/-! IPv4 static-route alignment (`IpNativeStaticRoutes4Clean`, `ConfiguredHop4` ↔
`FirstHopWithStatic`) and `Expire4ReplyOk` bridge lemmas over the full `68..65535`
device MTU range (`IpNativeEvolvedInv`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepareRoutes4

variable {R MB : Usize}

/-- Condition under which live IPv4 static routes `r4` align identically with
`FirstHopWithStatic`: when `r4` is nonempty, `paths.routes` carries no stale
default-gateway IPv4 entries (only active IPv4 Redirects), and no two routes
in `r4` with the same prefix length disagree on broadcast-gateway legality.
Holds vacuously whenever `r4 = []`, and holds automatically after any
`Stack.configure` commit whose static IPv4 gateways are non-broadcast. -/
structure IpNativeStaticRoutes4Clean
    (e4 : List Cidr4) (r4 : List routes.Route4)
    (s : StackDriven.IpState R MB) (paths : HostPaths) : Prop where
  noStaleDefault : r4 ≠ [] → ∀ e ∈ paths.routes, e.key.ipv6 = false →
    ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
      e.gateway = natBytes 4 rg.val
  noBroadcastTie : ∀ r₁ ∈ r4, ∀ r₂ ∈ r4,
    r₁.prefix_len = r₂.prefix_len →
    bcastHop4 e4 r₁.gateway = true → bcastHop4 e4 r₂.gateway = true

theorem IpNativeStaticRoutes4Clean.of_empty
    (e4 : List Cidr4) (s : StackDriven.IpState R MB) (paths : HostPaths) :
    IpNativeStaticRoutes4Clean e4 [] s paths where
  noStaleDefault h := absurd rfl h
  noBroadcastTie _ hr := by cases hr

theorem IpNativeStaticRoutes4Clean.of_same_redir_routes
    {e4 : List Cidr4} {r4 : List routes.Route4}
    {s s' : StackDriven.IpState R MB} {paths paths' : HostPaths}
    (h : IpNativeStaticRoutes4Clean e4 r4 s paths)
    (hRedir : redirOf s'.host = redirOf s.host) (hRoutes : paths'.routes = paths.routes) :
    IpNativeStaticRoutes4Clean e4 r4 s' paths' where
  noStaleDefault hr4 e he hv4 := by
    rw [hRedir]; exact h.noStaleDefault hr4 e (hRoutes ▸ he) hv4
  noBroadcastTie := h.noBroadcastTie

end NativePrepareRoutes4

#print axioms IpNativeStaticRoutes4Clean.of_empty
#print axioms IpNativeStaticRoutes4Clean.of_same_redir_routes
#print axioms key4_of_carries4
end StackGlue.Poll

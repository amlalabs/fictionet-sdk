import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Top.Routed.Inv
import IpLayer.Top.Routed.Reasons6

/-! # IP's state and the state of the rules between two calls

`RoutedAt`: they agree, for a host with any static routes and any MTU. `Between` names the events that come without
a packet, and `reasmEnd` the reassembly one of them ends. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The settings, addresses, routes and groups of a host. -/
structure Hosted where
  config : Config
  addresses4 : List Cidr4
  addresses6 : Addresses6
  routes4 : List routes.Route4
  routes6 : List routes.Route6
  groups4 : List U32
  groups6 : List U128

/-- The host as the rules read it. -/
abbrev Hosted.host (h : Hosted) : HostConfig := hostOf h.config h.addresses4 h.addresses6 h.groups4 h.groups6

/-- IP's state `s` and the state `st` of the rules agree between two calls. -/
structure RoutedAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) : Prop where
  inv : RoutedInv mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 s st.q
  stored : ReasmV6Inv h.host st.q.reasm
  unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z
  host : st.hostConfig c₀ = h.host
  anyIp : st.anyIp = h.config.any_ip
  addresses4 : st.addrs4 = h.addresses4
  routes4 : st.tried4 = h.routes4
  routes6 : st.tried6 = h.routes6
  /-- The secret that picks the counters of the Identifications stays. -/
  idKey : h.config.ipv4_id_key = c₀.ipv4_id_key
  /-- With IPv4 routes, an IPv4 entry of the rules is the Redirect in force. -/
  entries4 : h.routes4 ≠ [] → ∀ e ∈ st.q.paths.routes, e.key.ipv6 = false →
    ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧ e.gateway = natBytes 4 rg.val
  /-- With IPv6 routes, the rules have no IPv6 entry. -/
  entries6 : h.routes6 ≠ [] → ∀ e ∈ st.q.paths.routes, e.key.ipv6 = false

/-- The rules and the host mark the same IPv6 addresses as duplicates. This is an inner fact: no public call answers it. The
stack reads it only for the source of a send, until `CallsAt` states the sends. -/
theorem RoutedAt.marked_duplicate {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config} {h : Hosted}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st) (address : U128) :
    (st.q.six.configured.any fun entry => decide (entry.cidr.1 = natBytes 16 address.val) && entry.duplicate) =
      h.addresses6.duplicates.any fun marked => decide (marked = address) := by
  rw [at_.inv.six.configured, IpLayerSend.configuredOf_duplicates, ← at_.inv.six.duplicates]

/-- An event at `now` that shows nothing and takes nothing in: the learned path MTUs age, a message owed no longer
fits its path, or a reassembly ends at its deadline, with its message lost or not. -/
def Between (now : Nat) : IpNativeRoutedEv → Prop
  | .orderedExpire4 at_ .. | .evolved (.normal (.refused (.ended at_ _) _)) => at_ = now
  | .evolved (.configuredReconfig6 ..) | .inHost .. => False
  | e => match e.rule with
    | some (.age at_ .., _) | some (.outTooBig at_ _, _) | some (.expireReasm4 at_ .., _)
    | some (.expireReasm6 at_ .., _) => at_ = now
    | _ => False

/-- The time and the datagram of an event that ends a reassembly at its deadline. -/
def IpEvolvedEv.reasmEnd : IpEvolvedEv → Option (Nat × Key)
  | .configuredExpire4 now k _ | .normal (.refused (.ended now k) _) => some (now, k)
  | .normal (.expireReasm4 now k _) | .normal (.expireReasm6 now k _) | .routed (.expireReasm4 now k _) ..
  | .routed (.expireReasm6 now k _) .. | .taken (.expireReasm4 now k _) .. | .taken (.expireReasm6 now k _) .. =>
      some (now, k)
  | _ => none

/-- The time and the datagram of an event that ends a reassembly at its deadline. -/
def IpNativeRoutedEv.reasmEnd : IpNativeRoutedEv → Option (Nat × Key)
  | .evolved ev => ev.reasmEnd
  | .orderedExpire4 now k _ => some (now, k)
  | _ => none

end IpLayerTop

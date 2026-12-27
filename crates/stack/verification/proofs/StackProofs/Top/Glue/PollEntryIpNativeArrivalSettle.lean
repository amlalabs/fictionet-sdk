import StackProofs.Top.Glue.PollEntryIpNativePrepareOwed

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerFrontFitting IpLayerHost IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Arrival checks pending responses at the effective call clock. The host
advances its clock only when the check removes a response. -/
structure NativeArrivalSettlePost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (host : StackHost R MB) (state : Whole.State) (events : List Whole.Ev) : Prop where
  run : Host.settle_owed (ipMem R MB) s.host now = ok host
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) events state
  timed : ∀ ev ∈ events, (Whole.wholeAnyIds4 (hostsOfConfig c c.gateway4 e4 g4 g6 q.six q.slots) ipChoices).time ev =
    some (max now.val s.host.now.val)
  ordinary : ∀ ev ∈ events, ¬ ev.Reconfig
  keepsRoutes : state.paths.routes = q.paths.routes
  keepsSix : state.six = q.six
  keepsRedirect : redirOf host = redirOf s.host
  keepsLimit : host.limit = s.host.limit
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host } state
  aged : state.aged = host.now.val
  clock_ge : s.host.now.val ≤ host.now.val
  clock_le : host.now.val ≤ max now.val s.host.now.val
  unchanged : events = [] → host = s.host ∧ state = q
  advanced : events ≠ [] → host.now.val = max now.val s.host.now.val
  dropped : events ≠ [] → host.icmp.len.val < s.host.icmp.len.val
  eventsShape : events = [] ∨ ∃ keep4 keep6 drops, drops ≠ [] ∧
    events = .age (max now.val s.host.now.val) keep4 keep6 ::
      drops.map (Whole.Ev.outTooBig (max now.val s.host.now.val))
  left : 0 < host.icmp.len.val → LeftOwed (ipMem R MB) s.host now

end StackGlue.Poll

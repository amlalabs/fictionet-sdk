import StackProofs.Top.Glue.PollNetTraceStationCallStep
import StackProofs.Top.Glue.PollNetTraceLinkStationModelWrites
import StackProofs.Top.Glue.PollNetTraceStationCallPublish

/-! # What a reached state writes after the setter

Each frame on Ethernet has the station address the Link log gives then. After a setter
that is the address it set, up to the next one, also for what was owed before the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {model : PublicModel p}

/-- After a setter, and whatever else the Link did since, the address is the one it set. -/
theorem linkAddress_since_set {c₀ : _root_.Link.Calls.Config} {l since : List LinkConfigEv}
    {address : Std.Array U8 6#usize} {individual : _root_.Link.Eth.isGroup (macOf address) = false}
    (no_other : ∀ other, .directSetAddress other ∉ since) :
    linkAddress c₀ (l ++ setAddressEv address individual :: since) = .ofMac (macOf address) individual := by
  unfold linkAddress
  rw [List.foldl_append, List.foldl_cons]
  change List.foldl _ (LinkStationAddress.ofMac (macOf address) individual) since = _
  generalize LinkStationAddress.ofMac (macOf address) individual = set
  induction since generalizing set with
  | nil => rfl
  | cons ev rest ih =>
    rw [List.foldl_cons]
    cases ev with
    | directSetAddress other => exact absurd List.mem_cons_self (no_other other)
    | _ => exact ih (fun other held => no_other other (List.mem_cons_of_mem _ held)) set

/-- The native Link has the address of its log. -/
theorem PublicReached.station_at (reached : PublicReached p state model)
    (ethernet : state.ifaceState.stack.link.medium = .Ethernet) :
    LinkAddressAt model.base.linkCfg model.linkLog state.ifaceState.stack.link := by
  have fixed := reached.lower.medium.symm.trans ethernet
  rcases reached.lower.lower with staged | still
  · exact publicStage_address_at (link := (unlimitedStack state.ifaceState.stack).link) fixed staged.link
  · exact publicRel_address_at (link := (unlimitedStack state.ifaceState.stack).link) fixed still.link

/-- The Link's own frames, by the branch that wrote them: for what it owed, what it asks, and IP's
packets. -/
theorem LinkAddressAt.publishes {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {link after : ArrayLink}
    {octets : Slice U8} (at_ : LinkAddressAt c₀ l link) (wrote : StationPublish link after octets) :
    frameSourceRead octets = (linkAddress c₀ l).hw := by
  rw [frameSourceRead, wrote.source, at_.1]

/-- The frames the stack writes for TCP itself: a plan it made, and the driver's send of it. If the send
answers true, the device was given octets with the address the log gives. -/
theorem LinkAddressAt.sends_tcp {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv}
    {stack made after : Stack p.R p.MB} {host host' : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    {sockets next : p.Sockets} {plan : tx.EthPlan} {now : time.Instant} {dev dev' : p.D}
    (at_ : LinkAddressAt c₀ l stack.link) (ethernet : stack.link.medium = .Ethernet)
    (planned : tx.Stack.prepare_tcp_eth p.tcp.fictionet_layer_tcpmemoryMemoryInst stack host =
      ok (.Emit plan, made, host'))
    (sent : iface.egress.InterfaceOf.send_tcp_eth p.driver p.tcp p.udp made sockets plan now dev =
      ok (true, after, next, dev')) :
    ∃ octets back, p.driver.send (back (some octets)) = ok dev' ∧
      (∃ buffer, iface.egress.lent p.driver dev now plan.frame_len = ok (some buffer, back) ∧
        tx.Stack.emit_tcp_eth p.tcp.fictionet_layer_tcpmemoryMemoryInst made sockets.tcp.host plan buffer =
          ok (after, next.tcp.host, octets)) ∧
      frameSourceRead octets = (linkAddress c₀ l).hw := by
  obtain ⟨fits, address, medium⟩ := prepare_tcp_eth_plan planned
  obtain ⟨buffer, octets, back, lent, wrote, gave, source⟩ :=
    send_tcp_eth_source (medium.trans ethernet) fits sent
  exact ⟨octets, back, gave, ⟨buffer, lent, wrote⟩, by rw [frameSourceRead, source, address, at_.1]⟩

#print axioms linkAddress_since_set
#print axioms PublicReached.station_at
#print axioms LinkAddressAt.publishes
#print axioms LinkAddressAt.sends_tcp

end StackGlue.Poll

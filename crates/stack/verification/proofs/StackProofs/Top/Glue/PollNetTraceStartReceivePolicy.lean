import LinkLayer.Top.Form.StartTick
import StackProofs.Effect.Time.MaxInstantMs
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive

/-! The initial native clocks and receive policy, before the first poll. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

/-- Construction starts with the default receive limit and coherent clocks on either medium. -/
theorem initial_iface_receive_policy {im : IpMemory} {ipArenas : im.Arenas} {D : Type}
    {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : time.Instant} {fresh : ifaceOn! lm im}
    (initial : InitialIfaceFacts arenas ipArenas driver address sources ipv4Ids dev now fresh dev') :
    fresh.stack.link.receive_limit = core.num.Usize.MAX ∧ LowerStackReady fresh.stack := by
  obtain ⟨_, medium, linkAddr, _, link, _, _, _, _, _, newLink, advanced,
    _, _, _, _, _, _, _, _, _, ipClock⟩ := initial.readback
  have ⟨receiveLimit, linkClock⟩ : link.receive_limit = core.num.Usize.MAX ∧ link.now = 0#u64 := by
    match LinkEffect.link_new_to_run lm.mem _
        arenas medium linkAddr sources fresh.cx.device_ip_mtu (some link) newLink with
    | .created (fields := fields) .. => exact ⟨fields.receiveLimitEq, fields.nowEq⟩
  refine ⟨?_, initial.ifaceInvariants.linkDue, ?_, ?_⟩
  · rw [advanced]
    exact receiveLimit
  · rw [advanced]
    change (LinkEffect.advancedNow link.now fresh.stack.last_now).val ≤ fresh.stack.last_now.val
    rw [LinkEffect.advancedNow_val, linkClock]
    change max (min _ _) 0 ≤ _
    omega
  · rw [ipClock]
    exact Nat.zero_le _

/-- No neighbour row has sent an ARP request when the interface is constructed. -/
theorem initial_iface_no_arp_request {im : IpMemory} {ipArenas : im.Arenas} {D : Type}
    {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : time.Instant} {fresh : ifaceOn! lm im}
    (initial : InitialIfaceFacts arenas ipArenas driver address sources ipv4Ids dev now fresh dev') :
    ∀ row ∈ fresh.stack.link.neighbours.val, row.asked = .Never := by
  obtain ⟨_, medium, linkAddr, _, link, _, _, _, _, _, newLink, advanced, _⟩ := initial.readback
  intro row member
  rw [advanced] at member
  change row ∈ link.neighbours.val at member
  exact LinkLayerForm.new_no_arp_request _ arenas medium linkAddr sources _ link newLink row member

/-- Link's clock starts at the interface's. -/
theorem link_now_of_made {im : IpMemory} {ipArenas : im.Arenas} {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : time.Instant} {fresh : ifaceOn! lm im}
    (initial : InitialIfaceFacts arenas ipArenas driver address sources ipv4Ids dev now fresh dev') :
    fresh.stack.link.now.val = fresh.stack.last_now.val := by
  obtain ⟨_, medium, linkAddr, _, link, _, _, _, _, _, newLink, advanced, _⟩ := initial.readback
  have linkClock : link.now = 0#u64 := by
    match LinkEffect.link_new_to_run lm.mem _
        arenas medium linkAddr sources fresh.cx.device_ip_mtu (some link) newLink with
    | .created (fields := fields) .. => exact fields.nowEq
  have few : fresh.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := initial.ifaceInvariants.lastNowLeMax
  rw [StackTime.max_instant_ms_eq] at few
  change _ ≤ 9223372036854775 at few
  have most := U64.max_eq
  rw [advanced]
  change (LinkEffect.advancedNow link.now fresh.stack.last_now).val = fresh.stack.last_now.val
  rw [LinkEffect.advancedNow_val, linkClock]
  change max (min _ _) 0 = _
  omega

/-- Applying the builder's receive-limit setter keeps the literal interface and clocks after
restoring the constructor's default limit in the comparison interface. -/
theorem new_iface_with_receive_policy {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type}
    {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {fresh : ifaceOn! lm im}
    {limited : stackOn! lm im} {limit : Usize}
    (newIface : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address sources ports ipv4Ids packetBytes dev now =
      ok (some fresh, dev'))
    (setLimit : Stack.set_receive_limit lm.mem im.mem fresh.stack limit = ok limited) :
    let actual := { fresh with stack := limited }
    actual.stack.link.receive_limit = limit ∧
      withReceiveLimit actual core.num.Usize.MAX = fresh ∧
      LowerStackReady actual.stack ∧ InitialIfaceFacts arenas ipArenas driver address sources ipv4Ids dev now fresh dev' := by
  have facts := iface_new_initial_facts driver address sources ports ipv4Ids dev dev' now fresh newIface
  obtain ⟨defaultLimit, ready⟩ := initial_iface_receive_policy facts
  unfold Stack.set_receive_limit fictionet_layer_link.Link.set_receive_limit at setLimit
  simp only [Std.bind_ok] at setLimit
  obtain rfl := (Library.ok_inj setLimit).symm
  refine ⟨rfl, ?_, ⟨ready.linkDue, ready.linkClock, ready.ipClock⟩, facts⟩
  cases fresh with
  | mk clock context changed turns stack =>
    cases stack
    rename_i link ip turn
    cases link
    simp only at defaultLimit
    rw [← defaultLimit]

#print axioms initial_iface_receive_policy
#print axioms initial_iface_no_arp_request
#print axioms new_iface_with_receive_policy

end StackGlue.Poll

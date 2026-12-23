import StackProofs.Top.Accept.InForceCalls

/-! # A network starts at the station address of its settings

On Ethernet the constructor gives Link the address `link_of` picks, which the settings keep, so what it put on Link's
log set no other. With it the reads and the setters of ReadsStored and InForceCalls ask only that the records have a run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The interface as made has the address of the settings it was made with. -/
theorem made_station {R MB : Usize} {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {dev dev' : D}
    {now : time.Instant} {s : iface.InterfaceOf R MB} {medium : fictionet_layer_link.Medium} {mtu : U32}
    {cfg : _root_.Link.Calls.Config}
    (made : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some s, dev'))
    (given : LinkMadeWith driver address sources dev medium mtu cfg) :
    cfg.station.st.hw = s.stack.link.address.val.map _root_.Link.ofWire := by
  obtain ⟨caps, mac, _, _, capable, linked, _, rfl⟩ := given
  obtain ⟨caps', medium', mac', _, arenas, link, _, _, _, capable', ⟨_, linked'⟩, _, linkNew, linkEq, _, _⟩ :=
    (iface_new_initial_facts driver address sources ports dev dev' now s made).readback
  obtain rfl := Library.ok_inj (capable.symm.trans capable')
  obtain rfl : mac = mac' := congrArg (·.2.1) (Library.ok_inj (linked.symm.trans linked'))
  have same : s.stack.link.address = mac := by
    rw [linkEq]
    match LinkEffect.link_new_to_run linkMem _ arenas medium' mac sources _ (some link) linkNew with
    | .created (fields := fields) .. => exact fields.addressEq
  rw [same]; rfl

/-- What the constructor put on Link's log left the station at the address of the settings. -/
theorem starts_at_station {state : p.State} {m : PublicModel p} (start : PublicNetStart p state)
    (made : p.InitialModel start m) (reached : PublicReached p state m) : StartsAtStation m.linkLog.length m where
  within := le_refl _
  same ethernet := by
    obtain ⟨-, unlimited, -, -⟩ := new_iface_with_receive_policy start.ifaceNew start.limited
    have address : state.ifaceState.stack.link.address = start.fresh.stack.link.address :=
      congrArg (·.stack.link.address) unlimited
    rw [List.take_length, (reached.station_at (reached.lower.medium.trans ethernet)).1, address]
    exact (made_station start.ifaceNew made.linkCfg).symm

/-- **The reads of the hardware address and of the reassembly timeout, for the running stack**, when the records have a run. -/
theorem stored_reads_true (o : Offsets) (tcpPlaces : Nat) {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : ∃ m, p.InitialModel start m ∧ PublicReached p initial m ∧
      StoredReadsAlong o (startSettings start m tcpPlaces) m.linkLog.length calls m :=
  let ⟨m, made, reached, all⟩ := stored_reads_run o tcpPlaces start calls
  ⟨m, made, reached, all (starts_at_station start made reached)⟩

/-- **`InForce` for the running stack, but for the polls**, when the records have a run. -/
theorem inForce_true (tcpPlaces : Nat) {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : ∃ m, p.InitialModel start m ∧ PublicReached p initial m ∧
      InForceAlong (startSettings start m tcpPlaces) m.linkLog.length calls m :=
  let ⟨m, made, reached, all⟩ := inForce_run tcpPlaces start calls
  ⟨m, made, reached, all (starts_at_station start made reached)⟩

#print axioms stored_reads_true
#print axioms inForce_true

end StackAcceptJoin

import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollPublicSetterFrames
import StackProofs.Effect.Sockets.TcpEntriesMatch
import StackProofs.Effect.Now

/-! # What stands at a fresh network

`Replay.nil` has no record and a ledger holding only the receive limit and the starting time.
Both `ProgramOf` and `StandsAt` (and `StandsWith`) hold at every fresh network without any
premise: every TCP and UDP entry is initialized to `EMPTY`, the interface holds `Addressing.NONE`,
`GivenAddrs.NONE`, `GivenRoutes.NONE`, `any_ip = false`, empty multicast group tables, the starting
time and receive limit, and `PublicNetStart.tcpTableKept` gives `PublicTcpTableKept` and
`TcpTableReady`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

/-- Every TCP entry of a freshly constructed socket set is `TcpEntry.EMPTY`. -/
private theorem start_tcp_entries_empty (start : PublicNetStart p state) {row : U32} {e : sockets.TcpEntry}
    (at_ : TcpEntryAt state.sockets row e) : e = sockets.TcpEntry.EMPTY := by
  obtain ⟨_, _, tcp2, _, _, _, _, _, _, _, tcpMatch, _, _, _, _, _, _, _, eq⟩ :=
    StackEffect.socketSet_new_ok_iff.mp start.socketsNew
  obtain ⟨es0, _, read0, _, _, empty0⟩ := StackEffect.tcpSockets_entries_match_true p.storage.tcpEntries tcpMatch
  obtain ⟨es, read, elem⟩ := at_
  rw [eq] at read
  obtain rfl := Library.ok_inj (read0.symm.trans read)
  exact empty0 row.val e elem

/-- Every UDP entry of a freshly constructed socket set is `UdpEntry.EMPTY`. -/
private theorem start_udp_entries_empty (start : PublicNetStart p state) {row : U32} {e : sockets.UdpEntry}
    (at_ : UdpEntryAt state.sockets row e) : e = sockets.UdpEntry.EMPTY := by
  obtain ⟨es, read, elem⟩ := at_
  have lt := (List.getElem?_eq_some_iff.mp elem).1
  have empty := (udpSocketTableInv_of_new p.storage.udpLayer.rows p.storage.udpEntries start.udpNew
    start.socketsNew).2 es read row.val lt
  exact Option.some.inj (elem.symm.trans empty)

/-- A fresh network holds the initial ledger (`limit := s.receiveLimit`, `now := s.started`)
without any premise. -/
theorem programOf_start (o : Offsets) (start : PublicNetStart p state) {m : PublicModel p}
    (initial : p.InitialModel start m) (tcpPlaces udpPlaces : Nat) :
    ProgramOf o (startSettings start m tcpPlaces udpPlaces) state
      { limit := (startSettings start m tcpPlaces udpPlaces).receiveLimit
        now := (startSettings start m tcpPlaces udpPlaces).started } {} := by
  obtain ⟨addrNone, addrsNone, routesNone, anyOff, ⟨len4, empty4⟩, ⟨len6, empty6⟩⟩ :=
    publicNetStart_iface_fields start
  have fields := socket_set_new_fields start.socketsNew
  have noTcpNamed : ∀ h e, ¬ TcpNamed state.sockets h e := by
    intro h e ⟨minted, at_, tag⟩
    have empty := start_tcp_entries_empty start at_
    rw [empty] at tag
    exact minted tag.symm
  have noUdpNamed : ∀ h e, ¬ UdpNamed state.sockets h e := by
    intro h e ⟨minted, at_, tag⟩
    have empty := start_udp_entries_empty start at_
    rw [empty] at tag
    exact minted tag.symm
  exact
    { tcps := fun h => ⟨fun mem => nomatch mem, fun ⟨e, named⟩ => (noTcpNamed h e named).elim⟩
      tcpOnce := List.nodup_nil
      tcp := fun h e named => (noTcpNamed h e named).elim
      leaving := fun row e at_ => by
        rw [start_tcp_entries_empty start at_]
        simp [sockets.TcpEntry.EMPTY]
      tcpRows := fun row e at_ => by
        rw [start_tcp_entries_empty start at_]
        simp [sockets.TcpEntry.EMPTY]
      over := fun _ _ h => absurd rfl h
      shown := fun _ h => absurd rfl h
      udps := fun h => ⟨fun mem => nomatch mem, fun ⟨e, named⟩ => (noUdpNamed h e named).elim⟩
      udpOnce := List.nodup_nil
      udp := fun h e named => (noUdpNamed h e named).elim
      udpRows := fun row e at_ => by
        rw [start_udp_entries_empty start at_]
        simp [sockets.UdpEntry.EMPTY]
      udpWaits := fun row e _ at_ _ leaving => by
        rw [start_udp_entries_empty start at_] at leaving
        simp [sockets.TcpEntry.EMPTY, sockets.UdpEntry.EMPTY] at leaving
      bound := fun _ mem => nomatch mem
      unbound := fun _ _ => rfl
      permitted := fun _ mem => nomatch mem
      next := fun _ _ _ h => nomatch h
      drafted := fun _ => Nat.zero_le _
      limit := initial.receiveLimit.symm
      anyIp := anyOff.symm
      now := ⟨state.ifaceState.now, StackEffect.interface_now_eq _, by rw [initial.now]; rfl⟩
      addrs := ⟨iface.Addressing.NONE, by rw [StackEffect.interface_addressing_eq, addrNone], by
        funext v6
        cases v6 <;> rfl⟩
      given :=
        { groups4 := fun n => ⟨fun mem => nomatch mem, fun ⟨g, _, ran⟩ => by
            obtain ⟨b, ran', iff⟩ := StackEffect.has_group4_iff state.ifaceState.stack g len4
            have hb : b = true := Library.ok_inj (ran'.symm.trans ran)
            have mem : g ∈ IpLayerTop.groups4Of state.ifaceState.stack.ip.host := iff.mp hb
            rw [empty4] at mem
            cases mem⟩
          groups6 := fun n => ⟨fun mem => nomatch mem, fun ⟨g, _, ran⟩ => by
            obtain ⟨b, ran', iff⟩ := StackEffect.has_group6_iff state.ifaceState.stack g len6
            have hb : b = true := Library.ok_inj (ran'.symm.trans ran)
            have mem : g ∈ IpLayerTop.groups6Of state.ifaceState.stack.ip.host := iff.mp hb
            rw [empty6] at mem
            cases mem⟩
          asked := by
            obtain ⟨list, read, held⟩ := StackEffect.interface_ip_addrs_reads state.ifaceState
            exact ⟨list, read, by rw [held, addrsNone]; rfl⟩
          routes := by
            obtain ⟨list, read, held⟩ := StackEffect.interface_routes_reads state.ifaceState
            exact ⟨list, read, by rw [held, routesNone]; rfl⟩ }
      tcpNow := by rw [fields.tcpNow]; rfl
      settled := fun _ h => nomatch h }

/-- `StandsWith` holds at a fresh network without any premise. -/
theorem standsWith_start (o : Offsets) (start : PublicNetStart p state) {m : PublicModel p}
    (initial : p.InitialModel start m) (reached : PublicReached p state m) (tcpPlaces udpPlaces : Nat) :
    StandsWith o (startSettings start m tcpPlaces udpPlaces) m.linkLog.length state m
      { limit := (startSettings start m tcpPlaces udpPlaces).receiveLimit
        now := (startSettings start m tcpPlaces udpPlaces).started } {} where
  reached := reached
  records := RecordsOf.start initial initial.tcpLog initial.udpOrdinary
  program := programOf_start o start initial tcpPlaces udpPlaces
  table := start.tcpTableKept reached

/-- `StandsAt` holds at a fresh network without any premise. -/
theorem standsAt_start (o : Offsets) (start : PublicNetStart p state) {m : PublicModel p}
    (initial : p.InitialModel start m) (reached : PublicReached p state m) (tcpPlaces udpPlaces : Nat) :
    StandsAt o (startSettings start m tcpPlaces udpPlaces) m.linkLog.length state
      { limit := (startSettings start m tcpPlaces udpPlaces).receiveLimit
        now := (startSettings start m tcpPlaces udpPlaces).started } {} :=
  (standsWith_start o start initial reached tcpPlaces udpPlaces).standsAt

/-- Every freshly constructed network has a start model at which `StandsAt` holds, with no premise. -/
theorem standsAt_start_exists (o : Offsets) (start : PublicNetStart p state) (tcpPlaces udpPlaces : Nat) :
    ∃ m, p.InitialModel start m ∧
      StandsAt o (startSettings start m tcpPlaces udpPlaces) m.linkLog.length state
        { limit := (startSettings start m tcpPlaces udpPlaces).receiveLimit
          now := (startSettings start m tcpPlaces udpPlaces).started } {} := by
  obtain ⟨m, initial, reached⟩ := public_net_constructed_reached start
  exact ⟨m, initial, standsAt_start o start initial reached tcpPlaces udpPlaces⟩

#print axioms programOf_start
#print axioms standsWith_start
#print axioms standsAt_start
#print axioms standsAt_start_exists

end StackAccept

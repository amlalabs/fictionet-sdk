import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.GivenOfHeld
import StackProofs.Top.Accept.TcpPlacesAtStart
import StackProofs.Top.Accept.UdpNamesStart
import StackProofs.Effect.Sockets.TcpEntriesMatch
import StackProofs.Effect.Now

/-! # What stands at a fresh network

`Replay.nil` has no record and a ledger that holds the receive limit and the starting time alone. A
network the constructors made holds what that ledger says, for all settings that are as asked
(`programOf_start`), and with its model everything of `StandsWith` (`standsWith_start`).

Every entry of the two socket tables is `EMPTY`; what the program set of the interface is
`SettingsHeld.start`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

/-- Every TCP entry of a freshly constructed socket set is `TcpEntry.EMPTY`. -/
private theorem start_tcp_entries_empty (start : PublicNetStart p state) {row : U32} {e : sockets.TcpEntry}
    (at_ : TcpEntryAt state.sockets row e) : e = sockets.TcpEntry.EMPTY := by
  obtain ⟨_, _, tcp2, _, _, _, _, _, _, _, tcpMatch, _, _, _, _, _, _, _, _, eq⟩ :=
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
  rw [← handleRow_val row] at elem lt
  have empty := (udpSocketTableInv_of_new p.storage.udpLayer.rows p.storage.udpEntries start.udpNew
    start.socketsNew).2 es read _ lt
  exact Option.some.inj (elem.symm.trans empty)

/-- **The first ledger is true of a fresh network**, for all settings that are as asked. -/
theorem programOf_start {o : Offsets} {start : PublicNetStart p state} {s : Settings} (asked : MadeAsAsked o start s)
    {m : PublicModel p} (initial : p.InitialModel start m) (reached : PublicReached p state m) :
    ProgramOf o s state { limit := s.receiveLimit, now := s.started } {} := by
  have held : SettingsHeld state { limit := s.receiveLimit, now := s.started } := .start asked initial reached
  have noAddress : state.ifaceState.cx.addressing = iface.Addressing.NONE := by
    rw [start.iface]; exact (StackEffect.iface_new_addresses start.ifaceNew).1
  have fields := socket_set_new_fields start.socketsNew
  have noTcpNamed : ∀ h e, ¬ TcpNamed state.sockets h e := by
    intro h e ⟨minted, at_, tag⟩
    have empty := start_tcp_entries_empty start at_
    rw [empty, sockets.TcpEntry.EMPTY] at tag
    exact minted tag.symm
  have noUdpNamed : ∀ h e, ¬ UdpNamed state.sockets h e := by
    intro h e ⟨minted, at_, tag⟩
    have empty := start_udp_entries_empty start at_
    rw [empty, sockets.UdpEntry.EMPTY] at tag
    exact minted tag.symm
  exact
    { tcps := fun h => ⟨fun mem => (nomatch mem), fun ⟨e, named⟩ => (noTcpNamed h e named).elim⟩
      tcpOnce := List.nodup_nil
      unheld := fun _ _ => rfl
      tcpPlaces := tcpPlaces_at_start asked
      tcp := fun h e named => (noTcpNamed h e named).elim
      leaving := fun row e at_ => by
        rw [start_tcp_entries_empty start at_]
        simp [sockets.TcpEntry.EMPTY]
      tcpRows := fun row e at_ => by
        rw [start_tcp_entries_empty start at_]
        simp [sockets.TcpEntry.EMPTY]
      over := fun _ _ h => nomatch h
      shown := fun _ h => absurd rfl h
      runs := fun _ _ h => nomatch h
      udps := fun h => ⟨fun mem => (nomatch mem), fun ⟨e, named⟩ => (noUdpNamed h e named).elim⟩
      udpOnce := List.nodup_nil
      udp := fun h e named => (noUdpNamed h e named).elim
      udpRows := fun row e at_ => by
        rw [start_udp_entries_empty start at_]
        simp [sockets.UdpEntry.EMPTY]
      bound := fun _ mem => nomatch mem
      unbound := fun _ _ => ⟨rfl, rfl⟩
      vacant := fun _ _ => ⟨rfl, rfl⟩
      permitted := fun _ mem => nomatch mem
      next := fun _ _ h => nomatch h
      drafted := fun _ => Nat.zero_le _
      limit := held.limit
      anyIp := held.anyIp
      now := ⟨state.ifaceState.now, StackEffect.interface_now_eq _, by rw [initial.now]; exact asked.started⟩
      addrs := ⟨_, rfl, by
        rw [noAddress]
        funext v6
        cases v6 <;> simp [heldBy, iface.Addressing.NONE]⟩
      given := held.givenOf
      tcpNow := by rw [fields.tcpNow]; rfl
      settled := fun _ h => nomatch h }

/-- Everything that stands between two calls stands at a fresh network, for the settings it was made and runs with. -/
theorem standsWith_start {start : PublicNetStart p state} {s : Settings} (run : MadeAsRun codeOffsets start s)
    {m : PublicModel p} (initial : p.InitialModel start m) (reached : PublicReached p state m) :
    StandsWith codeOffsets s m.linkLog.length state m { limit := s.receiveLimit, now := s.started } {} where
  reached := reached
  records := .start initial initial.tcpLog initial.udpOrdinary
  program := programOf_start run.asked initial reached
  table := start.tcpTableKept reached
  settings := .start run.asked initial reached
  holds := .of_start run initial
  unowed := start.udpUnowed
  sets := nofun
  listens := nofun
  lent := fun _ some_ => (some_ rfl).elim
  leaving := start.leaving_kept
  counted := Nat.le_refl _
  names := .start start rfl fun _ => rfl

#print axioms programOf_start
#print axioms standsWith_start

end StackAccept

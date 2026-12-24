import StackProofs.Effect.Now
import StackProofs.Effect.Sockets.TcpEntriesMatch
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.SettingReadsRun
import StackProofs.Top.Accept.RunSettings
import StackProofs.Top.Glue.PollNetTraceStart

/-! # The first ledger is true of a fresh network

The native state made by the public constructors has no named or leaving sockets, and
its interface reads agree with the first ledger. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {state : p.State}

/-- Every TCP entry of a freshly constructed socket set is `TcpEntry.EMPTY`. -/
private theorem start_tcp_entries_empty (start : PublicNetStart p state) {row : U32} {e : sockets.TcpEntry}
    (at_ : TcpEntryAt state.sockets row e) : e = sockets.TcpEntry.EMPTY := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, tcpMatch, _, _, _, _, _, _, _, eq⟩ :=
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

theorem programOf_start {initial : p.State} {start : PublicNetStart p initial} {s : Settings}
    (run : MadeAsRun codeOffsets start s) {m : PublicModel p} (made : p.InitialModel start m)
    (reached : PublicReached p initial m) :
    ProgramOf codeOffsets s initial { limit := s.receiveLimit, now := s.started } {} := by
  have held : SettingsHeld initial { limit := s.receiveLimit, now := s.started } := .start run.asked made reached
  have noAddress : initial.ifaceState.cx.addressing = iface.Addressing.NONE := by
    rw [start.iface]; exact (StackEffect.iface_new_addresses start.ifaceNew).1
  have fields := socket_set_new_fields start.socketsNew
  have noTcpNamed : ∀ h e, ¬ TcpNamed initial.sockets h e := by
    intro h e ⟨minted, at_, tag⟩
    have empty := start_tcp_entries_empty start at_
    rw [empty, sockets.TcpEntry.EMPTY] at tag
    exact minted tag.symm
  have noUdpNamed : ∀ h e, ¬ UdpNamed initial.sockets h e := by
    intro h e ⟨minted, at_, tag⟩
    have empty := start_udp_entries_empty start at_
    rw [empty, sockets.UdpEntry.EMPTY] at tag
    exact minted tag.symm
  exact
    { tcps := fun h => ⟨fun mem => (nomatch mem), fun ⟨e, named⟩ => (noTcpNamed h e named).elim⟩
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
      udps := fun h => ⟨fun mem => (nomatch mem), fun ⟨e, named⟩ => (noUdpNamed h e named).elim⟩
      udpOnce := List.nodup_nil
      udp := fun h e named => (noUdpNamed h e named).elim
      udpRows := fun row e at_ => by
        rw [start_udp_entries_empty start at_]
        simp [sockets.UdpEntry.EMPTY]
      udpWaits := fun row e _ at_ _ leaving => by
        rw [start_udp_entries_empty start at_] at leaving
        simp [sockets.UdpEntry.EMPTY] at leaving
      bound := fun _ mem => nomatch mem
      unbound := fun _ _ => rfl
      permitted := fun _ mem => nomatch mem
      next := fun _ _ _ h => nomatch h
      drafted := fun _ => Nat.zero_le _
      limit := held.limit
      anyIp := held.anyIp
      now := ⟨initial.ifaceState.now, StackEffect.interface_now_eq _, by rw [made.now]; exact run.asked.started⟩
      addrs := ⟨_, rfl, by
        rw [noAddress]
        funext v6
        cases v6 <;> simp [heldBy, iface.Addressing.NONE]⟩
      given :=
        { groups4 := fun n => ⟨nofun, fun ⟨_, same, read⟩ => by
            rw [← same]
            exact (held.groups.read4 read).mp rfl⟩
          groups6 := fun n => ⟨nofun, fun ⟨_, same, read⟩ => by
            rw [← same]
            exact (held.groups.read6 read).mp rfl⟩
          asked := by
            obtain ⟨list, read, same⟩ :=
              IpGiven.given_addrs_as_slice initial.ifaceState.cx.given_addrs
            exact ⟨list, read, same.trans held.given.addresses⟩
          routes := by
            obtain ⟨list, read, same⟩ := StackEffect.interface_routes_reads initial.ifaceState
            exact ⟨list, read, same.trans held.given.routes⟩ }
      tcpNow := by rw [fields.tcpNow]; rfl
      settled := fun _ h => nomatch h }

#print axioms programOf_start

end StackAccept.FinalOpen

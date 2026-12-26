import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.TcpRunsWith
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # `Tells`: `set_options` answering `Ok ()`

The `Ok ()` arm of `TellsTcp` for `.tcpOptions`. When `set_options` succeeds, the handle is held,
the asked hop limit is not `some 0`, every host call made is a `Set` on the handle's opened
connection (either taken or refused for want of a connection), and the connection runs with the
asked options: before the call it ran with those the handle had (`ProgramOf.runs`).

Stated for `userCalls (tcpHostEvents calls)` where `tcpSetOptionsCalls` names `calls`. An arm of
the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

open Classical in
theorem tellsTcp_options_ok (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {asked : sockets.tcp.TcpOptions} {next : p.TcpTable}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle asked = ok (.Ok (), next))
    (named : tcpSetOptionsCalls p.tcp before.sockets.tcp handle asked = ok calls)
    (r' : Records) (hEvents : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls) (step : Step) :
    TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g
      { g with
        options := put g.options handle asked, answered := put g.answered handle none
        timeout := put g.timeout handle
          (if ∃ nm, g.nm handle = some nm ∧ Over o s r' nm then g.timeout handle else asked.timeout) }
      (.tcpOptions handle asked (.Ok ())) := by
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := program.tcpPlaces
  obtain ⟨_, _, _, _, hHop, slot, es', new, hRow, _, _, hAck, hTs, hNag, hHL, hTos, hAlg, hTo, hKa,
    _, _, hCalls⟩ :=
    public_tcp_set_options_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨_, entry, read', rfl, hAt, tag⟩ := tcpSockets_row_of_ok_iff.mp hRow
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  have hNamed : TcpNamed before.sockets handle entry := ⟨minted, ⟨_, read, by rw [← handleRow_val]; exact hAt⟩, tag⟩
  have hHeld : handle ∈ g.tcps := (program.tcps handle).mpr ⟨entry, hNamed⟩
  have hSock := program.tcp handle entry hNamed
  have hNewSettings : SettingsOf asked new :=
    { ackDelay := hAck
      timestamps := hTs
      nagle := hNag
      hopLimit := hHL
      tos := hTos
      algorithm := hAlg
      userTimeout := by rw [hTo]; cases asked.timeout <;> rfl
      keepAlive := by rw [hKa]; cases asked.keep_alive <;> rfl }
  have hCallsAt := hCalls entry hAt
  refine ⟨hHeld, rfl, hHop, ?_, ?_⟩
  · cases hEo : entry.opened with
    | none =>
      rw [hEo] at hCallsAt
      obtain ⟨rfl, -⟩ := hCallsAt
      intro c hc; cases hc
    | some gen =>
      rw [hEo] at hCallsAt
      intro c hc
      rcases tcpGiveChangedCalls_userCalls hCallsAt.1 c hc with ⟨sv, rfl | rfl⟩
      · exact .inl ⟨_, sv, rfl, by rw [hSock.nm, hEo]; rfl⟩
      · exact .inr ⟨.Set _ sv, .ConnectionDoesNotExist, rfl⟩
  · intro nm hNm
    obtain ⟨gen, hEo, rfl⟩ := Option.map_eq_some_iff.mp (hSock.nm.symm.trans hNm)
    rw [hEo] at hCallsAt
    rw [hEvents, userCalls_append_tcpHostEvents]
    exact runsWith_of_give_changed hCallsAt.1 hSock.options hNewSettings (program.runs handle _ hNm)

#print axioms tellsTcp_options_ok

end StackAccept

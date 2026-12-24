import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.TcpRunsWith
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # `Tells`: `set_options` answering `Ok ()`

The `Ok ()` arm of `TellsTcp` for `.tcpOptions`. When `set_options` succeeds, the handle is held,
the asked hop limit is not `some 0`, every host call made is a `Set` on the handle's opened
connection (either taken or refused for want of a connection), and the connection runs with the
asked options given that it ran with the handle's previous options before the call.

Stated for `userCalls (tcpHostEvents calls)` where `tcpSetOptionsCalls` names `calls`. An arm of
the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

theorem tellsTcp_options_ok (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {asked : sockets.tcp.TcpOptions} {next : p.TcpTable}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle asked = ok (.Ok (), next))
    (named : tcpSetOptionsCalls p.tcp before.sockets.tcp handle asked = ok calls)
    (priorRuns : ∀ nm, g.nm handle = some nm → RunsWith (userCalls r.tcpEvents) nm (g.options handle))
    (r' : Records) (hEvents : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls) (step : Step) :
    TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g
      { g with options := put g.options handle asked, answered := put g.answered handle none }
      (.tcpOptions handle asked (.Ok ())) := by
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := program.tcpPlaces
  obtain ⟨_, _, _, _, hHop, slot, es', new, hRow, _, _, hAck, hTs, hNag, hHL, hTos, hAlg, hTo, hKa,
    _, _, hCalls⟩ :=
    public_tcp_set_options_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨selectedSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selectedSlot = slot := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRow))
  obtain rfl : selected.entries = es := Library.ok_inj (selected.read.symm.trans read)
  have hAt : es[slot]? = some entry := selected.at_
  have hNamed : TcpNamed before.sockets handle entry := tcpNamed_of_selected minted selected
  have hHeld : handle ∈ g.tcps := (program.tcps handle).mpr ⟨entry, hNamed⟩
  have hSock := program.tcp handle entry hNamed
  have hSlotEq : UScalar.cast .Usize handle.row = slot := UScalar.eq_of_val_eq (by
    have hVal : (UScalar.cast .Usize handle.row : Usize).val = handle.row.val := by
      have := handle.row.hBounds
      simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : handle.row.val < 2 ^ System.Platform.numBits)]
    exact hVal.trans selected.row.symm)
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
      subst hCallsAt
      intro c hc; cases hc
    | some gen =>
      rw [hEo] at hCallsAt
      have hNm : g.nm handle = some ⟨slot, gen⟩ := by rw [hSock.nm, hEo, hSlotEq]; rfl
      intro c hc
      rcases tcpGiveChangedCalls_userCalls hCallsAt.1 c hc with ⟨sv, rfl⟩ | ⟨sv, rfl⟩
      · exact .inl ⟨⟨slot, gen⟩, sv, rfl, hNm⟩
      · exact .inr ⟨.Set ⟨slot, gen⟩ sv, .ConnectionDoesNotExist, rfl⟩
  · intro nm hNm
    have hEo : entry.opened = some nm.generation ∧ slot = nm.row := by
      rw [hSock.nm] at hNm
      cases hE : entry.opened with
      | none => rw [hE] at hNm; cases hNm
      | some gen =>
        rw [hE] at hNm
        simp only [Option.map_some, Option.some.injEq] at hNm
        cases hNm
        exact ⟨rfl, hSlotEq⟩
    obtain ⟨hEo, hSlotNm⟩ := hEo
    rw [hEo] at hCallsAt
    have hNmEq : ({ row := slot, generation := nm.generation } : fictionet_interface_streams.tcp.TcpName) = nm := by
      cases nm; simp only at hSlotNm; subst hSlotNm; rfl
    rw [hNmEq] at hCallsAt
    have hEvs : userCalls r'.tcpEvents = userCalls r.tcpEvents ++ userCalls (tcpHostEvents calls) := by
      rw [hEvents]
      exact userCalls_append_tcpHostEvents r.tcpEvents calls
    rw [hEvs]
    exact runsWith_of_give_changed hCallsAt.1 hSock.options hNewSettings (priorRuns nm hNm)

#print axioms tellsTcp_options_ok

end StackAccept

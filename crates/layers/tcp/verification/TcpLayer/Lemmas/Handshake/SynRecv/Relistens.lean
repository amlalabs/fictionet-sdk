import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Close.Call.CloseRequestedOfCloseCall

/-! # Whether a SYN-RECEIVED row goes back, as the spec reads it

RFC 9293 section 3.10.7.4 sends a SYN-RECEIVED connection that a reset, a
SYN or the R2 timeout ends back to LISTEN when it was opened passively;
`rfc/tcp` also describes same-record reopen in abstract traces. A native
handoff opens a separate passive listener and records an ordinary SYN.
`relistens_of_row` uses that receipt and the existing CLOSE frame to read the
native return predicate, including when the listener inherited a sequence floor.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- On a matched live row whose log holds no CLOSE entered as a wire event,
the user has called CLOSE exactly when the row has a FIN queued or sent. -/
theorem closeRequestedIn_of_row (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (live : HasFourTuple row.state)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    closeRequestedIn inc.proto = !TcpLayerReturnsToListen.noFin row := by
  unfold TcpLayerReturnsToListen.noFin
  cases fin : row.incarnation.send.fin with
  | None =>
    have none := matched.no_close_requested_of_fin_none live fin wire
    cases requested : closeRequestedIn inc.proto
    · rfl
    · exfalso
      unfold closeRequestedIn at requested
      obtain ⟨e, member, isClose⟩ := List.any_eq_true.mp requested
      split at isClose
      next t => exact none t member
      next => cases isClose
  | Queued =>
    exact TcpLayerCloseRequested.closeRequestedIn_of_closeCall (entries inc.log)
      ((matched.fin_called_iff live).mp
        (by show row.incarnation.send.fin ≠ conn.Fin.None; rw [fin]; intro h; cases h))
  | Sent at' =>
    exact TcpLayerCloseRequested.closeRequestedIn_of_closeCall (entries inc.log)
      ((matched.fin_called_iff live).mp
        (by show row.incarnation.send.fin ≠ conn.Fin.None; rw [fin]; intro h; cases h))

/-- The cause a hard ICMP error closes a matched live row with: the record
goes back to LISTEN (`HardIcmpCloseOk`'s `passive`) exactly when the row
`returns_to_listen`. -/
theorem hard_icmp_role_of_row (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (live : HasFourTuple row.state)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    (openedPassively (entries inc.log) && !closeRequestedIn inc.proto) =
      TcpLayerReturnsToListen.returnsToListen row := by
  obtain ⟨_, _, _, _, _, _, _, _, _, opened⟩ := matched.settings_sync
  have role := opened.trans (TcpLayerReturnsToListen.openedPassive_of_opened row)
  rw [role, closeRequestedIn_of_row matched live wire]
  simp only [Bool.not_not, TcpLayerReturnsToListen.returnsToListen]

/-- A native SYN-RECEIVED row relistens exactly when it was opened
passively and has no FIN queued or sent. -/
theorem relistens_of_row (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (synRcvd : row.state = .SynReceived)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    relistens inc.agreed inc.proto = TcpLayerReturnsToListen.returnsToListen row := by
  have live : HasFourTuple row.state := by rw [synRcvd]; trivial
  have synReceived : phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]; unfold rowPhase; rw [synRcvd]
  have passive := matched.syn_recv_passive synRcvd
  have closed := closeRequestedIn_of_row matched live wire
  have opened : passiveOpen inc.proto = TcpLayerReturnsToListen.openedPassive row :=
    Bool.eq_iff_iff.mpr (passive.trans (TcpLayerReturnsToListen.openedPassive_iff row).symm)
  simp [relistens, synReceived, matched.syn_recv_reopen_log synRcvd, closed, opened,
    TcpLayerReturnsToListen.returnsToListen]

/-- A passive donor recipient without a FIN can return to its listener. -/
theorem relistens_of_passive_row (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (synRcvd : row.state = .SynReceived)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log)
    (returns : TcpLayerReturnsToListen.returnsToListen row = true) :
    relistens inc.agreed inc.proto = true :=
  (relistens_of_row matched synRcvd wire).trans returns

/-- A native passive listener retry uses a SYN receipt whose reopen marker is clear. -/
theorem retry_listener_of_row {a : Agreed} {p : List Event}
    (back : relistens a p = TcpLayerReturnsToListen.returnsToListen row)
    (recorded : reopenedLog p = false) :
    TcpLayerReturnsToListen.returnsToListen row = true ↔
      relistens a p = true ∧ reopenedLog p = false := by
  simp [back, recorded]

end TcpLayerTopInv

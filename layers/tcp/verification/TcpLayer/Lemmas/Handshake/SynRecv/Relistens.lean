import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Close.Call.CloseRequestedOfCloseCall

/-! # Whether a SYN-RECEIVED row goes back, as the spec reads it

RFC 9293 section 3.10.7.4 sends a SYN-RECEIVED connection that a reset, a
SYN or the R2 timeout ends back to LISTEN when it was opened passively;
`rfc/tcp` reads that as `relistens`: opened passively and the user has not
called CLOSE, or reopened from TIME-WAIT (which goes back to TIME-WAIT
whatever the user did). The native code decides the same thing from the
row: back to TIME-WAIT when `reopen.from_tw`, else back to LISTEN when the
row `returns_to_listen` (opened passively, no FIN queued or sent).

`relistens_of_row` says the two agree on a matched SYN-RECEIVED row whose
log holds no CLOSE entered as a wire event (`NoWireClose`): the passive
OPEN is `syn_recv_passive`, the CLOSE is `fin_called_iff`, and the
TIME-WAIT reopen is `syn_recv_reopen_log`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- On a matched live row whose log holds no CLOSE entered as a wire event,
the user has called CLOSE exactly when the row has a FIN queued or sent. -/
theorem closeRequestedIn_of_row (matched : RowMatchesInc lwB lwE l nm row inc)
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
theorem hard_icmp_role_of_row (matched : RowMatchesInc lwB lwE l nm row inc)
    (live : HasFourTuple row.state)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    (openedPassively (entries inc.log) && !closeRequestedIn inc.proto) =
      TcpLayerReturnsToListen.returnsToListen row := by
  obtain ⟨_, _, _, _, _, _, _, _, _, opened⟩ := matched.settings_sync
  rw [opened, closeRequestedIn_of_row matched live wire]
  unfold TcpLayerReturnsToListen.returnsToListen TcpLayerReturnsToListen.openedPassive
  have same : row.opened = row.incarnation.opened := rfl
  rw [same]
  cases row.incarnation.opened <;> cases TcpLayerReturnsToListen.noFin row <;> rfl

/-- An open passive row with no FIN returns to its listener, including
when it inherited the TIME-WAIT sequence floor. -/
theorem relistens_of_passive_row (matched : RowMatchesInc lwB lwE l nm row inc)
    (synRcvd : row.state = .SynReceived)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log)
    (returns : TcpLayerReturnsToListen.returnsToListen row = true) :
    relistens inc.agreed inc.proto = true := by
  have live : HasFourTuple row.state := by rw [synRcvd]; trivial
  have starting : phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]; unfold rowPhase; rw [synRcvd]
  obtain ⟨passive, fin⟩ := (TcpLayerReturnsToListen.returnsToListen_iff row).mp returns
  have opened := (matched.syn_recv_passive synRcvd).mpr (Or.inl passive)
  simp [relistens, starting, opened, closeRequestedIn_of_row matched live wire,
    TcpLayerReturnsToListen.noFin, fin]

/-- On a matched SYN-RECEIVED row, the spec's `relistens` is the native
decision: reopened from TIME-WAIT, or `returns_to_listen`. -/
theorem relistens_of_row (matched : RowMatchesInc lwB lwE l nm row inc)
    (synRcvd : row.state = .SynReceived)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    relistens inc.agreed inc.proto =
      (row.reopen.from_tw || TcpLayerReturnsToListen.returnsToListen row) := by
  have live : HasFourTuple row.state := by rw [synRcvd]; trivial
  have synReceived : phase inc.agreed inc.proto = .synReceived := by
    rw [matched.phase_eq]; unfold rowPhase; rw [synRcvd]
  have passive := matched.syn_recv_passive synRcvd
  have closed := closeRequestedIn_of_row matched live wire
  unfold relistens TcpLayerReturnsToListen.returnsToListen TcpLayerReturnsToListen.openedPassive
  rw [synReceived, matched.syn_recv_reopen_log synRcvd, closed]
  cases fromTw : row.reopen.from_tw
  · have opened : passiveOpen inc.proto =
        (match row.incarnation.opened with | .Active => false | .Passive => true) := by
      cases op : row.incarnation.opened
      · cases open_ : passiveOpen inc.proto
        · rfl
        · rcases passive.mp open_ with byOpen | byReopen
          · have same : row.incarnation.opened = .Passive := byOpen
            rw [op] at same; cases same
          · rw [fromTw] at byReopen; cases byReopen
      · exact passive.mpr (Or.inl op)
    rw [opened]
    cases row.incarnation.opened <;> cases TcpLayerReturnsToListen.noFin row <;> rfl
  · rw [passive.mpr (Or.inr fromTw)]
    cases TcpLayerReturnsToListen.noFin row <;> rfl

end TcpLayerTopInv

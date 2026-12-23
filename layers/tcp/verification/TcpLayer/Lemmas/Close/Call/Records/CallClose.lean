import TcpLayer.Lemmas.Close.Call.Records.CallClose.Early

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2 TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
open TcpLayerTopTimersTickSlot
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}


/-- Dispatch public RELEASE at the named row and use the close transition when it starts a close. -/
theorem call_release_records
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Release nm, data)
      (TcpLayerTopRowsInvPlus.releaseSteps mem s nm data) := by
  by_cases live : ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row =
      ok (some row) ∧ TcpEffect.namesLiveRow nm row
  · obtain ⟨row, read, named⟩ := live
    have slot := slot_of_row rel read
    by_cases refusal : row.send.fin ≠ .None ∨ TcpLayerTopCloseSpec.ClosingState row.state
    · have notListen : row.state ≠ .Listen := by
        intro listen
        rcases refusal with fin | closing
        · exact fin ((rows.rows nm.row row slot).pre_sync_clean.2.1 listen).1
        · rw [listen] at closing
          exact closing
      exact call_release_same_state now nm data rel reads rows nb due slot named.2 named.1 notListen refusal
    · have empty : row.send.fin = .None := by
        by_contra fin
        exact refusal (Or.inl fin)
      cases state : row.state with
      | Listen => exact call_release_early_records now nm data rel reads rows nb due slot named.2 empty (Or.inl state)
      | SynSent => exact call_release_early_records now nm data rel reads rows nb due slot named.2 empty (Or.inr state)
      | SynReceived => exact call_release_sync_records now nm data rel reads rows nb due slot named.2 empty (Or.inl state)
      | Established => exact call_release_sync_records now nm data rel reads rows nb due slot named.2 empty (Or.inr (Or.inl state))
      | CloseWait => exact call_release_sync_records now nm data rel reads rows nb due slot named.2 empty (Or.inr (Or.inr state))
      | Closed => exact (named.1 state).elim
      | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
          exact (refusal (Or.inr (by simp [TcpLayerTopCloseSpec.ClosingState, state]))).elim
  · exact call_release_stale_records now nm data rel reads rows nb due
      (fun row read named => live ⟨row, read, named⟩)

theorem call_release
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Release nm, data) := by
  obtain ⟨cs, reads, rows, nb, due⟩ := rel.witness
  exact (call_release_records now nm data rel reads rows nb due).toObl.toCallObl

/-- **Phase 3, Field 2 (`call_close`).** -/
theorem call_close
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Close nm, data) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  exact (call_close_records now nm data hrel hreads hrows hnb hdue).toObl.toCallObl

end main

end TcpLayerTopCloseCall

#print axioms TcpLayerTopCloseCall.call_release_sync_records
#print axioms TcpLayerTopCloseCall.call_release_early_records
#print axioms TcpLayerTopCloseCall.call_release
#print axioms TcpLayerTopCloseCall.call_close

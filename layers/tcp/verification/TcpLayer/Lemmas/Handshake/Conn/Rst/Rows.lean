import TcpLayer.Lemmas.Frame.Host.Ordinary
import TcpLayer.Lemmas.Handshake.Conn.Rst.Slots
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 (`Handshake`): `RowsInv` after a bad ACK and its queued reset

`rowsInv_after`: across a `ConnRstStep` (the row in slot `at_` keeps every
field but `owes`, its record's last log `inc` becomes `inc2`, the one new
call-layer event adds only non-OPEN host events of that record), `RowsInv`
holds for the host, the logs and the event list after the step, given the
host's reading of the new logs (`hR'`) and the clock invariant after the step
(`hclk'`). The step is a `TcpLayerTopFrameHost.SlotStep` whose row changes
only `owes`, so the shared host frame
(`TcpLayerTopFrameHostRows.rowsInv_after`) carries every clause; the record's
protocol log gains one arrival and one reset, so the step logs no hand-off
close.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs
open TcpLayerTopHandshakeConnRstSlots

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeConnRstRows

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A log that has not ended does not hand its record back to LISTEN. -/
theorem nextStart_ne_listen (c : Inc Msg) (hend : ended c.proto = false) :
    nextStart c.toConn ≠ .listen :=
  TcpLayerTopFrameHostRows.nextStart_ne_listen c hend

variable {M Bf Rn Rw Ow : Type}

theorem rowsInv_after {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {ev : CallsEv Msg} {tq : Nat} {at_ : Usize} {row : conn.Conn Bf Rn} {ow : Bool}
    {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey))
    (hclk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ [ev])) :
    RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) := by
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l [ev] tq at_ row
      { row with now := row.now, owes := ow } init inc inc2 :=
    { slot := H.slot, at_row := H.at_row, count := H.count, other := H.other,
      generation_eq := rfl, host_generation := H.host_generation, cs_nm := H.cs_nm,
      cs'_nm := H.cs'_nm, cs'_other := H.cs'_other, start_eq := H.start_eq,
      pair_eq := H.pair_eq, carried_eq := H.carried_eq, agreed_eq := H.agreed_eq,
      match0 := H.match0, quiet := H.quiet, clk_le := H.clk_le,
      reports_owed := fun owed => H.reports_owed.symm ▸ owed }
  obtain ⟨x, tx, passed, grown⟩ := H.proto_ext
  obtain ⟨y, m, reset, more, noKeep, logged⟩ := H.log_ext
  have sent : inc2.proto = inc.proto ++ [.received y, .sent reset] := by
    change proj (entries inc2.log) = _
    rw [logged, Uniq.proj_append]
    rfl
  exact TcpLayerTopFrameHostRows.rowsInv_after step hR hRows hR' hclk'
    (TcpLayerTopFrameHostRows.changedRows_now_owes step hRows (not_closed H) (Nat.le_refl _)
      (rowMatchesInc_owes ow H.match') H.syns)
    (TcpLayerTopFrameHost.changedPairs_of_same step hRows rfl rfl) (not_closed H) (fun _ => rfl)
    (TcpLayerTopFrameHost.ordinary_of_proto_append step hR hR' grown
      (by intro u member; simp at member))
    (TcpLayerTopFrameHost.oneWay_of_proto_append step hR hR' sent
      (.of_arrival (.inl (by
        have same := List.append_cancel_left (sent.symm.trans grown)
        injection same with first _
        injection first with first
        rw [first]; exact passed)) (by simp [plainSend, noKeep])))

end TcpLayerTopHandshakeConnRstRows

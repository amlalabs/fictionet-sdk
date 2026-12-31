import TcpLayer.Lemmas.Timers.Rto.Rfc.SndStateWnd
import TcpLayer.Inv.TopInv.OpenedLog
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.Opened
import TcpLayer.Top.Join.UnopenedTrace

/-! # A connected row's record has a connection that is there (`Uniq.Begun`)

So a segment of the row may be put off (`OpenedLog.putOff`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {Bf Rn : Type} {deviceMtu : Aeneas.Std.U32}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem begun_of_matched {rb : Nat → Usize} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
    {l l' : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (clean : Uniq.AllListenStartClean (cs nm)) (opened : OpenedLog (toHostLog l))
    (last : (cs nm).getLast? = some inc) (named : nm ∈ names (toHostLog l))
    (matched : RowMatchesInc deviceMtu lwB lwE l' nm row inc) (four : HasFourTuple row.state) :
    Uniq.Begun (subLog nm (toHostLog l)) :=
  Uniq.begun_of_live (reads.1 nm named) clean (opened.first nm) (Uniq.passiveFirst_of_hostRules reads.2 nm)
    (Uniq.activeNoPassiveIcmp_of_hostReads reads named (opened.first nm)) last matched.not_ended fun still =>
      TcpLayerSizeRefusal.activeOpen_of_start matched four (TcpLayerTopJoin.phase_of_noSegments (.of_unmoved still))

/-- Where our SYN is acknowledged, the record has it. -/
theorem synWent_of_acked {rb : Nat → Usize} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg}
    (reads : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (clean : Uniq.AllListenStartClean (cs nm)) (last : (cs nm).getLast? = some inc) (named : nm ∈ names (toHostLog l))
    (live : ended inc.proto = false) (acked : (sndState inc.agreed inc.proto).synAcked = true) :
    Uniq.SynWent (proj (entries ((subLog nm (toHostLog l)).map Tagged.ev))) := by
  have sent : ourSyns inc.proto ≠ [] := fun none_ => Bool.false_ne_true
    ((TcpLayerTopCloseRowEnd.synAcked_of_iss_none _ _ (SendStream.iss_none_of_ourSyns_nil _ none_)).symm.trans acked)
  obtain ⟨seg, member⟩ := List.exists_mem_of_ne_nil _ sent
  obtain ⟨from_, syn⟩ := List.mem_filter.mp member
  obtain ⟨x, tx, rfl⟩ := List.mem_map.mp from_
  obtain ⟨e, inside, is_⟩ := List.mem_filterMap.mp tx
  cases e <;> cases is_
  exact Uniq.synWent_of_live (reads.1 nm named) clean last live inside syn

/-- The same of a connected row the table holds. -/
theorem begun_of_slot {M Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (opened : OpenedLog (toHostLog l))
    (slot : SlotSome mem s i row) (four : HasFourTuple row.state) :
    Uniq.Begun (subLog (slotRecordId i row) (toHostLog l)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, last, matched, _⟩ := (rows.slot_wf i row slot).connected four
  exact begun_of_matched reads (rows.listen_start_clean _ matched.in_names) opened last matched.in_names matched four

end TcpLayerTopRowsInvPlusPrepare

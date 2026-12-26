import TcpLayer.Inv.TopInv.OpenedLog
import TcpLayer.Lemmas.Calls.HeardInRecord
import TcpLayer.Lemmas.Row.DeferredOrigin.Native

/-! # A row puts off no segment but a SYN before the peer answered

The entry of a segment put off says that it is a SYN while SND.UNA is the ISS. After that the peer acknowledged the SYN,
so the row's record has a segment of the peer. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {Bf Rn : Type} {deviceMtu : Aeneas.Std.U32}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem syn_off_or_answered {rb : Usize} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
    {l l' : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm t : Nat} {y : UInt32} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {pair : Option (Lookup.Pair AddressesRoutes.Address)} {opens : Option Opens}
    (reads : HostReads (tcpLocalConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (clean : Uniq.AllListenStartClean (cs nm)) (last : (cs nm).getLast? = some inc)
    (matched : RowMatchesInc deviceMtu lwB lwE l' nm row inc) (named : nm ∈ names (toHostLog l))
    (four : HasFourTuple row.state) (iss : row.send.iss.val ≤ row.send.una.val) (idle : row.send.una = row.send.max) :
    OnlySynOff [(⟨pair, opens, .entry (.lowerDeferred t y (decide (row.send.una = row.send.iss)))⟩ : Tagged Msg)] ∨
      PeerAnswered (subLog nm (toHostLog l)) := by
  have member := List.mem_of_getLast? last
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  refine or_iff_not_imp_right.mpr fun silent x inside u z is => ?_
  obtain rfl := List.mem_singleton.mp inside
  have none_ : rxs inc.proto = [] := List.length_eq_zero_iff.mp <| Nat.le_zero.mp <|
    (TcpLayerCalls.heard_in_record (reads.1 nm named) clean member).trans
      (Nat.le_zero.mpr (List.length_eq_zero_iff.mpr (not_not.mp silent)))
  have young : (sndState inc.agreed inc.proto).synAcked = false := Bool.eq_false_iff.mpr fun acked => by
    have known : (peerSyn inc.proto).isSome = true := SendStream.synAcked_peerSyn _ trace.events_ok acked
    rw [peerSyn, none_] at known
    cases known
  have syn := (TcpLayerTopTimersTickDeferredReceipt.synAcked_false_iff_una_eq_iss matched four iss idle trace).mp young
  simp [syn] at is

#print axioms syn_off_or_answered

end TcpLayerTopRowsInvPlusPrepare

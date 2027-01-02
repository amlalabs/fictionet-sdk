import TcpLayer.Lemmas.Data.General.Go.Ack.Obs

/-! # The offered window after an arrival

An arrival moves RCV.NXT up and keeps the right edge, so the window left is one this end has offered
(`RowMatchesInc.window_offered`). -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAckObs

open TcpLayerTopDataGeneralGoLog

theorem window_offered_arrival {deviceMtu : U32} {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (offered : Fld.window_offered.holds deviceMtu lwB lwE l nm row inc)
    (recv : Fld.rcv_sync.holds deviceMtu lwB lwE l nm row inc)
    (live : HasFourTuple row.state) (synced : row.state ≠ .SynSent)
    (log : inc' = procInc inc (.received x m :: es)) (react : ∀ e ∈ es, ReactEntry e)
    (syn : (peerSyn inc.proto).isSome = true) (read : x.d.rcvNxt = .ofNat row.recv.next.val)
    (after : HasFourTuple row'.state → row'.state ≠ .SynSent →
      ∃ rs, receiveState inc'.agreed inc'.proto = some rs ∧ rs.next = .ofNat row'.recv.next.val)
    (up : row.recv.next.val ≤ row'.recv.next.val) (edge : row'.recv.edge = row.recv.edge)
    (near : row.recv.edge.val - row.recv.next.val ≤ 1073741824) :
    Fld.window_offered.holds deviceMtu lwB lwE l nm row' inc' := by
  intro live' synced'
  obtain ⟨rs, before, at_, -⟩ := recv live synced
  obtain ⟨rs', is', at'⟩ := after live' synced'
  subst log
  rw [proto_procInc, List.append_assoc] at is' ⊢
  rw [edge]
  exact (offered live synced).received syn before at_ (read.trans at_.symm)
    (fun s is => by rwa [Option.some.inj (is.symm.trans is')]) up (by omega)
    fun e member => by obtain ⟨_, rfl⟩ := cwndOnly_proj react e member; exact ⟨rfl, rfl⟩

end TcpLayerTopDataGeneralGoAckObs

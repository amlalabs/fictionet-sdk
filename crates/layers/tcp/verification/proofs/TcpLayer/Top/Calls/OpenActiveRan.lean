import TcpLayer.Top.Join.ResolutionSettleMeets

/-! # An active OPEN that was answered with a name ran the host's call -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

theorem open_active_ran {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {memoryOf : TcpProtoSpec.HostCalls.RowPlaces → Option (memory.RowMemory Bf Rn)} {deviceMtu : U32}
    {host next : Tcp M Bf Rn Rw Ow} {now : U64} {place : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    {data : Slice U8} {nm : fictionet_interface_streams.tcp.TcpName} {out : List U8}
    (ran : (TcpLayerTopJoin.tcpHostApiWithSettleOn mem memoryOf deviceMtu).call host now
      (.inl (.OpenActive place la lp ra rp, data)) = ok (.inl (.Named nm, out), next)) :
    Tcp.host_call mem host now (.OpenActive place la lp ra rp) = ok (.Named nm, next) := by
  obtain ⟨⟨_, _⟩, called, is⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, called, is'⟩ := Library.bind_ok_inv
    ((TcpLayerTopInv.tcpHostApi_call_other mem (c := .OpenActive place la lp ra rp) trivial).symm.trans called)
  cases Library.ok_inj is'
  cases Library.ok_inj is
  exact called

end TcpTop

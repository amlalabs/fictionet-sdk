import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOutcome
import UdpLayer.Top.PullSelect

/-! # Native UDP `prepare` that asked IP for nothing

It had nothing to send, a SEND error owed included, or the datagram next on the row it
chose has to be judged by `pull` first. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- Every queue, lookup and owed report stays, whatever `prepare` answers. -/
theorem PublicSourceState.prepare_kept {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {now : U64}
    {answer : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (run : udpPrepare mem u now = ok (answer, u')) :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged entries refusal :=
  have ⟨frame, count, rows⟩ := udp_prepare_kept (udpRowsOkOfLawful storage.rows) st.body.count run
  st.with_selection (udpRowsOkOfLawful storage.rows) frame count rows

end StackGlue.Poll

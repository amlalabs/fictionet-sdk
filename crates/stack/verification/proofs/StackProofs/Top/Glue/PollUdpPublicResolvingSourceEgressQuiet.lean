import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame

/-! # A native `udp_step` that asked IP for nothing

`prepare` had nothing to send, a SEND error owed included, or it took a head and
the device had no room. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

open private prepare_of_owed prepare_chose_none from StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- `prepare` answered nothing: every queue, lookup and owed report stays. -/
theorem PublicSourceState.prepare_none {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {now : U64}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (run : udpPrepare mem u now = ok (none, u')) :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups refusal := by
  have laws := udpRowsOkOfLawful storage.rows
  by_cases free : u.send_error = none
  · obtain ⟨s1, r, select⟩ := udp_select_run laws st.body.count now
    obtain rfl := prepare_chose_none free select run
    refine st.with_selection laws ?_ select.count select.rows
    have frame := select.frame
    unfold UdpPullFrame at frame ⊢
    conv_lhs => rw [frame]
  · obtain ⟨_, rfl⟩ := prepare_of_owed free run
    exact st.with_selection laws (by unfold UdpPullFrame; rfl) st.body.count fun i _ => .refl mem _ i

end StackGlue.Poll

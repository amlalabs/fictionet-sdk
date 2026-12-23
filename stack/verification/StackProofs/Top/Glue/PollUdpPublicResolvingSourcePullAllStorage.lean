import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAll

/-! # `pull_all` on the public history, on owned and on borrowed storage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

variable (TM TE B G C O : Type) in
/-- Every `pull_all` that returns, from any sockets a public history describes. -/
def PublicSourcePullAllReturns (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop :=
  ∀ {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {now : U64} {history : PublicSourceHistory}
    {before : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {us : UdpSocks} {handed : Bool},
    facts₀.sendFacts = sendFactsOf c₀ → history.OnRows udp c₀ facts₀ n before →
    sockets.udp.UdpSockets.pull_all udp before.udp now = ok (handed, us) →
    ∃ final, PublicSourcePulledAll udp c₀ facts₀ n now history before.udp final us ∧
      final.OnRows udp c₀ facts₀ n { before with udp := us } ∧
      ∃ ordinary log, final.ordinary = history.ordinary ++ ordinary ∧ final.log = history.log ++ log

theorem publicSource_pull_all_owned (TM TE B G C O : Type) (boot : Bootstrap) :
    PublicSourcePullAllReturns TM TE B G C O (vecUdpSocketsMemory boot) := by
  intro _ _ _ _ _ _ _ _ sendFacts initial run
  exact publicSource_pull_all_on_rows (vecUdpStorageLaws boot) sendFacts initial run

theorem publicSource_pull_all_borrowed (TM TE B G C O : Type) (boot : Bootstrap) :
    PublicSourcePullAllReturns TM TE B G C O (borrowUdpSocketsMemory boot) := by
  intro _ _ _ _ _ _ _ _ sendFacts initial run
  exact publicSource_pull_all_on_rows (borrowUdpStorageLaws boot) sendFacts initial run

#print axioms publicSource_pull_all_owned
#print axioms publicSource_pull_all_borrowed

end StackGlue.Poll

import StackProofs.Top.Glue.PollUdpColdWildcardManySyncReturn
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookup

/-! # A slow sync that starts with nothing owed notes nothing in the sockets' entries

Each report it hands up is of a datagram that no longer fits, and such a report names no socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM TE UM UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem sync_sockets_slow_entries {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {history : PublicSourceHistory}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) (addresses : UdpAddressesLawful udp)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) (sources : StackUdpSourcesValid s.stack)
    (rows : history.OnRows udp c₀ facts₀ n ss) (free : ss.udp.udp.send_error = none)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') : ss'.udp.entries = ss.udp.entries := by
  obtain ⟨_, post, _, _, native⟩ := publicSource_sync_sockets_slow_on_rows storage addresses sendFacts sources rows run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, receipt, _⟩ := native.stages
  obtain ⟨_, _, _, _, preReports, postReports, set_, prePulls, sized, postPulls, noted⟩ := native.ret.noted
  obtain rfl := Library.ok_inj (receipt.steps.setAddresses.symm.trans set_)
  obtain ⟨rfl, rfl⟩ := prePulls.idle (by exact free)
  obtain ⟨_, rfl⟩ := receipt.preDrain.toPulls.idle (by exact free)
  obtain rfl := Library.ok_inj (receipt.steps.setSizes.symm.trans sized)
  obtain ⟨rfl, _⟩ := receipt.postDrain.toPulls.unique postPulls
  have quiet : udpReportNotes ([] ++ post.map (·.report)) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun report here => ?_
    obtain ⟨d, taken, rfl⟩ := List.mem_map.mp here
    simp [PublicSourceDrop.report, native.postSize d taken]
  exact congrArg (·.entries) (noted.unnoted quiet)

#print axioms sync_sockets_slow_entries

end StackGlue.Poll

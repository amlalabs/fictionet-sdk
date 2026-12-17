import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoOptionsPair
import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptedIdentity
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAnchor

/-! Exact native slot-table metadata after both reached echo options calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The two native options calls preserve the original slot identities and
the optional spare entry. The returned table contains the actual updated
entries from the calls, including their changed settings. -/
theorem loopback_echo_options_pair_table
    (before : AppVecSockets) (hServer hClient : sockets.TcpHandle)
    (server originalClient client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (serverEntry clientEntry oldServer oldClient : sockets.TcpEntry)
    (spareEntry : Option sockets.TcpEntry)
    (entries : before.tcp.entries.slice.val = loopbackEntriesList oldServer oldClient spareEntry)
    (serverId : LoopbackTcpEntryIdentity before hServer 0#u32 1#u64 oldServer)
    (clientId : LoopbackTcpEntryIdentity before hClient 1#u32 2#u64 oldClient)
    (first : sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before.tcp hServer
      loopbackEchoTcpOptions = ok (.Ok (),
        loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry server originalClient extra))
    (second : sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory
      (loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry server originalClient extra)
      hClient loopbackEchoTcpOptions = ok (.Ok (),
        loopbackEchoOptionsWritebackOf
          (loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry server originalClient extra)
          1#usize clientEntry server client extra)) :
    let both := loopbackEchoOptionsWritebackOf
      (loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry server originalClient extra)
      1#usize clientEntry server client extra
    let accepted := { serverEntry with settings := sockets.tcp.Settings.OPENED }
    let live := { clientEntry with settings := sockets.tcp.Settings.OPENED }
    both.entries.slice.val = loopbackEntriesList accepted live spareEntry ∧
    both.set = before.tcp.set ∧
    accepted.generation < core.num.U32.MAX ∧ sockets.tag_of both.set accepted.generation = ok hServer.tag ∧
    live.state = .Named ∧ live.tag = hClient.tag := by
  let serverSet := loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry server originalClient extra
  let both := loopbackEchoOptionsWritebackOf serverSet 1#usize clientEntry server client extra
  let accepted := { serverEntry with settings := sockets.tcp.Settings.OPENED }
  let live := { clientEntry with settings := sockets.tcp.Settings.OPENED }
  have serverTable : serverSet.entries.slice.val = loopbackEntriesList accepted oldClient spareEntry := by
    change (before.tcp.entries.slice.set_opt 0#usize (some accepted)).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some, entries]
    cases spareEntry <;> rfl
  have bothTable : both.entries.slice.val = loopbackEntriesList accepted live spareEntry := by
    change (serverSet.entries.slice.set_opt 1#usize (some live)).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some, serverTable]
    cases spareEntry <;> rfl
  have entriesLaw : Machines.Storage.SliceLawful vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst :=
    fun v => ⟨v.slice, fun s => alloc.vec.Vec.mk s, rfl, rfl, fun _ _ => rfl⟩
  have metadata := (tcpSockets_set_options_metaEq entriesLaw first).2.2.trans
    (tcpSockets_set_options_metaEq entriesLaw second).2.2
  obtain ⟨es, esRead, _, atMeta⟩ := metadata before.tcp.entries.slice rfl
  have esEq : both.entries.slice = es := Result.ok_injective esRead
  cases esEq
  have serverRead : both.entries.slice[0#usize]? = some accepted := by
    change both.entries.slice.val[0]? = _
    rw [bothTable]
    cases spareEntry <;> rfl
  have clientRead : both.entries.slice[1#usize]? = some live := by
    change both.entries.slice.val[1]? = _
    rw [bothTable]
    cases spareEntry <;> rfl
  have gen := (atMeta 0#usize oldServer accepted serverId.read serverRead).2.2
  obtain ⟨named, tag, _⟩ := atMeta 1#usize oldClient live clientId.read clientRead
  refine ⟨bothTable, rfl, ?_, ?_, named.trans clientId.named, tag.trans clientId.tag⟩
  · change accepted.generation < core.num.U32.MAX
    rw [gen]
    exact serverId.generationLt
  · change sockets.tag_of before.tcp.set accepted.generation = ok hServer.tag
    rw [gen]
    exact serverId.tagOf

#print axioms loopback_echo_options_pair_table

end StackGlue.Poll

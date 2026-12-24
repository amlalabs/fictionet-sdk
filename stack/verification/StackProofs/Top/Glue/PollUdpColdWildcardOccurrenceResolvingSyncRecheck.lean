import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSync

/-! # One queued wildcard over a slow sync, on the native rows

It keeps its row, its index and its octets. The sync writes its source check and
nothing else of it, and its row waits for the lookup it waited for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Recheck

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev rows (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The entry of the wildcard `old` in `u` and in `final`: one row, one index, one
byte ring. The check in `final` is the one native code writes with the sources of
`live`, and it is the one the tracker has. -/
def ColdWildcardNativeRecheck (mem : memory.Memory UM U P Rows Addr) (live : UdpLiveCfg)
    (u final : UdpState) (old : ColdWildcardTracked) : Prop :=
  ∃ sock es met pay m check sock' es' met' m' check',
    (rows mem).row u.rows old.occ.slot = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay ∧
    es[old.pos]? = some m ∧ old.phase.queuedCheck = some check ∧ ColdWildcardEntryMatch old.occ check pay.val m ∧
    (rows mem).row final.rows old.occ.slot = ok (some sock') ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock'.tx es' met' pay ∧
    es'[old.pos]? = some m' ∧ QueueRechecked live.s4 live.s6 live.addrs m m' ∧
    (old.rechecked live.s4 live.s6).phase.queuedCheck = some check' ∧
    ColdWildcardEntryMatch old.occ check' pay.val m'

end Recheck

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Every tracked wildcard of a reached resolving state has a queued phase. An
outstanding refusal is never a queued wildcard. -/
theorem ColdWildcardResolvingHistory.queued_check
    {history : ColdWildcardResolvingHistory} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (reached : history.At udp c₀ facts₀ n ss)
    {t : ColdWildcardTracked} (tracked : t ∈ history.base.tracked) :
    t.phase.queuedCheck.isSome = true := by
  obtain ⟨_, _, _, _, state⟩ := reached
  have phase := state.body.queuedPhase t tracked
  unfold ColdWildcardTracked.QueuedPhase at phase
  cases h : t.phase <;> simp_all [ColdWildcardPhase.queuedCheck]

/-- The native recheck of every wildcard queued before the sync. -/
theorem ColdWildcardResolvingSynced.native_recheck
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {oldAddrs : UdpEffect.AddressLists}
    (initial : history.At udp c₀ facts₀ n ss)
    (synced : ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history oldAddrs)
    {t : ColdWildcardTracked} (tracked : t ∈ history.base.tracked) :
    ColdWildcardNativeRecheck udp.fictionet_layer_udpmemoryMemoryInst (udpSyncLive s.stack)
      ss.udp.udp ss'.udp.udp t := by
  obtain ⟨_, _, _, _, state⟩ := initial
  obtain ⟨inside, sock, read⟩ := state.body.present t tracked
  obtain ⟨es, met, pay, queue⟩ := (state.body.fifo _ sock inside read).tx
  obtain ⟨sock', es', met', read', view', checked, _⟩ := synced.table.row _ sock es met pay read queue.view
  obtain ⟨m, m', check, check', here, here', was, is_, before, after, _⟩ :=
    queue.rechecked_entry checked tracked rfl
  obtain ⟨lt, at_⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨lt', at'⟩ := List.getElem?_eq_some_iff.mp here'
  have step := (List.forall₂_iff_get.mp checked).2 t.pos lt lt'
  rw [List.get_eq_getElem, List.get_eq_getElem, at_, at'] at step
  exact ⟨sock, es, met, pay, m, check, sock', es', met', m', check', read, queue.view, here, was, before,
    read', view', here', step, is_, after⟩

/-- A row whose first wildcard waits for a lookup, or whose lookup has failed, has
the same native wait after the sync, its token included. -/
theorem ColdWildcardResolvingSynced.tokens_kept
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {oldAddrs : UdpEffect.AddressLists}
    (initial : history.At udp c₀ facts₀ n ss)
    (synced : ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history oldAddrs)
    {i : Usize} (waits : history.lookups i ≠ .none) :
    ∃ t ∈ history.base.tracked, t.occ.slot = i ∧ t.pos = 0 ∧ ∃ sock sock',
      (rows udp.fictionet_layer_udpmemoryMemoryInst).row ss.udp.udp.rows i = ok (some sock) ∧
      sock.wait_v6 = (history.lookups i).native ∧
      (rows udp.fictionet_layer_udpmemoryMemoryInst).row ss'.udp.udp.rows i = ok (some sock') ∧
      sock'.wait_v6 = (history.lookups i).native := by
  obtain ⟨_, _, _, _, state⟩ := initial
  obtain ⟨t, tracked, slot, head, _⟩ := state.body.lookupHead i waits
  obtain ⟨_, sock, read⟩ := state.body.present t tracked
  rw [slot] at read
  have wait := state.body.waiting waits read
  obtain ⟨sock', read', kept⟩ := synced.waits i sock read
  exact ⟨t, tracked, slot, head, sock, sock', read, wait, read', kept.trans wait⟩

/-- The sync hands up no report. One owed before it is owed after it, for the same row. -/
theorem ColdWildcardResolvingSynced.report_kept
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {oldAddrs : UdpEffect.AddressLists}
    (synced : ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history oldAddrs) :
    ss'.udp.udp.send_error = ss.udp.udp.send_error ∧ ss'.udp.udp.send_error_at = ss.udp.udp.send_error_at := by
  constructor <;> rw [synced.table.fields]

#print axioms ColdWildcardResolvingHistory.queued_check
#print axioms ColdWildcardResolvingSynced.native_recheck
#print axioms ColdWildcardResolvingSynced.tokens_kept
#print axioms ColdWildcardResolvingSynced.report_kept

end StackGlue.Poll

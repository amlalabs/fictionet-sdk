import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative
import StackProofs.Top.Glue.PollPublicRoutedUdpFacade
import StackProofs.Top.Glue.PollUdpColdWildcardManyAppendReadyBody

/-! # Public UDP calls that change no row, while IPv6 lookups are active

The same history describes the returned sockets: both runs, every tracked
wildcard, every lookup and its log, and an owed refusal stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A refused `send_slice`, whatever the reason. -/
theorem coldWildcardResolving_send_refused_of_run
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {data : Slice U8} {to_ : sockets.udp.UdpTo} {why : sockets.udp.UdpSendError}
    (initial : history.At udp c₀ facts₀ n set)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp set.udp st handle data to_ = ok (.Err why, us')) :
    UdpSendSliceCall udp set.udp st handle data to_ (.Err why) us' ∧
      UdpRowsExtEq (udpMemOf udp) set.udp.udp us'.udp ∧
      history.At udp c₀ facts₀ n { set with udp := us' } := by
  obtain ⟨refused, same_, fields⟩ := udp_send_slice_refused_of_run storage entriesLaw ran
  exact ⟨refused, same_, initial.same_rows storage (by rw [fields]) same_⟩

/-- `set_options`, accepted or refused. It writes no cached source check and no
lookup: the whole UDP state is the one before. -/
theorem coldWildcardResolving_set_options_of_run
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {options : sockets.udp.UdpOptions} {answer : core.result.Result Unit sockets.udp.UdpOptionsError}
    (initial : history.At udp c₀ facts₀ n set)
    (ran : sockets.udp_calls.UdpSockets.set_options udp set.udp handle options = ok (answer, us')) :
    UdpOptionsSet udp set.udp us' handle options answer ∧ us'.udp = set.udp.udp ∧
      history.At udp c₀ facts₀ n { set with udp := us' } := by
  obtain ⟨done, fields⟩ := udp_set_options_of_run entriesLaw ran
  have same_ : us'.udp = set.udp.udp := by rw [fields]
  exact ⟨done, same_, initial.same_udp (by rw [fields]) same_⟩

theorem coldWildcardResolving_take_error_of_run
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle}
    (initial : history.At udp c₀ facts₀ n set)
    (ran : sockets.udp_calls.UdpSockets.take_error udp set.udp handle = ok (answer, us')) :
    UdpErrorTaken udp set.udp us' handle answer ∧ us'.udp = set.udp.udp ∧
      history.At udp c₀ facts₀ n { set with udp := us' } := by
  obtain ⟨done, fields⟩ := udp_take_error_of_run entriesLaw ran
  have same_ : us'.udp = set.udp.udp := by rw [fields]
  exact ⟨done, same_, initial.same_udp (by rw [fields]) same_⟩

/-- What `status` says of the queues the history describes: `es` are the native
entries of the row's send queue, wildcards included, and `held` the datagrams
the model holds for its port. -/
theorem coldWildcardResolving_status_of_run
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {handle : sockets.UdpHandle}
    {status : sockets.udp.UdpStatus}
    (initial : history.At udp c₀ facts₀ n set) (laws : UdpStorageLaws (udpMemOf udp))
    (ran : sockets.udp_calls.UdpSockets.status udp set.udp handle = ok (.Ok status)) {slot : Usize} {row : Socket U P}
    (rowOf : sockets.udp.UdpSockets.row_of udp set.udp handle = ok (.Ok slot))
    (rowAt : (udpRowsOf udp).row set.udp.udp.rows slot = ok (some row)) :
    ∃ es met, ∃ pay : Slice U8, ∃ rs met', ∃ pay' : Slice U8,
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.rx rs met' pay' ∧
      (∀ t ∈ history.base.tracked, t.occ.slot = slot → t.pos < es.length) ∧
      status.endpoint = ⟨row.address, row.port⟩ ∧
      (status.is_open = true ↔ row.port ≠ 0#u16) ∧
      (status.can_send = true ↔ es.length < set.udp.queue_entries.val) ∧
      (status.can_recv = true ↔ rs ≠ []) := by
  obtain ⟨_, _, q, tagged, st⟩ := initial
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (rowAt.symm.trans (laws.rows.2.2.1 _ _ slot st.body.count (Nat.le_of_not_lt past)))
  obtain ⟨_, ⟨rs, met', pay', rx⟩, es, met, pay, tx⟩ := st.body.fifo slot row inside rowAt
  refine ⟨es, met, pay, rs, met', pay', tx.view, rx.view, tx.tracked_lt, ?_⟩
  cases udp_status_of_run ran with
  | missing slot' rowOf' noRow =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (rowOf'.symm.trans rowOf))
    cases Library.ok_inj (noRow.symm.trans rowAt)
  | read slot' row' _ _ rowOf' rowAt' =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (rowOf'.symm.trans rowOf))
    obtain rfl := Option.some.inj (Library.ok_inj (rowAt'.symm.trans rowAt))
    refine ⟨rfl, by simp, ?_, ?_⟩
    · rw [decide_eq_true_iff, ← tx.view.len]; exact Iff.rfl
    · rw [decide_eq_true_iff, ← List.length_pos_iff, ← rx.view.len]; exact Iff.rfl

/-- The calls of the facade that keep the UDP state, with a refused
`send_written` and a refused `bind` as recorded there. -/
theorem NativeUdpFacadeCall.preserves_resolving
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {us' : UdpSocks}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (call : NativeUdpFacadeCall udp set.udp us') (table : UdpSocketTableInv udp set.udp)
    (tag : call.handle.tag ≠ 0#u64) (initial : history.At udp c₀ facts₀ n set) :
    UdpSocketTableInv udp us' ∧ UdpRowsExtEq (udpMemOf udp) set.udp.udp us'.udp ∧
      history.At udp c₀ facts₀ n { set with udp := us' } := by
  have count : us'.count = set.udp.count := by
    cases call with
    | setOptions _ _ _ ran => rw [(udp_set_options_of_run entriesLaw ran).2]
    | takeIcmpError _ _ ran => rw [(udp_take_error_of_run entriesLaw ran).2]
    | bindRefused _ _ _ ran _ => exact (udpSockets_bind_preserves_tableInv storage.rows table tag ran).2.2.1
    | sendSliceRefused _ _ _ _ ran => rw [(udp_send_slice_refused_of_run storage entriesLaw ran).2.2]
    | sendWrittenRefused _ _ ran => exact
        (udpSockets_send_written_retained_outcome storage entriesLaw table tag ran).2.1
  obtain ⟨table', same_⟩ := call.rows_of_run storage entriesLaw table tag
  exact ⟨table', same_, initial.same_rows storage count same_⟩

#print axioms coldWildcardResolving_send_refused_of_run
#print axioms coldWildcardResolving_set_options_of_run
#print axioms coldWildcardResolving_take_error_of_run
#print axioms coldWildcardResolving_status_of_run
#print axioms NativeUdpFacadeCall.preserves_resolving

end StackGlue.Poll

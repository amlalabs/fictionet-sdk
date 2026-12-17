/-
Ring-buffer and receive-consume equivalence lemmas bridging slice-based TCP I/O
(`Ring.write` and `user.Conn.consume_nonempty`) to the in-place TCP host API
(`Ring.free_runs_mut` + `writtenOver` + `Ring.commit` and `user.Conn.consume`).
-/

import StackProofs.Top.Glue.PollPublicTcpLifecycleOpenOps
import StackProofs.Top.Glue.PollTcpRingWrites
import StackProofs.Lemmas.StackStorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (RingWf)
open TcpLayerTopDataRing (free_runs_write_spec ring_write_spec ring_front_spec
  ringBytes ringSlice ringSlice_getElem? ringSlice_length)
open TcpProtoSpec.HostCalls (writtenOver)
open StackEffect.StorageSliceVec

/-- The reached TCP row relation provides both native socket ring invariants. -/
theorem open_resolution_rows_ringWf
    {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws mem}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {t : fictionet_layer_tcp.Tcp TM B G C O} {g₃ h₃}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle mem tcpLaws tcpCfg tcpKey cookieKey deviceMtu t g₃ h₃)
    {at_ : Usize} {row : fictionet_layer_tcp.conn.Conn B G}
    (hRow : layer.Rows.row mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst t.rows at_ = ok (some row)) :
    TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.send_buffer ∧
      TcpLayerTopInv.RingWf (TcpLayerTopInv.bufLaw tcpLaws) row.recv_buffer := by
  obtain ⟨_, _, top, _, _, _, _⟩ := rel
  obtain ⟨_, _, hRowsPlus, _, _⟩ := top.witness
  obtain ⟨n, hCnt, _⟩ := hRowsPlus.1.count_ok
  have hLt : at_.val < n.val := by
    by_contra hGe
    have hNone := tcpLaws.rows.2.2.1 t.rows n at_ hCnt (by omega)
    rw [hRow] at hNone
    cases Library.ok_inj hNone
  have hSlot : TcpLayerTopInv.SlotSome mem t at_ row := ⟨n, hCnt, hLt, hRow⟩
  have hWf := hRowsPlus.1.slot_wf at_ row hSlot
  exact ⟨hWf.send_ring, hWf.recv_ring⟩

/-- The native TCP relation preserves the device MTU installed at the builder
or synchronization boundary. -/
theorem open_resolution_device_mtu
    {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws mem}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {t : fictionet_layer_tcp.Tcp TM B G C O} {g₃ h₃}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle mem tcpLaws tcpCfg tcpKey cookieKey deviceMtu t g₃ h₃) :
    t.device_mtu = deviceMtu := by
  obtain ⟨_, _, top, _, _, _, _⟩ := rel
  exact top.clock_inv.device_mtu_eq

/-- Borrowed `&mut [U8]` TCP buffers have injective `AsRef`. -/
theorem borrowBufferAsRefInjective :
    BufferAsRefInjective borrowTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst := by
  intro b₁ b₂ s h₁ h₂
  change ok b₁ = ok s at h₁
  change ok b₂ = ok s at h₂
  exact (Library.ok_inj h₁).trans (Library.ok_inj h₂).symm

/-- Owned `Vec<U8>` TCP buffers have injective `AsRef`. -/
theorem vecBufferAsRefInjective :
    BufferAsRefInjective vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst := by
  intro b₁ b₂ s h₁ h₂
  unfold vecTcpMemory at h₁ h₂
  dsimp only [core.convert.AsRef.as_ref, alloc.vec.Vec.Insts.CoreConvertAsRefSlice,
    alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref] at h₁ h₂
  cases b₁ with
  | mk s₁ =>
    cases b₂ with
    | mk s₂ =>
      exact congrArg alloc.vec.Vec.mk ((Library.ok_inj h₁).trans (Library.ok_inj h₂).symm)


#print axioms borrowBufferAsRefInjective
#print axioms vecBufferAsRefInjective
#print axioms ring_write_zero_eq
#print axioms ring_write_pos_eq_free_runs_commit
#print axioms user_conn_consume_eq_nonempty

#print axioms open_resolution_rows_ringWf
#print axioms open_resolution_device_mtu

end StackGlue.Poll

import StackProofs.Top.Glue.PollStandardOwnedUdpBind
import StackProofs.Top.Glue.PollUdpRetainedBundleState
import UdpLayer.Lemmas.Sim.Bind

/-! The native public binding and retained port-invariant boundary. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- Both wildcards bind successfully on the standard owned socket set.
The resulting duplicate receive ports violate the retained row invariant. -/
theorem standard_owned_udp_same_port_outside_retained
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (port : U16) (nonzero : port ≠ 0#u16) :
    ∃ (ss s₁ s₂ s₃ s₄ : AppVecSockets) (a b : sockets.UdpHandle),
      StandardOwnedSocketStart id tcpKey udpKey 0#u32 ss ∧
      StandardOwnedUdpPair ss s₁ s₂ a b ∧
      ownedUdpBind s₂ a port = ok (.Ok (), s₃) ∧
      ownedUdpBind s₃ b port = ok (.Ok (), s₄) ∧
      ∀ c facts n l h, ¬ RetainedUdpBundleRel (vecUdpMemory .Off) c facts n s₄.udp.udp l h := by
  obtain ⟨ss, start⟩ := standard_owned_socket_constructor_at_mtu id tcpKey udpKey 0#u32
  obtain ⟨a, b, s₁, s₂, pair⟩ := standard_owned_add_udp_pair start
  obtain ⟨s₃, s₄, row, first, second, rows, bound, _⟩ :=
    standard_owned_udp_pair_same_port start pair port nonzero
  refine ⟨ss, s₁, s₂, s₃, s₄, a, b, start, pair, first, second, ?_⟩
  intro c facts n l h live
  obtain ⟨q, tagged, st⟩ := live
  have read0 : (vecUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row
      s₄.udp.udp.rows 0#usize = ok (some row) := by
    simp only [vecUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
      alloc.vec.Vec.Insts.CoreConvertAsRefSlice, alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]
    change ok s₄.udp.udp.rows.slice.val[(0#usize : Usize).val]? = _
    rw [rows]
    rfl
  have read1 : (vecUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row
      s₄.udp.udp.rows 1#usize = ok (some row) := by
    simp only [vecUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
      alloc.vec.Vec.Insts.CoreConvertAsRefSlice, alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]
    change ok s₄.udp.udp.rows.slice.val[(1#usize : Usize).val]? = _
    rw [rows]
    rfl
  have card : n.val = 2 := by
    have count := st.body.count
    simp only [vecUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
      alloc.vec.Vec.Insts.CoreConvertAsRefSlice, alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok] at count
    change ok (Slice.len s₄.udp.udp.rows.slice) = ok n at count
    rw [← Library.ok_inj count]
    change s₄.udp.udp.rows.slice.val.length = 2
    rw [rows]
    rfl
  have noOverlap := st.body.apart 0#usize 1#usize row row (by rw [card]; decide)
    (by rw [card]; decide) read0 read1 (by rwa [bound]) (by rwa [bound]) (by decide)
  exact noOverlap (overlaps_refl _)

#print axioms standard_owned_udp_same_port_outside_retained

end StackGlue.Poll

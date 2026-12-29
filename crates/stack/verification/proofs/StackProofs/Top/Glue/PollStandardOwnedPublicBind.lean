import StackProofs.Top.Glue.PollStandardOwnedUdpBind
import StackProofs.Top.Glue.PollUdpSizesUnread

/-! # Two sockets bound through the interface, on owned storage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The binds of the two sockets, while the interface has no address: each is the bind of the table, and leaves the
interface's sizes there. -/
theorem standard_owned_udp_pair_public_bind {im : IpMemory} {fresh : ifaceOn! lm im} {id : U32}
    {tcpKey udpKey : Array U8 32#usize} {ss s₁ s₂ s₃ s₄ : AppVecSockets} {a b : sockets.UdpHandle} {portA portB : U16}
    (start : StandardOwnedSocketStart id tcpKey udpKey 0#u32 ss) (pair : StandardOwnedUdpPair ss s₁ s₂ a b)
    (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16) (apart : portA ≠ portB) (none_ : Unaddressed fresh.stack)
    (bindA : ownedUdpBind s₂ a portA = ok (.Ok (), s₃)) (bindB : ownedUdpBind s₃ b portB = ok (.Ok (), s₄)) :
    iface.InterfaceOf.bind_udp lm.mem im.mem vecTcpSocketsMemory (vecUdpSocketsMemory .Off) fresh s₂ a ⟨none, portA⟩ =
        ok (.Ok (), { s₂ with udp := sized s₃.udp fresh.stack.sizes }) ∧
      iface.InterfaceOf.bind_udp lm.mem im.mem vecTcpSocketsMemory (vecUdpSocketsMemory .Off) fresh
          { s₂ with udp := sized s₃.udp fresh.stack.sizes } b ⟨none, portB⟩ =
        ok (.Ok (), { s₂ with udp := sized s₄.udp fresh.stack.sizes }) := by
  obtain ⟨_, _, rowA, _, bindA', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rows₂, _, rows₃,
    _, _, quietA, quiet, frame⟩ := standard_owned_udp_pair_bind start pair portA portB nonzeroA nonzeroB apart
  obtain rfl := (Prod.mk.inj (Library.ok_inj (bindA.symm.trans bindA'))).2
  obtain ⟨_, _, udp, _, _, made, _, _, _, source4, source6, addresses, _⟩ := start.before_sync
  have native : s₂.udp.udp = udp := pair.native.trans (socket_set_new_fields made).udpLayerEq
  have cold₂ : UnsourcedTable (vecUdpSocketsMemory .Off) s₂.udp :=
    ⟨by rw [native]; exact addresses, by rw [native]; exact source4, by rw [native]; exact source6,
      rows_unsourced rfl rfl rfl rfl (by simp [rows₂, quiet])⟩
  have cold₃ : UnsourcedTable (vecUdpSocketsMemory .Off) s₃.udp :=
    ⟨by rw [frame]; exact cold₂.addresses, by rw [frame]; exact cold₂.source4, by rw [frame]; exact cold₂.source6,
      rows_unsourced rfl rfl rfl rfl (by simp [rows₃, quietA, quiet])⟩
  obtain ⟨_, ranA, rfl⟩ := ownedUdpBind_run bindA
  obtain ⟨_, ranB, rfl⟩ := ownedUdpBind_run bindB
  exact ⟨bind_udp_unsourced (vecUdpLayerRfcLawfulMeta .Off) rfl (fun _ _ => rfl) none_ cold₂ nonzeroA ranA,
    bind_udp_unsourced (next := sized _ fresh.stack.sizes) (vecUdpLayerRfcLawfulMeta .Off) rfl (fun _ _ => rfl) none_
      (cold₃.sized _) nonzeroB (bind_sized _ nonzeroB ranB)⟩

#print axioms standard_owned_udp_pair_public_bind

end StackGlue.Poll

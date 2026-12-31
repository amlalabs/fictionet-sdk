import UdpLayer.Inv.Sim

/-! # The size of the send queues

`QueuesWithin mem places octets s`: the send queue in row `i` of `s` has at most `places i` places for datagrams and at
most `octets` octets. It stays when each socket's send queue keeps its size (`SameRoom`, `QueuesWithin.kept`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The send queue of `new` has as many places for datagrams and as many octets as the one of `old`. -/
def SameRoom (old new : Socket M P) : Prop :=
  ∀ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst old.tx es met pay →
    ∃ es' met' pay', View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst new.tx es' met' pay' ∧
      met'.length = met.length ∧ pay'.length = pay.length

/-- Every send queue reads back, the one in row `i` with at most `places i` places, and each with at most `octets`
octets. -/
def QueuesWithin (places : Usize → Nat) (octets : Nat) (s : Udp X M P R AD) : Prop :=
  ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
      met.length ≤ places i ∧ pay.length ≤ octets

variable {mem}

theorem SameRoom.of_tx {old new : Socket M P} (tx : new.tx = old.tx) : SameRoom mem old new :=
  fun _ _ _ view => ⟨_, _, _, tx ▸ view, rfl, rfl⟩

theorem SameRoom.trans {old mid new : Socket M P} (first : SameRoom mem old mid) (second : SameRoom mem mid new) :
    SameRoom mem old new := fun _ _ _ view =>
  have ⟨_, _, _, view, places, octets⟩ := first _ _ _ view
  have ⟨_, _, _, view, places', octets'⟩ := second _ _ _ view
  ⟨_, _, _, view, places'.trans places, octets'.trans octets⟩

theorem QueuesWithin.kept {places : Usize → Nat} {octets : Nat} {s s' : Udp X M P R AD} (within : QueuesWithin mem places octets s)
    (kept : ∀ i new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some new) →
      ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧ SameRoom mem old new) :
    QueuesWithin mem places octets s' := fun i new read =>
  have ⟨old, before, room⟩ := kept i new read
  have ⟨_, _, _, view, most, all⟩ := within i old before
  have ⟨_, _, _, view, same_, same_'⟩ := room _ _ _ view
  ⟨_, _, _, view, same_.trans_le most, same_'.trans_le all⟩

end UdpLayerSim

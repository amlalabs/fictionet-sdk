import TcpLayer.Lemmas.NoHangs.Fixed.Choose
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # `prepare` keeps the arena counts

`prepare` chooses the next segment (`choose_len`, which keeps `Fixed`:
`choose_len_fixed`) and then writes only the built plan. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

/-- **`prepare` keeps the arena counts.** -/
theorem prepare_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {o : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    {count : Usize}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (h : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (o, s'))
    (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.layer_prepare_eq] at h
  obtain ⟨⟨o1, s1⟩, hcl, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hq := choose_len_fixed laws ⟨count, hcnt⟩ hcl hq
  fixed_walk

end TcpLayerNoHangs

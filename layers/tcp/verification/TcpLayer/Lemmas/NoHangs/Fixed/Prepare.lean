import TcpLayer.Lemmas.NoHangs.Fixed.Choose
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # `prepare` keeps the arena counts

`prepare` chooses the next segment (`choose_len`, which keeps `HostKept`:
`choose_len_kept`) and then writes only the built plan. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

/-- **`prepare` keeps the arena counts.** -/
theorem prepare_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {o : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    {count : Usize}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (h : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (o, s'))
    (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  obtain ⟨_, chosen⟩ := ((TcpEffect.Tcp.prepare_effect mem s now _ _).mp h).chosen_len
  exact choose_len_kept laws ⟨count, hcnt⟩ chosen hq

end TcpLayerNoHangs

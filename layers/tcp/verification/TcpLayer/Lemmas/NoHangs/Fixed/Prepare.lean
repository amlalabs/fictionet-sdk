import TcpLayer.Lemmas.NoHangs.Fixed.Owe
import TcpLayer.Lemmas.Queue.OwedKeeps
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # `prepare` keeps the arena counts

`prepare` chooses the next segment (`choose_len`) and then writes only the
built plan. `choose_len` keeps the row count
(`TcpLayerTopTimersProgress.choose_len_facts`), and the owed places: they
read only the owed ring, and owing a reply keeps them (`owed_same_only`), so
`TcpLayerQueue.choose_len_keeps` carries them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

/-- The owed places of a host read only its owed ring, and owing a reply keeps them. -/
theorem owed_same_only (laws : TcpStorageLaws mem) (s₁ : Tcp M Bf Rn Rw Ow) :
    TcpLayerQueue.OwedOnly mem (fun s => owedPlaces mem s = owedPlaces mem s₁) where
  frame := fun _ _ hq owed _ _ => (owedPlaces_congr owed).trans hq
  owe := fun h hq => (owe_with_ts_owed laws h).2.trans hq

/-- **`prepare` keeps the arena counts.** -/
theorem prepare_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {o : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    {count : Usize}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hfar : s.clock.val < seq.FAR.val)
    (h : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (o, s'))
    (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.layer_prepare_eq] at h
  obtain ⟨⟨o1, s1⟩, hcl, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨-, hc1, -, -⟩ :=
    TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s1 now o1 count hcnt hfar hcl
  have hq := hq.of_owed (hc1.trans hcnt.symm)
    (TcpLayerQueue.choose_len_keeps (owed_same_only laws s) s now o1 s1 rfl hcl)
  fixed_walk

end TcpLayerNoHangs

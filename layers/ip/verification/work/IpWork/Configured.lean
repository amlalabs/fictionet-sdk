import FictionetLayerIpCounted.Ip_configured

/-! # Work of refreshing the configuration

The storage callback exposes the table capacity; filling the table takes
one step for each element. All other calls have constant bounds. -/

open Aeneas Aeneas.Std Result

counted_work fictionet_layer_ip.Counted.Ip.configured {n : Nat}
  (hSize : ∀ s back,
    memoryMemoryInst.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut self.host.pmtu4 =
      ok (s, back) → (Slice.len s).val ≤ n)

#check @fictionet_layer_ip.Counted.Ip.configured.work

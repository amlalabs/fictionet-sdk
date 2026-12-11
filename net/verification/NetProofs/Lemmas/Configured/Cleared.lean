import StackProofs.Lemmas.StackMemory
import IpLayer.Effect.Configured
import LinkLayer.Inv.State.Memory

/-! # `Ip::configured` on the stack's IP: the IPv4 path MTU cache it writes

`Ip::configured` empties the IPv4 path MTU cache. On the stack's arrays what
it writes there is every place empty, whatever the cache held. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- Emptying a whole IPv4 path MTU cache of the stack gives every place empty. -/
theorem fill_pmtu4 (a : Std.Array PathMtu4 61#usize) :
    ∃ s, core.slice.Slice.fill PathMtu4.Insts.CoreCloneClone a.to_slice NO_PMTU4 = ok s ∧
      s.val = List.replicate 61 NO_PMTU4 := by
  obtain ⟨cleared, fill, -, val⟩ := ok_of_spec
    (core.slice.Slice.fill.spec PathMtu4.Insts.CoreCloneClone a.to_slice NO_PMTU4
      (by change (ok NO_PMTU4 : Result PathMtu4) ⦃ e => e = NO_PMTU4 ⦄; simp))
  have hlen : a.to_slice.length = 61 := by
    simp [Slice.length, Std.Array.val_to_slice, a.property]
  exact ⟨cleared, fill, by rw [val, hlen]⟩

/-- What `Ip::configured` reads and writes of the stack's IPv4 path MTU cache:
the cache as a slice, its write-back, and every place empty. -/
theorem configured_cleared {R MB : Usize} {ip out : StackEffect.StackIp R MB}
    {w : IpEffect.ConfiguredWitness (Std.Array PathMtu4 61#usize)}
    (r : IpEffect.ConfiguredRun (StackEffect.stackMem R MB) ip out w) :
    w.slots = ip.host.pmtu4.to_slice ∧ w.back = LinkLayerState.arrayMutBack ip.host.pmtu4 ∧
      w.cleared.val = List.replicate 61 NO_PMTU4 := by
  have hmut : (StackEffect.stackMem R MB).coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst.as_mut ip.host.pmtu4 =
      ok (ip.host.pmtu4.to_slice, LinkLayerState.arrayMutBack ip.host.pmtu4) := rfl
  have pair := r.cacheMut
  rw [hmut, ok.injEq, Prod.mk.injEq] at pair
  obtain ⟨hs, hb⟩ := pair
  obtain ⟨cleared, fill, val⟩ := fill_pmtu4 ip.host.pmtu4
  have hc := r.cacheFill
  rw [← hs, fill, ok.injEq] at hc
  exact ⟨hs.symm, hb.symm, hc ▸ val⟩

/-- The IPv4 path MTU cache `Ip::configured` writes on the stack's IP: every
place empty. -/
theorem configured_pmtu4 {R MB : Usize} {ip out : StackEffect.StackIp R MB}
    {w : IpEffect.ConfiguredWitness (Std.Array PathMtu4 61#usize)}
    (r : IpEffect.ConfiguredRun (StackEffect.stackMem R MB) ip out w) :
    (w.back w.cleared).val = List.replicate 61 NO_PMTU4 := by
  obtain ⟨-, hb, hc⟩ := configured_cleared r
  rw [hb, LinkLayerState.arrayMutBack_val _ _ (by rw [hc, List.length_replicate]; rfl), hc]

end NetConfigured

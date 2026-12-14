import TcpLayer.Top.Join.ResolutionHost.HostOpen
import TcpLayer.Lemmas.Walk

/-! # Active OPEN keeps already accounted resolution waiters -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem waiter_host_open_active (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {at_ : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16} {mtu : U32}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_open_active mem s now at_ (la, lp) (ra, rp) mtu = ok (x, s')) :
    WaiterKept mem s s' := by
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  simp only [TcpEffect.open_active_on_device_eq] at run
  repeat' (first
    | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .refl _)
    | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
    | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
    | (split at run))
  all_goals
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    first
    | exact (waiter_flush_row_reset laws (by assumption)).trans (.of_vacant laws (by assumption) rfl)
    | refine (waiter_flush_row_reset laws (by assumption)).trans
        (.of_write laws (by assumption) rfl (Or.inr ?_))
      exact congrArg Prod.snd ((TcpEffect.open_active_with_mtu_waiter (by assumption)).2 _ rfl)
    | exact (waiter_flush_row_reset laws (by assumption)).trans
        (.of_write laws (by assumption) rfl (Or.inl (congrArg TcpEffect.waiter
          ((TcpEffect.open_active_with_mtu_waiter (by assumption)).1 _ rfl))))

end TcpLayerTopJoin

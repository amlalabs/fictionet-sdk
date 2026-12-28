import TcpLayer.Top.Join.ResolutionHost.HostOpen
import TcpLayer.Lemmas.Walk

/-! # Active OPEN takes its place or keeps the rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem callRows_host_open_active (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {now : U64} {at_ : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16} {mtu : U32}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer} {call}
    (run : Tcp.host_open_active mem s now at_ (la, lp) (ra, rp) mtu = ok (x, s')) :
    CallRows mem s s' call x := by
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  simp only [TcpEffect.open_active_on_device_eq] at run
  repeat' (first
    | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
       exact .of_rowsKept (.refl _) (fun _ _ named => by cases named) fun _ _ taken => by cases taken)
    | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
    | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
    | (split at run))
  all_goals
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    first
    | exact .of_rowsKept ((rowsKept_flush_resets_first laws (by assumption)).1.trans (.of_vacant laws (by assumption) rfl))
        (fun _ _ named => by cases named) fun _ _ taken => by cases taken
    | exact .of_open laws (rowsKept_flush_resets_first laws (by assumption)) (by assumption) (by assumption) rfl
        ((TcpEffect.open_active_with_mtu_waiter (by assumption)).2 _ rfl)
        (TcpEffect.open_active_with_mtu_listening (by assumption))
        (TcpEffect.open_active_with_mtu_front (by assumption)) rfl counted
    | exact .of_rowsKept ((rowsKept_flush_resets_first laws (by assumption)).1.trans
        (.of_write laws (by assumption) rfl (.of_waiter (TcpEffect.Keeps.of_eq
          ((TcpEffect.open_active_with_mtu_waiter (by assumption)).1 _ rfl)))))
        (fun _ _ named => by cases named) fun _ _ taken => by cases taken

end TcpLayerTopJoin

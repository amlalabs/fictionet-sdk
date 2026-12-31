import Library
import TcpLayer.Effect.Tcp.Settle

/-! # `Tcp::settle` answers no before it changes anything -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.settle_refused {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} (run : Tcp.settle mem before at_ = ok (false, after)) : after = before := by
  rw [Tcp.settle_eq] at run
  obtain ⟨row, _, run⟩ := Library.bind_ok_inv run
  cases row with
  | none => exact (Library.ok_pair_inj run).2.symm
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact (Library.ok_pair_inj run).2.symm
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
        cases o1 with
        | none => cases (Library.ok_pair_inj run).1
        | some =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).1
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · exact (Library.ok_pair_inj run).2.symm
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
          cases o1 with
          | none => cases (Library.ok_pair_inj run).1
          | some =>
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            cases (Library.ok_pair_inj run).1

end TcpEffect

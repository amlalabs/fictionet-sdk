import FictionetLayerTcp.Groups.stream_Tcp_named_mut
import TcpLayer.Effect.Stream.Named
import Library

/-! A mutable name returns a live row and a way to put it back in its slot.
`named_mut_effect` is the only proof that unfolds `stream.Tcp.named_mut`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

inductive NamedMutRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) :
    Option (conn.Conn Bf Rn) → (Option (conn.Conn Bf Rn) → Tcp M Bf Rn Rw Ow) → Prop
  | missing {restore}
      (lookup : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot.row = ok (none, restore)) :
      NamedMutRun mem s slot none (fun _ => { s with rows := restore none })
  | stale {row restore}
      (lookup : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot.row = ok (some row, restore))
      (expired : ¬ namesLiveRow slot row) :
      NamedMutRun mem s slot none (fun _ => { s with rows := restore (some row) })
  | live {row restore}
      (lookup : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot.row = ok (some row, restore))
      (current : namesLiveRow slot row) :
      NamedMutRun mem s slot (some row) (fun replacement =>
        { s with rows := restore (replacement.orElse (fun _ => some row)) })

theorem named_mut_effect (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName)
    (out : Option (conn.Conn Bf Rn)) (back : Option (conn.Conn Bf Rn) → Tcp M Bf Rn Rw Ow) :
    stream.Tcp.named_mut mem s slot = ok (out, back) ↔ NamedMutRun mem s slot out back := by
  classical
  have effect : stream.Tcp.named_mut mem s slot = (do
      let (row, restore) ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot.row
      let current := row.filter fun candidate => decide (namesLiveRow slot candidate)
      ok (current, fun replacement => { s with
        rows := restore (if current.isSome then replacement.orElse (fun _ => row) else row) })) := by
    unfold stream.Tcp.named_mut
    congr 1
    funext input
    obtain ⟨row, restore⟩ := input
    cases row with
    | none => rfl
    | some row =>
      by_cases generation : row.generation = slot.generation
      · cases state : row.incarnation.state <;> simp [Option.filter, state, generation, namesLiveRow]
        all_goals
          funext replacement
          cases replacement <;> rfl
      · have different : row.generation.val ≠ slot.generation.val :=
          fun eq => generation (UScalar.eq_of_val_eq eq)
        cases state : row.incarnation.state <;>
          simp [Option.filter, state, generation, different, namesLiveRow]
  rw [effect]
  constructor
  · intro run
    obtain ⟨⟨row, restore⟩, lookup, answer⟩ := Library.bind_ok_inv run
    dsimp only at answer
    cases row with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj answer
      exact .missing (lookup := lookup)
    | some row =>
      by_cases current : namesLiveRow slot row
      · have yes : ok (some row, fun replacement =>
            { s with rows := restore (replacement.orElse (fun _ => some row)) }) = ok (out, back) := by
          simpa [Option.filter, current] using answer
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj yes
        exact .live (lookup := lookup) (current := current)
      · have no : ok (none, fun _ => { s with rows := restore (some row) }) = ok (out, back) := by
          simpa [Option.filter, current] using answer
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj no
        exact .stale (lookup := lookup) (expired := current)
  · intro run
    match run with
    | .missing (lookup := lookup) => rw [lookup, bind_ok]; rfl
    | .stale (lookup := lookup) (expired := expired) => simp [lookup, Option.filter, expired]
    | .live (lookup := lookup) (current := current) => simp [lookup, Option.filter, current]

theorem named_mut_live {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {slot : fictionet_interface_streams.tcp.TcpName} {row back}
    (named : stream.Tcp.named_mut mem s slot = ok (some row, back)) : namesLiveRow slot row := by
  match (named_mut_effect mem s slot (some row) back).mp named with
  | .live (lookup := _) (current := current) => exact current

end TcpEffect

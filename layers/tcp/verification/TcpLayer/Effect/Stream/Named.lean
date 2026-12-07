import FictionetLayerTcp.Groups.stream_Tcp_named
import Library
import TcpLayer.Effect.Conn.MatchesName

/-! A name finds its current row while that row is live.
`named_effect` is the only proof that unfolds `stream.Tcp.named`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

abbrev namesLiveRow (slot : fictionet_interface_streams.tcp.TcpName) (row : conn.Conn Bf Rn) : Prop :=
  row.incarnation.state ≠ .Closed ∧ row.generation = slot.generation ∧ row.orphaned = false

inductive NamedRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) : Option (conn.Conn Bf Rn) → Prop
  | missing (lookup : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot.row = ok none) :
      NamedRun mem s slot none
  | stale {row} (lookup : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot.row = ok (some row))
      (expired : ¬ namesLiveRow slot row) : NamedRun mem s slot none
  | live {row} (lookup : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot.row = ok (some row))
      (current : namesLiveRow slot row) : NamedRun mem s slot (some row)

theorem named_effect (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) (out : Option (conn.Conn Bf Rn)) :
    stream.Tcp.named mem s slot = ok out ↔ NamedRun mem s slot out := by
  classical
  have effect : stream.Tcp.named mem s slot = (do
      let row ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot.row
      ok (row.filter fun current => decide (namesLiveRow slot current))) := by
    unfold stream.Tcp.named
    congr 1
    funext lookup
    cases lookup with
    | none => rfl
    | some row =>
      dsimp only
      rw [conn.Conn.matches_name_eq]
      cases state : row.incarnation.state <;> cases owner : row.orphaned <;>
        by_cases generation : row.generation = slot.generation <;>
        simp [Option.filter, state, owner, generation, namesLiveRow]
  rw [effect]
  constructor
  · intro run
    obtain ⟨row, lookup, answer⟩ := Library.bind_ok_inv run
    cases row with
    | none =>
      obtain rfl := Library.ok_inj answer
      exact .missing (lookup := lookup)
    | some row =>
      by_cases current : namesLiveRow slot row
      · have eq : some row = out := by simpa [Option.filter, current] using Library.ok_inj answer
        subst out
        exact .live (lookup := lookup) (current := current)
      · have eq : none = out := by simpa [Option.filter, current] using Library.ok_inj answer
        subst out
        exact .stale (lookup := lookup) (expired := current)
  · intro run
    match run with
    | .missing (lookup := lookup) => simp only [lookup, bind_ok, Option.filter]
    | .stale (lookup := lookup) (expired := expired) => simp [lookup, Option.filter, expired]
    | .live (lookup := lookup) (current := current) => simp [lookup, Option.filter, current]

end TcpEffect

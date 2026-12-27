import FictionetLayerTcp.Groups.Tcp_flow_holds
import TcpLayer.Effect.Tcp.FlowOf
import StorageLaws

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type}
  (mem : memory.Memory M B E R O) (s : Tcp M B E R O) (at_ bucket : Usize)

/-- The table read either has no connection to classify or gives its bucket. -/
inductive FlowHoldsRun : Bool → Prop where
  | vacant (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok none) :
      FlowHoldsRun false
  | idle (row : conn.Conn B E)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (idle : row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen) : FlowHoldsRun false
  | other (row : conn.Conn B E)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (live : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen)
      (other : flowOf row.incarnation.ends.local_port row.incarnation.ends.remote_port ≠ bucket) : FlowHoldsRun false
  | holds (row : conn.Conn B E)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (live : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen)
      (holds : flowOf row.incarnation.ends.local_port row.incarnation.ends.remote_port = bucket) : FlowHoldsRun true

theorem flow_holds_effect (b : Bool) :
    Tcp.flow_holds mem s at_ bucket = ok b ↔ FlowHoldsRun mem s at_ bucket b := by
  constructor
  · intro run
    unfold Tcp.flow_holds at run
    generalize hread : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = read at run
    cases read with
    | vis _ _ => simp at run
    | div => simp at run
    | ret o =>
      cases o with
      | none =>
        simp at run
        subst b
        exact .vacant hread
      | some row =>
        cases hst : row.incarnation.state <;> simp [hst, flow_of_eq] at run
        case Closed => subst b; exact .idle row hread (Or.inl hst)
        case Listen => subst b; exact .idle row hread (Or.inr hst)
        all_goals
          have live : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen := by rw [hst]; simp
          cases b
          · exact .other row hread live (by simpa using run)
          · exact .holds row hread live (by simpa using run)
  · intro run
    unfold Tcp.flow_holds
    cases run with
    | vacant hread => simp [hread]
    | idle row hread idle => rcases idle with idle | idle <;> simp [hread, idle]
    | other row hread live other =>
      cases hst : row.incarnation.state <;> simp_all [flow_of_eq]
    | holds row hread live holds =>
      cases hst : row.incarnation.state <;> simp_all [flow_of_eq]

theorem flow_holds_ok
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∃ b, Tcp.flow_holds mem s at_ bucket = ok b := by
  obtain ⟨o, _, hread, _⟩ := laws.1 s.rows at_
  unfold Tcp.flow_holds
  rw [hread, bind_ok]
  cases o with
  | none => exact ⟨false, rfl⟩
  | some row =>
    cases hst : row.incarnation.state <;> simp [hst, flow_of_eq]

end TcpEffect

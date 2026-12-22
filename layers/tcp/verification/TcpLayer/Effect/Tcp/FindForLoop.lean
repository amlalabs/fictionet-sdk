import FictionetLayerTcp.Groups.Match
import FictionetLayerTcp.Groups.Tcp_find_for_with_loop
import FictionetLayerTcp.Groups.matches_peer

/-! Read one row of the search for a matching connection or listener. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.find_for_loop_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows)
  (network : fictionet_proto_tcp.segment.Network) (source_port : Std.U16)
  (destination_port : Std.U16) (count : Std.Usize) (listener : Std.Usize)
  («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.find_for_with_loop false memoryMemoryInst t network source_port destination_port count listener «at» =
      ((do
      if «at» < count
      then
        let o ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            t «at»
        match o with
        | none =>
          let at1 ← «at» + 1#usize
          Tcp.find_for_with_loop false memoryMemoryInst t network source_port destination_port
            count listener at1
        | some row =>
          let m ← matches_peer row network source_port destination_port
          match m with
          | Match.Connection => ok (some «at»)
          | Match.Listener =>
            let listener1 ← if listener = count
                              then ok «at»
                              else ok listener
            let at1 ← «at» + 1#usize
            Tcp.find_for_with_loop false memoryMemoryInst t network source_port
              destination_port count listener1 at1
          | Match.No =>
            let at1 ← «at» + 1#usize
            Tcp.find_for_with_loop false memoryMemoryInst t network source_port
              destination_port count listener at1
      else if listener < count
           then ok (some listener)
           else ok none
      ) : Result (Option Std.Usize)) := by
  conv_lhs => rw [fictionet_layer_tcp.Tcp.find_for_with_loop.eq_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

/-- In listener-only mode, an empty slot or a nonlistener advances the
same scan. No fallback slot is set. -/
theorem Tcp.find_for_listener_loop_eq {M B E R O : Type}
    (mem : memory.Memory M B E R O) (rows : R)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (count at_ : Usize) :
    Tcp.find_for_with_loop true mem rows net sp dp count count at_ =
      (do
        if at_ < count then
          let row ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_
          let kind ← match row with
            | none => ok Match.No
            | some c => matches_peer c net sp dp
          match kind with
          | .Listener => ok (some at_)
          | _ =>
            let next ← at_ + 1#usize
            Tcp.find_for_with_loop true mem rows net sp dp count count next
        else ok none) := by
  conv_lhs => rw [Tcp.find_for_with_loop.eq_def]
  have notLess : ¬ count < count := fun less => Nat.lt_irrefl _ less
  simp only [↓reduceIte, notLess]
  split
  · apply congrArg (fun next => Std.bind _ next)
    funext found
    cases found with
    | none => simp only [bind_ok]
    | some row =>
      apply congrArg (fun next => Std.bind (matches_peer row net sp dp) next)
      funext kind
      cases kind <;> rfl
  · rfl

end TcpEffect

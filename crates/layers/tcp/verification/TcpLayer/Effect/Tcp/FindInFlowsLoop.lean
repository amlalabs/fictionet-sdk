import FictionetLayerTcp.Groups.Match
import FictionetLayerTcp.Groups.Tcp_find_in_flows_loop
import FictionetLayerTcp.Groups.matches_peer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
set_option autoImplicit false

namespace TcpEffect

theorem Tcp.find_in_flows_loop_eq {M B E R O : Type}
    (mem : memory.Memory M B E R O) (s : Tcp M B E R O) (count : Usize)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (bucket way : Usize) :
    Tcp.find_in_flows_loop mem s count net sp dp bucket way =
      (do
        if way < FLOW_WAYS then
          let a ← Array.index_usize s.flows bucket
          let i ← Array.index_usize a way
          let at_ := UScalar.cast .Usize i
          if at_ < count then
            let o ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_
            match o with
            | none =>
              let next ← way + 1#usize
              Tcp.find_in_flows_loop mem s count net sp dp bucket next
            | some row =>
              let m ← matches_peer row net sp dp
              match m with
              | .Connection => ok (some at_)
              | _ =>
                let next ← way + 1#usize
                Tcp.find_in_flows_loop mem s count net sp dp bucket next
          else
            let next ← way + 1#usize
            Tcp.find_in_flows_loop mem s count net sp dp bucket next
        else ok none) := by
  conv_lhs => rw [fictionet_layer_tcp.Tcp.find_in_flows_loop.eq_def]
  simp only [lift, bind_ok]
  split
  · apply congrArg (fun next => Std.bind _ next)
    funext a
    apply congrArg (fun next => Std.bind _ next)
    funext i
    split
    · apply congrArg (fun next => Std.bind _ next)
      funext o
      cases o with
      | none => rfl
      | some row =>
        apply congrArg (fun next => Std.bind _ next)
        funext m
        cases m <;> simp
    · rfl
  · rfl

end TcpEffect

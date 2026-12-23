import FictionetLayerTcp.Groups.Match
import FictionetLayerTcp.Groups.Tcp_find_for_with_loop
import FictionetLayerTcp.Groups.matches_peer

/-! One round of the search for a matching connection or listener, and its end. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The first place of a kind after `at_` is seen: `seen`, or `at_` when there was none (`count`). -/
def firstSeen (count seen at_ : Usize) : Usize :=
  if seen = count then at_ else seen

variable {M B E R O : Type} (mem : memory.Memory M B E R O) (listeners : Bool) (rows : R)
  (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)

/-- Past the last row, the listener bound to the address is the answer, else the one bound to none. -/
theorem Tcp.find_for_loop_end {count bound unbound at_ : Usize} (past : ¬ at_ < count) :
    Tcp.find_for_with_loop listeners mem rows net sp dp count bound unbound at_ =
      ok (if bound < count then some bound else if unbound < count then some unbound else none) := by
  rw [Tcp.find_for_with_loop.eq_def]
  simp only [past, ↓reduceIte]
  split
  · simp_all
  · simp only [bind_ok]
    split <;> rfl

/-- A row below the count: a connection ends the search unless only listeners are looked for; a
listener is kept if it is the first of its kind; the search goes on with the next row. -/
theorem Tcp.find_for_loop_round {count bound unbound at_ next : Usize} (below : at_ < count)
    (advance : at_ + 1#usize = ok next) :
    Tcp.find_for_with_loop listeners mem rows net sp dp count bound unbound at_ =
      (do
        let found ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_
        match found with
        | none => Tcp.find_for_with_loop listeners mem rows net sp dp count bound unbound next
        | some row =>
          let kind ← matches_peer row net sp dp
          match kind with
          | .Connection =>
            if listeners then Tcp.find_for_with_loop listeners mem rows net sp dp count bound unbound next
            else ok (some at_)
          | .Listener =>
            match row.bound with
            | .Any =>
              Tcp.find_for_with_loop listeners mem rows net sp dp count bound (firstSeen count unbound at_) next
            | _ =>
              Tcp.find_for_with_loop listeners mem rows net sp dp count (firstSeen count bound at_) unbound next
          | .No => Tcp.find_for_with_loop listeners mem rows net sp dp count bound unbound next) := by
  conv_lhs => rw [Tcp.find_for_with_loop.eq_def]
  simp only [below, ↓reduceIte, advance, bind_ok]
  apply congrArg (fun rest => Std.bind _ rest)
  funext found
  cases found with
  | none => rfl
  | some row =>
    apply congrArg (fun rest => Std.bind _ rest)
    funext kind
    cases kind with
    | Connection => rfl
    | No => rfl
    | Listener =>
      unfold firstSeen
      cases row.bound <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
        split <;> simp only [bind_ok, uncurry_apply_pair]

end TcpEffect

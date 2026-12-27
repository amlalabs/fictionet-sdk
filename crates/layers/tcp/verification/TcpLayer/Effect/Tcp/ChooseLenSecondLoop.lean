import TcpLayer.Effect.Tcp.ChooseLenFirstLoop

/-! Read one iteration of `Tcp.choose_len_loop1` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.choose_len_loop1_eq {M B R S O : Type}
    (mem : memory.Memory M B R S O) (now : U64) (s : Tcp M B R S O)
    (count start cursor : Usize) (hs : start.val < count.val) (hc : cursor.val < count.val) :
    Tcp.chooseLenWalk₁ mem now s count start cursor = (do
      let (chosen, state') ← Tcp.offer mem s cursor now
      match chosen with
      | none =>
        let next ← cursor + 1#usize
        let nextCursor ← if next = count then ok 0#usize else ok next
        if nextCursor = start then ok (none, { state' with prepared := Prepared.Nothing })
        else Tcp.chooseLenWalk₁ mem now state' count start nextCursor
      | some _ => ok (chosen, state')) :=
  Tcp.readChooseLen_step mem now s count start cursor hs hc
    (fun state index boundary => fictionet_layer_tcp.Tcp.choose_len_loop1 mem now state start index boundary)
    (fun state index boundary => fictionet_layer_tcp.Tcp.choose_len_loop1.eq_def mem now state start index boundary)

end TcpEffect

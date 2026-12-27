import TcpWork.Loops.TcpChooseLenLoop0

/-! # Work of the TCP send scan after the ordinary clock path -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type}

theorem Tcp.choose_len_loop1_rounds_le
    (mem : memory.Memory M Bf Rn Rw Ow) (now : U64) (self : Tcp M Bf Rn Rw Ow)
    (count start cursor : Usize) (R : Nat) (P : Tcp M Bf Rn Rw Ow → Prop)
    (offerWork : ∀ self cursor, P self → Bounded (Tcp.offer mem self cursor now) R)
    (offerKeeps : ∀ self cursor p c, P self →
      (Tcp.offer mem self cursor now).run = ok (p, c) → P p.2)
    (hP : P self) (hcursor : cursor.val < count.val) (hstart : start.val < count.val) :
    Bounded (Tcp.choose_len_loop1 mem now self start cursor
      (TcpEffect.Tcp.chooseLenBoundary count start cursor)) (count.val * (1 + R)) :=
  Tcp.chooseLenWalk_rounds_le mem now count start cursor R P offerWork offerKeeps
    (fun state index limit => Tcp.choose_len_loop1 mem now state start index limit)
    (fun state index limit => Tcp.choose_len_loop1.eq_def mem now state start index limit)
    self hP hcursor hstart

end fictionet_layer_tcp.Counted

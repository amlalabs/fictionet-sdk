import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollNetTracePortDraws

/-! # One trace of public calls after another -/

open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile}

def joined {a b c : p.State} : PublicTrace p a b → PublicTrace p b c → PublicTrace p a c
  | .nil _, more => more
  | .cons call rest, more => .cons call (joined rest more)

theorem joined_portDraws {a b c : p.State} : (first : PublicTrace p a b) → (more : PublicTrace p b c) →
    (joined first more).portDraws = first.portDraws + more.portDraws
  | .nil _, _ => (Nat.zero_add _).symm
  | .cons _ rest, more => by
    simp only [joined, PublicTrace.portDraws, joined_portDraws rest more, Nat.add_assoc]

end NetAccept

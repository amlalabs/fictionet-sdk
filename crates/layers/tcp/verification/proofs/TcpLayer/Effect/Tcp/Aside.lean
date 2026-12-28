import TcpLayer.Effect.Tcp.StepClock

/-! # What almost every call of the host leaves alone

Only an ICMP error changes the pending path lesson, and only a SEND, an active OPEN and `held_text_waits` change the
mark of what no poll has seen. -/

open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M B E R O : Type} {s t : Tcp M B E R O}

/-- The pending path lesson, and the mark of a dial or text that no poll has seen. -/
abbrev aside (s : Tcp M B E R O) : Option fictionet_interface_datagrams.TooBig × Bool := (s.too_big, s.text_untimed)

/-- The lesson stays, and the mark stays if it was set. -/
abbrev AsideKept (s t : Tcp M B E R O) : Prop := t.too_big = s.too_big ∧ (s.text_untimed = true → t.text_untimed = true)

theorem AsideKept.of_eq (same : aside t = aside s) : AsideKept s t :=
  ⟨congrArg Prod.fst same, fun marked => (congrArg Prod.snd same).trans marked⟩

theorem AsideKept.trans {r : Tcp M B E R O} (first : AsideKept r s) (second : AsideKept s t) : AsideKept r t :=
  ⟨second.1.trans first.1, second.2 ∘ first.2⟩

end TcpEffect.PathLesson

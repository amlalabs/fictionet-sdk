import StackProofs.Acceptance.Program
import StackProofs.Top.Glue.PollNetTraceReached
import TcpLayer.Top.Calls.AnswerRow

/-! # A dial whose SYN was answered, and nothing more

`DialsAnswered s state g`: where the one frame since a dial is the answer to its SYN, the row of the dial took it and
nothing else. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- One frame came since the dial, on bare IPv4. It answers the SYN with the SYN `theirs`, and the SYN offered `window`
octets. -/
def AnswerSince (s : Settings) (g : Program) (d : Dial) (theirs window : Nat) : Prop :=
  s.medium = .Ip ∧ ∃ at_ seq answer under, (g.got.drop d.got).map Prod.snd = [answer] ∧ g.under.drop d.got = [under] ∧
    SynOf s.medium { g with sent := g.sent.take under.2.2 } d at_ seq window ∧
    answer.length ≤ min under.1.val s.mtu.val ∧ TakesFrom under.2.1 d ∧ AnswersSyn d.toFlow seq theirs answer

variable {p : PublicProfile}

structure DialsAnswered (s : Settings) (state : p.State) (g : Program) : Prop where
  /-- Each frame that came has the settings it came under. -/
  under : g.under.length = g.got.length
  sent : ∀ under ∈ g.under, under.2.2 ≤ g.sent.length
  rows : ∀ d ∈ g.dials, ∀ theirs window, AnswerSince s g d theirs window →
    TcpTop.NameAnswered p.tcp.fictionet_layer_tcpmemoryMemoryInst state.sockets.tcp.host d.nm (2 ^ 32 + theirs)
      (2 ^ 32 + theirs + 1 + window)

theorem DialsAnswered.start (s : Settings) (state : p.State) :
    DialsAnswered s state { limit := s.receiveLimit, now := s.started } :=
  ⟨rfl, nofun, nofun⟩

end StackAccept

import StackProofs.Top.Accept.StepsWrote
import StackProofs.Top.Accept.TcpFollows
import StackProofs.Top.Accept.TcpUnits
import TcpLayer.Top.Calls.DialsNumbered

/-! # The step of a call that puts a SYN on record

Only a transport's own step asks IP to send, so a SYN that gets on TCP's record in a call gets there in such a step
(`syn_in_turn`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open TcpTop (SynOn synOn_append)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state after : p.State} {start m next : PublicModel p} {part seen : List (PublicObservation p)}
  {rows : List (PublicStepRow p)} {nm : fictionet_interface_streams.tcp.TcpName} {tx : TcpProtoSpec.Tx}

/-- **A SYN gets on record in a transport's step.** The rows go on from `m`, which a trace came to from `start` while no
transport asked IP to send. -/
theorem syn_in_turn (models : PublicStepRows p rows m seen next) (reached : PublicReached p state start)
    (first : start.Follows part m) (quiet : PublicUnasked start m) (there : PublicReached p after next)
    (syn : SynOn (PublicObservation.tcpSteps (part ++ seen)) nm tx) :
    ∃ row ∈ rows, (∃ turn, row.step.kind.turn = some turn) ∧ ∃ before during, before ++ during <+: part ++ seen ∧
      start.Follows before row.before ∧ row.before.Follows during row.after ∧
      SynOn (PublicObservation.tcpSteps during) nm tx := by
  have silent {one two : PublicModel p} {a b : p.State} {seen : List (PublicObservation p)} (from_ : PublicReached p a one)
      (there : PublicReached p b two) (follows : one.Follows seen two) (unasked : PublicUnasked one two) :
      ¬ SynOn (PublicObservation.tcpSteps seen) nm tx :=
    TcpTop.no_syn_of_quiet from_.tcp.1 (rel_follows there follows) (tcp_none_down from_ there follows unasked)
  induction models generalizing start state part with
  | done follows _ _ _ unasked => exact (silent reached there (first.trans follows) (quiet.trans unasked) syn).elim
  | @step row _ _ _ until_ during later follows made stands _ _ _ _ unasked _ ih =>
    cases kind : row.step.kind.turn with
    | none =>
      have grown : part ++ (until_ ++ (during ++ later)) = part ++ (until_ ++ during) ++ later := by
        simp only [List.append_assoc]
      rw [grown] at syn ⊢
      obtain ⟨row, inside, found⟩ := ih reached (first.trans (follows.trans made))
        (quiet.trans (unasked.trans (stands.unasked kind))) there syn
      exact ⟨row, List.mem_cons_of_mem _ inside, found⟩
    | some turn =>
      obtain ⟨_, before⟩ := stands.starts turn (IpStepKind.states_of_turn kind)
      obtain ⟨-, -, -, _, after⟩ := stands.transport turn kind
      have grown : part ++ (until_ ++ (during ++ later)) = part ++ until_ ++ during ++ later := by
        simp only [List.append_assoc]
      rw [grown] at syn ⊢
      rw [PublicObservation.tcpSteps_append, synOn_append, PublicObservation.tcpSteps_append, synOn_append] at syn
      obtain (early | now) | late := syn
      · exact (silent reached before (first.trans follows) (quiet.trans unasked) early).elim
      · exact ⟨row, List.mem_cons_self, ⟨turn, kind⟩, _, _, List.prefix_append .., first.trans follows, made, now⟩
      · obtain ⟨row, inside, turn, past, during', within, onward, rest⟩ := ih (part := []) after (.refl _) (.same rfl) there late
        refine ⟨row, List.mem_cons_of_mem _ inside, turn, _, _, ?_, ((first.trans follows).trans made).trans onward, rest⟩
        rw [List.append_assoc _ past]
        exact (List.prefix_append_right_inj _).mpr within

#print axioms syn_in_turn

end StackAccept

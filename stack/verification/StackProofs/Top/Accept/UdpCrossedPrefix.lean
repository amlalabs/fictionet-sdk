import StackProofs.Top.Accept.UdpItemsOnce
import StackProofs.Top.Glue.PollNetTraceUdpFinishPosition
import StackProofs.Lemmas.FilterMapRank

/-! # What finished a datagram in UDP's log, read of a longer log

The items that finish a datagram, a unit written or a report, stay what they are when the log grows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- What finished a datagram, in order, among the items of a log. -/
def finishesIn (items : List UdpItem) : List UdpFinish := (passedIn items).filterMap PublicUdpHistoryItem.finish

private theorem finishesIn_grows (items more : List UdpItem) : finishesIn items <+: finishesIn (items ++ more) := by
  simp only [finishesIn, passedIn, List.filterMap_append]
  exact List.prefix_append ..

/-- The item at a finishing position is that one of the finishing items. -/
theorem _root_.StackGlue.Poll.PublicUdpHistoryItem.FinishAt.finishes {crossed : List PublicUdpHistoryItem}
    {rank index : Nat} {finish : UdpFinish} (at_ : PublicUdpHistoryItem.FinishAt crossed rank finish index) :
    (crossed.filterMap PublicUdpHistoryItem.finish)[rank]? = some finish := by
  obtain ⟨_, found, mapped, rfl⟩ := at_
  exact List.filterMap_at_rank found mapped

private theorem selects_quiet {e : PublicSourceEvent} {x} (selects : e.selects = some x) : QuietItem (.source e) := by
  cases e with
  | wildcard ev => cases ev <;> first | exact ⟨rfl, rfl, rfl⟩ | cases selects
  | named ev => cases ev <;> first | exact ⟨rfl, rfl, rfl⟩ | cases selects
  | bootstrap ev => cases ev <;> first | exact ⟨rfl, rfl, rfl⟩ | cases selects
  | _ => cases selects

/-- **The finishing items of a log are the first ones of a longer log.** -/
theorem UdpItemsOf.finishes_prefix {log : PublicUdpLog} {items : List UdpItem} (first : UdpItemsOf log items)
    (more : PublicUdpLog) {all : List UdpItem} (whole : UdpItemsOf (log ++ more) all) :
    finishesIn items <+: finishesIn all := by
  generalize size : more.length = n
  induction n using Nat.strongRecOn generalizing more all with
  | ind n ih =>
  rcases List.eq_nil_or_concat more with rfl | ⟨rest, x, rfl⟩
  · rw [List.append_nil] at whole
    exact first.unique whole ▸ List.prefix_rfl
  rw [List.concat_eq_append] at whole size
  rw [← List.append_assoc] at whole
  have small : rest.length < n := by simp at size; omega
  have on {c : List UdpItem} (before : UdpItemsOf (log ++ rest) c) (tail : List UdpItem) :
      finishesIn items <+: finishesIn (c ++ tail) := (ih _ small rest before rfl).trans (finishesIn_grows ..)
  rcases whole.last_event with ⟨_, _, -, before, rfl⟩ | ⟨_, _, _, _, _, _, -, -, -, before, rfl⟩ |
    ⟨log', selected, _, _, _, _, _, c, split, -, selects, -, -, before, rfl⟩ | ⟨_, _, _, _, -, before, rfl⟩ |
    ⟨_, _, _, _, -, before, rfl⟩ | ⟨log', event, _, _, split, -, reads, before⟩ | ⟨_, _, _, -, -, before, rfl⟩ |
    ⟨-, before⟩ | ⟨_, _, -, before, rfl⟩
  · exact on before _
  · exact on before _
  · rcases List.eq_nil_or_concat rest with rfl | ⟨rest', y, rfl⟩
    · rw [List.append_nil] at split
      subst split
      rw [first.unique (before.quiet (selects_quiet selects))]
      exact finishesIn_grows ..
    · rw [List.concat_eq_append, ← List.append_assoc] at split
      obtain ⟨rfl, -⟩ := snoc_inj split
      exact (ih _ (by simp at small; omega) rest' before rfl).trans (finishesIn_grows ..)
  · exact on before _
  · exact on before _
  · rcases List.eq_nil_or_concat rest with rfl | ⟨rest', y, rfl⟩
    · -- The SEND was refused in the shorter log already, and that finishes nothing.
      rw [List.append_nil] at split
      subst split
      rcases first.last_event with ⟨_, _, same, -⟩ | ⟨_, _, _, _, _, _, same, wrote, -⟩ |
        ⟨_, _, _, _, _, _, _, c, rfl, -, selects, -, -, prior, rfl⟩ | ⟨_, _, _, _, same, -⟩ | ⟨_, _, _, _, same, -⟩ |
        ⟨_, _, _, _, _, same, -⟩ | ⟨_, _, _, same, passed, -⟩ | ⟨quiet, -⟩ | ⟨_, _, same, -⟩
      · cases same
      · cases same; exact (wrote_not_refused wrote reads).elim
      · rw [before.unique (prior.quiet (selects_quiet selects))]
        simp only [finishesIn, passedIn, List.filterMap_append]
        exact ⟨[], (List.append_nil _).trans (List.append_nil _)⟩
      · cases same; cases reads
      · cases same
      · cases same
      · cases same; exact (refused_not_passed reads passed).elim
      · rw [(quietItem_source quiet).2.1] at reads; cases reads
      · cases same
    · rw [List.concat_eq_append, ← List.append_assoc] at split
      obtain ⟨rfl, -⟩ := snoc_inj split
      exact ih _ (by simp at small; omega) rest' before rfl
  · exact on before _
  · exact ih _ small rest before rfl
  · exact on before _

#print axioms UdpItemsOf.finishes_prefix

end StackAccept

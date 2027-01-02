import StackProofs.Acceptance.Messages

/-! # The answers when all packets came in this one poll

Then `MessagesAnswered` asks for the answers in this very poll. A packet stays unanswered only from the first one on whose own
answer has a length that the device refused. The one case apart is a program that ever had a socket, in a poll in which the
device refused a frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open Classical in
theorem MessagesAnswered.once {s : Settings} {g : Program} {step : Step} (meets : MessagesAnswered s g step)
    (alone : step.refused = [] ∨ g.tcpRows = [] ∧ g.udpRows = []) (since : g.since = some []) (bare : s.medium = .Ip)
    (groups : g.groups = []) (addrs : g.addrs true = []) (whole : ∀ f ∈ g.got, word f.2 6 % 16384 = 0) (few : step.read.length ≤ 4)
    (plain : ∀ p ∈ step.read, PlainEcho (heldBy step.addressing false) (min g.limit.val s.mtu.val) p ∨
      ((NoReceiver g (heldBy step.addressing false) (min g.limit.val s.mtu.val) p ∨
          NoProtocol (heldBy step.addressing false) (min g.limit.val s.mtu.val) p) ∧
        ((g.got.map Prod.snd ++ step.read).filter fun f => ¬ (octet f 9 = 1 ∧ octet f 20 = 8)).length ≤ 10)) :
    ∃ asked, (step.read.filter fun p => HasHop g (heldBy step.addressing false) step.now p).Sublist asked ∧
      asked.Sublist (step.read.filter fun p => MayHaveHop g (heldBy step.addressing false) step.now p) ∧
      Replies (· ∈ step.refused) false asked (step.wrote.filter isIcmp4) := by
  obtain ⟨_, each, replies, -⟩ := meets [] since bare groups addrs whole (by simpa using few) (by simpa using plain)
  obtain ⟨asked, _, ⟨low, high⟩, none_, rfl⟩ := List.forall₂_cons_left_iff.mp each
  obtain rfl := List.forall₂_nil_left_iff.mp none_
  refine ⟨asked, ?_, high, ?_⟩
  · refine List.Sublist.trans (List.monotone_filter_right _ fun p has => ?_) low
    simp only [decide_eq_true_eq] at has ⊢
    exact fun clock early late => Int.le_antisymm late early ▸ has
  · have never : ¬ (step.noRoom ∧ (g.tcpRows ≠ [] ∨ g.udpRows ≠ [])) := by
      unfold Step.noRoom; tauto
    simpa [never] using replies

end StackAccept

#print axioms StackAccept.MessagesAnswered.once

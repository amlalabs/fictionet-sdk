import StackProofs.Acceptance.WrongEcho

/-! # Answers that stay behind over several polls

On bare IP with the address 192.0.2.1 a program with a socket is in a poll that reads two Echo Requests, on a device that took one
frame and refused one of 52 octets, a SYN. The first reply went. What the stack does next:

* `right_later`: a segment goes and then the second reply;
* `loses_refuted`: the reply never goes, though the device now takes all;
* `passes_by_refuted`: three segments go, then the device refuses a frame, and the reply still waits;
* `leaves_refuted`: the second reply stays in the very poll, but the device refused nothing.

These are polls and what a program knew before them. No theorem carries them to a whole run of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- The header of a segment, all that is read of one here. -/
def segment₁ : List U8 := [69#u8, 0#u8, 0#u8, 40#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 6#u8]

/-- `step` is a poll on 192.0.2.1/24 that read `read`, wrote `wrote` and was refused frames of the lengths `refused`. -/
structure PollsWith (step : Step) (read wrote : List (List U8)) (refused : List Nat) : Prop where
  held : heldBy step.addressing false = [(3221225985, 24)]
  read : step.read = read
  wrote : step.wrote = wrote
  refused : step.refused = refused

/-- What the program knew: a TCP socket was opened, and `before` came since the host owed nothing. -/
structure KnowsSince (s : Settings) (g : Program) (before : List Step) : Prop where
  medium : s.medium = .Ip
  room : min g.limit.val s.mtu.val = 1500
  since : g.since = some before
  groups : g.groups = []
  addrs : g.addrs true = []
  got : ∀ f ∈ g.got, word f.2 6 % 16384 = 0
  socket : g.tcpRows ≠ []

variable {s : Settings} {g : Program} {first step : Step} {before : List Step} {wrote₁ wrote₂ : List (List U8)} {refused : List Nat}

/-- What the clause says when the two requests are all that came: both are to be answered. -/
theorem KnowsSince.answers (knows : KnowsSince s g before) (meets : MessagesAnswered s g step)
    (held : heldBy step.addressing false = [(3221225985, 24)]) (read : (before ++ [step]).flatMap (·.read) = [asks₁, asks₂]) :
    Replies (· ∈ step.refused) (step.refused ≠ []) [asks₁, asks₂] (((before ++ [step]).flatMap (·.wrote)).filter isIcmp4) ∧
      TakeTurns (before ++ [step]) ((before ++ [step]).map (·.read)) (((before ++ [step]).flatMap (·.wrote)).filter isIcmp4) := by
  classical
  have asks : ∀ p ∈ [asks₁, asks₂], PlainEcho [(3221225985, 24)] 1500 p := fun p mem =>
    asks_plain p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢; tauto)
  obtain ⟨asked, each, replies, turns⟩ := meets before knows.since knows.medium knows.groups knows.addrs knows.got
    (by rw [read]; decide) (by rw [read, held, knows.room]; exact fun p mem => .inl (asks p mem))
  rw [held] at each
  obtain rfl : asked = (before ++ [step]).map (·.read) := by
    refine List.ext_getElem (by rw [List.length_map, each.length_eq]) fun i less less' => ?_
    rw [List.length_map] at less'
    obtain ⟨low, high⟩ := each.get less' less
    rw [List.filter_eq_self.mpr fun p mem => decide_eq_true fun _ _ _ => .inl (asks p (read ▸
      List.mem_flatMap.mpr ⟨_, List.get_mem _ ⟨i, less'⟩, mem⟩)).1.straight] at low
    rw [List.getElem_map]
    exact (high.trans List.filter_sublist).antisymm low
  rw [← List.flatMap_def, read] at replies
  exact ⟨by simpa [knows.socket, Step.noRoom] using replies, turns⟩

/-- The requests come, the first reply goes and a SYN is refused. -/
abbrev Starts (first : Step) : Prop := PollsWith first [asks₁, asks₂] [reply₁] [52]

/-- The clause for a next poll that reads nothing. -/
theorem KnowsSince.next (knows : KnowsSince s g [first]) (starts : Starts first) (then_ : PollsWith step [] wrote₂ refused)
    (meets : MessagesAnswered s g step) :
    Replies (· ∈ refused) (refused ≠ []) [asks₁, asks₂] (([reply₁] ++ wrote₂).filter isIcmp4) ∧
      TakeTurns [first, step] [[asks₁, asks₂], []] (([reply₁] ++ wrote₂).filter isIcmp4) := by
  have clause := knows.answers meets then_.held (by simp [starts.read, then_.read])
  simpa only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    starts.read, starts.wrote, then_.read, then_.wrote, then_.refused] using clause

/-- The reply stays behind in the first poll, and in the next one it goes after a segment. Both are right. -/
theorem right_later (starts : Starts first) (then_ : PollsWith step [] [segment₁, reply₂] []) :
    (Replies (· ∈ first.refused) (first.refused ≠ []) [asks₁, asks₂] (first.wrote.filter isIcmp4) ∧
      TakeTurns [first] [[asks₁, asks₂]] (first.wrote.filter isIcmp4)) ∧
    Replies (· ∈ step.refused) (step.refused ≠ []) [asks₁, asks₂] ((first.wrote ++ step.wrote).filter isIcmp4) ∧
      TakeTurns [first, step] [[asks₁, asks₂], []] ((first.wrote ++ step.wrote).filter isIcmp4) := by
  rw [starts.wrote, starts.refused, then_.wrote, then_.refused]
  refine ⟨⟨.reply (by decide) (.kept (.inl (by decide)) .none), ?_⟩, .reply (by decide) (.reply (by decide) .none), ?_⟩
  · rintro (_ | _) poll later polls -
    · obtain ⟨rfl, rfl⟩ := List.cons.inj polls
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, starts.wrote]; decide
    · simp at polls
  · intro earlier poll later _ less
    exact absurd ((List.Sublist.length_le (List.take_sublist _ _).flatten).trans (by decide)) (Nat.not_le.mpr less)

/-- The reply never goes. -/
theorem loses_refuted (knows : KnowsSince s g [first]) (starts : Starts first) (then_ : PollsWith step [] [segment₁] []) :
    ¬ MessagesAnswered s g step := fun meets => by
  obtain ⟨replies, -⟩ := knows.next starts then_ meets
  exact absurd (replies.each fun _ _ _ _ => List.not_mem_nil) (by decide)

/-- Three segments go and it still waits. -/
theorem passes_by_refuted (knows : KnowsSince s g [first]) (starts : Starts first)
    (then_ : PollsWith step [] [segment₁, segment₁, segment₁] [28]) : ¬ MessagesAnswered s g step := fun meets => by
  have turns := (knows.next starts then_ meets).2 [] first [step] rfl (by decide)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, starts.wrote, then_.wrote] at turns
  exact absurd turns (by decide)

/-- The second reply stays though the device refused nothing. -/
theorem leaves_refuted (knows : KnowsSince s g []) (poll : PollsWith step [asks₁, asks₂] [reply₁] []) :
    ¬ MessagesAnswered s g step := fun meets => by
  have replies := (knows.answers meets poll.held (by simp [poll.read])).1
  simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, poll.wrote, poll.refused] at replies
  exact absurd (replies.each fun _ _ _ _ => List.not_mem_nil) (by decide)

end StackAccept

#print axioms StackAccept.right_later
#print axioms StackAccept.loses_refuted
#print axioms StackAccept.passes_by_refuted
#print axioms StackAccept.leaves_refuted

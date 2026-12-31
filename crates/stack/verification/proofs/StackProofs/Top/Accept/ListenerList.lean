import StackProofs.Acceptance.Listeners

/-! # The list of a listener's sockets while it is filled and given up

`OnList g listener list`: the listener's sockets are `list`, each behind the one before it, and the program has them all. A fill
puts the sockets it takes at the end (`Fills.on_list`), and to give up such a list takes exactly its sockets from the program
(`GivesUp.whole`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r now : Records} {step : Step} {calls : List UserCall} {g g' : Program}
  {listener kept : sockets.listener.Listening} {list : List sockets.TcpHandle}

structure OnList (g : Program) (listener : sockets.listener.Listening) (list : List sockets.TcpHandle) : Prop where
  first : listener.first = list.head?
  last : listener.last = list.getLast?
  held : listener.held.val = list.length
  has : ∀ h ∈ list, h ∈ g.tcps
  once : list.Nodup
  follows : ∀ (at_ : Nat) (inside : at_ + 1 < list.length), g.follows list[at_] = some list[at_ + 1]

private theorem socketsFrom_list : ∀ {list : List sockets.TcpHandle}, (∀ h ∈ list, h ∈ g.tcps) →
    (∀ (at_ : Nat) (inside : at_ + 1 < list.length), g.follows list[at_] = some list[at_ + 1]) →
    g.socketsFrom list.head? list.length = list
  | [], _, _ => rfl
  | [h], _, _ => rfl
  | h :: k :: rest, has, follows => by
    have more := socketsFrom_list (list := k :: rest) (fun h there => has h (List.mem_cons_of_mem _ there))
      fun at_ inside => follows (at_ + 1) (Nat.succ_lt_succ inside)
    rw [List.length_cons, Program.socketsFrom, List.head?_cons, Option.elim_some, ite_eq_left (has h List.mem_cons_self),
      show g.follows h = some k from follows 0 (by simp)]
    exact congrArg (h :: ·) more

/-- The list is read from which sockets there are and which one follows each. -/
theorem Program.socketsFrom_congr (tcps : g'.tcps = g.tcps) (follows : g'.follows = g.follows)
    {first : Option sockets.TcpHandle} {most : Nat} : g'.socketsFrom first most = g.socketsFrom first most := by
  induction most generalizing first with
  | zero => rfl
  | succ _ ih =>
    cases first with
    | none => rfl
    | some _ => simp only [Program.socketsFrom, Option.elim_some, ih]; rw [tcps, follows]

theorem OnList.sockets (on : OnList g listener list) : g.socketsOf listener = list := by
  rw [Program.socketsOf, on.first, on.held]
  exact socketsFrom_list on.has on.follows

/-- A socket that joins the listener is its last. `g'` has it, and leaves what follows the others. -/
private theorem OnList.join (on : OnList g listener list) {h : sockets.TcpHandle} {held : Usize}
    (one : held.val = listener.held.val + 1) (apart : h ∉ list) (has : ∀ k, k = h ∨ k ∈ g.tcps → k ∈ g'.tcps)
    (same : ∀ k, k ≠ h → g'.follows k = g.follows k) :
    OnList (g'.joined listener h) (joinedBy listener h held) (list ++ [h]) where
  first := by
    have last := on.last
    cases list with
    | nil => simp [joinedBy, last]
    | cons => simp [joinedBy, last, List.getLast?_cons, on.first]
  last := by simp [joinedBy]
  held := by simp [joinedBy, one, on.held]
  has k there := has k ((List.mem_append.mp there).symm.imp List.mem_singleton.mp (on.has k))
  once := List.nodup_append.mpr ⟨on.once, List.nodup_singleton h, by grind⟩
  follows at_ inside := by
    have last := on.last
    have once := on.once
    have old := on.follows at_
    rw [List.getLast?_eq_getElem?] at last
    simp only [List.length_append, List.length_singleton] at inside
    have there : at_ < list.length := by omega
    rw [List.getElem_append_left there]
    have other : list[at_] ≠ h := fun is => apart (is ▸ List.getElem_mem there)
    by_cases end_ : at_ + 1 = list.length
    · have is : listener.last = some list[at_] := by rw [last, ← end_, Nat.add_sub_cancel, List.getElem?_eq_getElem there]
      simp [Program.joined, is, put, end_]
    · have inner : at_ + 1 < list.length := by omega
      have is : listener.last = some list[list.length - 1] := by rw [last, List.getElem?_eq_getElem]
      have ne : list[at_] ≠ list[list.length - 1] := fun is => by
        have := (List.Nodup.getElem_inj_iff once).mp is
        omega
      simp only [Program.joined, is, Option.elim_some, put, ite_eq_right ne, List.getElem_append_left inner]
      exact (same _ other).trans (old inner)

/-- The sockets that a fill took are new, and are on the list behind those that were there. -/
theorem Fills.on_list (fills : Fills o s r step calls g listener g' kept) (on : OnList g listener list) :
    ∃ new, OnList g' kept (list ++ new) ∧ g'.tcps = new.reverse ++ g.tcps ∧ ∀ h ∈ new, h ∉ g.tcps := by
  induction fills generalizing list with
  | @socket g _ _ listens _ listener _ h held _ _ _ _ one add options listen _ ih =>
    obtain ⟨tcps, same⟩ : listens.tcps = h :: g.tcps ∧ ∀ k, k ≠ h → listens.follows k = g.follows k := by
      obtain ⟨-, -, -, -, _, -, rfl⟩ := add
      obtain ⟨-, rfl, -⟩ := options
      obtain ⟨-, _, _, -, -, rfl, -⟩ := listen
      exact ⟨rfl, fun k other => ite_eq_right other⟩
    have new : h ∉ g.tcps := add.2.1
    obtain ⟨rest, on', all, others⟩ := ih (on.join one (fun there => new (on.has h there)) (fun k => by simp [tcps]) same)
    change _ = rest.reverse ++ listens.tcps at all
    change ∀ k ∈ rest, k ∉ listens.tcps at others
    rw [tcps] at all others
    refine ⟨h :: rest, by simpa using on', by simpa using all, ?_⟩
    simpa [new] using fun k there => fun is => others k there (List.mem_cons_of_mem _ is)
  | _ => exact ⟨[], by simpa using on, rfl, nofun⟩

/-- A fill takes no more than the backlog. -/
theorem Fills.held_le (fills : Fills o s r step calls g listener g' kept) (most : listener.held ≤ listener.backlog) :
    kept.held ≤ kept.backlog ∧ kept.backlog = listener.backlog := by
  induction fills with
  | socket short one _ _ _ _ ih => exact ih (by simp only [joinedBy]; scalar_tac)
  | _ => exact ⟨most, rfl⟩

/-- An abort does not look at the state of a socket, so at no records before the call. -/
theorem GivesUp.aborts {also : Records} {answer} (gives : GivesUp o s r step false now calls g list g' answer) :
    GivesUp o s r step false also calls g list g' answer := by
  generalize hard : false = gently at gives ⊢
  induction gives with
  | all => exact .all
  | unknown no => exact .unknown no
  | release is => exact nomatch hard.trans is.1
  | remove _ gives _ ih => exact .remove (.inl hard.symm) gives ih

open Classical in
/-- To give up sockets that the program has, each once, takes them all. -/
theorem GivesUp.whole {gently : Bool} {answer} (gives : GivesUp o s r step gently now calls g list g' answer)
    (has : ∀ h ∈ list, h ∈ g.tcps) (once : list.Nodup) : answer = .Ok () ∧ g'.tcps = g.tcps.filter fun h => decide (h ∉ list) := by
  induction gives with
  | all => simp
  | unknown no => exact (no (has _ List.mem_cons_self)).elim
  | release _ gives _ ih | remove _ gives _ ih =>
    obtain rfl : _ = Program.withoutTcp _ _ := by first | exact gives.2.1 | exact gives.2.2
    obtain ⟨apart, once⟩ := List.nodup_cons.mp once
    obtain ⟨is, tcps⟩ := ih (fun k there => List.mem_filter.mpr
      ⟨has k (List.mem_cons_of_mem _ there), decide_eq_true fun is => apart (is ▸ there)⟩) once
    refine ⟨is, tcps.trans ?_⟩
    simp only [Program.withoutTcp, List.filter_filter]
    exact List.filter_congr fun k _ => by simp [Bool.and_comm]

end StackAccept

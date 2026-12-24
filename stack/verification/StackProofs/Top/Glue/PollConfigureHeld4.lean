import LinkLayer.Top.Address4
import StackProofs.Top.Glue.PollConfigureAsked4
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollEntryRoutesLinkFactor
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureLoops

/-! # The IPv4 addresses Link holds after a `Stack.configure`

They are ones asked for, in the order asked, and all of them unless Link holds
four. Asking for the same ones again returns the Link as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open LinkAddress4 (held4)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `held` are the ones of `asked` in their order, and all of them unless they are four. -/
structure Settled4 (asked held : List U32) : Prop where
  ordered : held = asked.filter fun address => address ∈ held
  whole : ∀ address ∈ asked, address ∈ held ∨ held.length = 4

/-- What a Link that holds `held` holds after it is asked for `address`. -/
private def asks (held : List U32) (address : U32) : List U32 :=
  if address ∈ held then held.erase address ++ [address]
  else if held.length = 4 then held else held ++ [address]

private theorem asks_perm {held : List U32} {address : U32} (stays : address ∈ held ∨ held.length = 4) :
    (asks held address).Perm held := by
  unfold asks
  split
  · next member => exact (List.perm_append_singleton _ _).trans (List.perm_cons_erase member).symm
  · next new => rw [ite_eq_left (stays.resolve_left new)]

private theorem asks_all_perm {asked held : List U32}
    (stays : ∀ address ∈ asked, address ∈ held ∨ held.length = 4) : (asked.foldl asks held).Perm held := by
  induction asked generalizing held with
  | nil => exact .refl _
  | cons address asked ih =>
    have same := asks_perm (stays address (by simp))
    refine (ih fun other member => ?_).trans same
    rw [same.mem_iff, same.length_eq]
    exact stays other (by simp [member])

/-- Asking for `todo` after `done`: those held of `done` stand last, in their order. -/
private theorem asks_all (todo : List U32) : ∀ (done ahead held : List U32), (done ++ todo).Nodup →
    held = ahead ++ done.filter (fun address => address ∈ held) → (∀ address ∈ ahead, address ∈ todo) →
    held.Nodup → (∀ address ∈ done, address ∈ held ∨ held.length = 4) →
    Settled4 (done ++ todo) (todo.foldl asks held) := by
  induction todo with
  | nil =>
    intro done ahead held _ order rest _ whole
    have none : ahead = [] := List.eq_nil_iff_forall_not_mem.mpr fun address member => by simpa using rest address member
    subst none
    simp only [List.append_nil, List.foldl_nil]
    exact ⟨by simpa using order, whole⟩
  | cons address todo ih =>
    intro done ahead held distinct order rest nodup whole
    have fresh : address ∉ done := by
      intro member
      exact (List.nodup_append.mp distinct).2.2 _ member _ (by simp) rfl
    have moved : done ++ address :: todo = (done ++ [address]) ++ todo := by simp
    rw [List.foldl_cons, moved]
    rw [moved] at distinct
    by_cases member : address ∈ held
    · have step : asks held address = held.erase address ++ [address] := by rw [asks, ite_eq_left member]
      have same : (asks held address).Perm held := asks_perm (.inl member)
      have front : address ∈ ahead := by
        rw [order] at member
        rcases List.mem_append.mp member with front | back
        · exact front
        · exact absurd (List.mem_filter.mp back).1 fresh
      have alone : ahead.Nodup := (List.nodup_append.mp (order ▸ nodup)).1
      refine ih _ (ahead.erase address) _ distinct ?_ (fun other inside => ?_) (same.nodup_iff.mpr nodup)
        fun other inside => ?_
      · have again : (done ++ [address]).filter (fun other => other ∈ asks held address) =
            done.filter (fun other => other ∈ held) ++ [address] := by
          simp only [same.mem_iff, List.filter_append, List.filter_cons, List.filter_nil, member, decide_true,
            ↓reduceIte]
        rw [again, step]
        conv_lhs => rw [order]
        rw [List.erase_append_left _ front, List.append_assoc]
      · have other_ := (alone.mem_erase_iff).mp inside
        rcases List.mem_cons.mp (rest other other_.2) with same | later
        · exact absurd same other_.1
        · exact later
      · rw [same.mem_iff, same.length_eq]
        rcases List.mem_append.mp inside with earlier | last
        · exact whole other earlier
        · exact .inl (List.mem_singleton.mp last ▸ member)
    · by_cases full : held.length = 4
      · have step : asks held address = held := by rw [asks, ite_eq_right member, ite_eq_left full]
        rw [step]
        refine ih _ ahead _ distinct ?_ (fun other inside => ?_) nodup fun _ _ => .inr full
        · rw [List.filter_append, List.filter_cons_of_neg (by simpa using member), List.filter_nil, List.append_nil]
          exact order
        · rcases List.mem_cons.mp (rest other inside) with same | later
          · subst same
            exact absurd (by rw [order]; exact List.mem_append_left _ inside) member
          · exact later
      · have step : asks held address = held ++ [address] := by rw [asks, ite_eq_right member, ite_eq_right full]
        rw [step]
        refine ih _ ahead _ distinct ?_ (fun other inside => ?_) ?_ fun other inside => ?_
        · have again : (done ++ [address]).filter (fun other => other ∈ held ++ [address]) =
              done.filter (fun other => other ∈ held) ++ [address] := by
            rw [List.filter_append, List.filter_cons_of_pos (by simp), List.filter_nil]
            congr 1
            refine List.filter_congr fun other inside => ?_
            have : other ≠ address := fun same => fresh (same ▸ inside)
            simp [this]
          rw [again]
          conv_lhs => rw [order]
          rw [List.append_assoc]
        · rcases List.mem_cons.mp (rest other inside) with same | later
          · subst same
            exact absurd (by rw [order]; exact List.mem_append_left _ inside) member
          · exact later
        · exact List.nodup_append.mpr ⟨nodup, by simp, fun a held b last same =>
            member (List.mem_singleton.mp last ▸ same ▸ held)⟩
        · rcases List.mem_append.mp inside with earlier | last
          · rcases whole other earlier with held | most
            · exact .inl (List.mem_append_left _ held)
            · exact absurd most full
          · exact .inl (List.mem_append_right _ last)

/-- Asking again for what is settled changes nothing. -/
private theorem asks_again {asked held : List U32} (distinct : asked.Nodup) (settled : Settled4 asked held) :
    asked.foldl asks held = held := by
  have same := asks_all_perm settled.whole
  have nodup : held.Nodup := settled.ordered ▸ distinct.filter _
  have again := asks_all asked [] held held (by simpa using distinct) (by simp)
    (fun address member => (List.mem_filter.mp (settled.ordered ▸ member)).1) nodup (by simp)
  rw [List.nil_append] at again
  refine again.ordered.trans (Eq.trans (List.filter_congr fun address _ => ?_) settled.ordered.symm)
  simp only [same.mem_iff]

private theorem eraseDups_nodup (count : Nat) : ∀ asked : List U32, asked.length ≤ count → asked.eraseDups.Nodup := by
  induction count with
  | zero => intro asked none; rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp none)]; simp
  | succ count ih =>
    rintro (_ | ⟨address, asked⟩) few
    · simp
    · rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ((List.length_filter_le _ _).trans ?_)⟩
      simpa using few

private theorem installs4_nodup (addrs4 : Array Cidr4 8#usize) (len4 i : Usize) :
    (installs4 addrs4 len4 i).Nodup := eraseDups_nodup _ _ (Nat.le_refl _)

private theorem installs4_mem {addrs4 : Array Cidr4 8#usize} {len4 : Usize} {address : U32} :
    address ∈ installs4 addrs4 len4 0#usize ↔ address ∈ asked4 addrs4 len4 0#usize := by
  have none : asked4 addrs4 0#usize 0#usize = [] := by simp [asked4]
  rw [installs4, List.mem_eraseDups, List.mem_filter, none]
  simp

/-- `configure_loop0` keeps the addresses asked for, in their order, and no other. -/
private theorem loop0_held4 {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize} {link : StackDriven.LinkState} {t : _}
    (run : Stack.configure_loop0 addrs4 len4 link at_ = ok t) (rows : link.addresses_len.val ≤ 4)
    (front : ∀ address ∈ (held4 link).take at_.val, address ∈ asked4 addrs4 len4 0#usize) :
    (held4 (unpackLoop0 t)).Sublist (held4 link) ∧
      (∀ address ∈ held4 (unpackLoop0 t), address ∈ asked4 addrs4 len4 0#usize) ∧
      (unpackLoop0 t).addresses_len.val ≤ 4 ∧ (unpackLoop0 t).broadcasts_capacity = link.broadcasts_capacity ∧
      ((∀ address ∈ held4 link, address ∈ asked4 addrs4 len4 0#usize) → unpackLoop0 t = link) := by
  revert run rows front
  refine Stack.configure_loop0.fixpoint_induct addrs4 len4
    (motive := fun f => ∀ (link : StackDriven.LinkState) (at_ : Usize) t, f link at_ = ok t →
      link.addresses_len.val ≤ 4 →
      (∀ address ∈ (held4 link).take at_.val, address ∈ asked4 addrs4 len4 0#usize) →
      (held4 (unpackLoop0 t)).Sublist (held4 link) ∧
        (∀ address ∈ held4 (unpackLoop0 t), address ∈ asked4 addrs4 len4 0#usize) ∧
        (unpackLoop0 t).addresses_len.val ≤ 4 ∧ (unpackLoop0 t).broadcasts_capacity = link.broadcasts_capacity ∧
        ((∀ address ∈ held4 link, address ∈ asked4 addrs4 len4 0#usize) → unpackLoop0 t = link))
    (Loop.answers_admissible2 fun (link : StackDriven.LinkState) (at_ : Usize) t => link.addresses_len.val ≤ 4 →
      (∀ address ∈ (held4 link).take at_.val, address ∈ asked4 addrs4 len4 0#usize) →
      (held4 (unpackLoop0 t)).Sublist (held4 link) ∧
        (∀ address ∈ held4 (unpackLoop0 t), address ∈ asked4 addrs4 len4 0#usize) ∧
        (unpackLoop0 t).addresses_len.val ≤ 4 ∧ (unpackLoop0 t).broadcasts_capacity = link.broadcasts_capacity ∧
        ((∀ address ∈ held4 link, address ∈ asked4 addrs4 len4 0#usize) → unpackLoop0 t = link))
    ?_ link at_ t
  intro rec ih link at_ t run rows front
  dsimp only at run
  have size : (held4 link).length = link.addresses_len.val := by
    rw [held4, List.length_take, show link.addresses.val.length = 4 from link.addresses.property]
    omega
  by_cases more : at_ < link.addresses_len
  · simp only [more, ↓reduceIte] at run
    have below : at_.val < link.addresses_len.val := more
    obtain ⟨address, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨wanted, scan, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, answers, reads⟩ := contains_addr4_answers addrs4 len4 address
    cases Library.ok_inj (scan.symm.trans answers)
    have here : (held4 link)[at_.val]? = some address := by
      rw [held4, List.getElem?_take_of_lt below]
      exact index_usize_read read
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp here
    cases wanted with
    | true =>
      obtain ⟨next, step, run⟩ := Library.bind_ok_inv run
      have one : next.val = at_.val + 1 := Library.add_val step
      refine ih link next t run rows fun other member => ?_
      rw [one, List.take_succ_eq_append_getElem inside, value] at member
      rcases List.mem_append.mp member with earlier | last
      · exact front other earlier
      · exact List.mem_singleton.mp last ▸ reads.mp rfl
    | false =>
      have unwanted : address ∉ asked4 addrs4 len4 0#usize := fun asked => Bool.false_ne_true (reads.mpr asked)
      obtain ⟨next, call, run⟩ := Library.bind_ok_inv run
      obtain ⟨left, rows1⟩ := LinkAddress4.withdraw_leaves rows call
      have split : held4 link = (held4 link).take at_.val ++ address :: (held4 link).drop (at_.val + 1) := by
        rw [← value, ← List.drop_eq_getElem_cons inside, List.take_append_drop]
      have earlier : address ∉ (held4 link).take at_.val := fun member => unwanted (front _ member)
      have shorter : (held4 next).take at_.val = (held4 link).take at_.val := by
        have width : ((held4 link).take at_.val).length = at_.val := by rw [List.length_take]; omega
        rw [left]
        conv_lhs => rw [split]
        rw [List.erase_append_right _ earlier, List.erase_cons_head, List.take_append_of_le_length (by rw [width]),
          List.take_of_length_le (by rw [width])]
      obtain ⟨sub, asked, rows2, capacity, _⟩ := ih next at_ t run rows1 (by rw [shorter]; exact front)
      refine ⟨(left ▸ sub).trans List.erase_sublist, asked, rows2,
        capacity.trans (by rw [LinkAddress4.address4_frame linkMem call]), fun all => ?_⟩
      exact absurd (all address (List.mem_of_getElem? here)) unwanted
  · simp only [more, ↓reduceIte, ok.injEq] at run
    subst run
    refine ⟨.refl _, ?_, rows, rfl, fun _ => rfl⟩
    rw [List.take_of_length_le (by have : ¬ at_.val < link.addresses_len.val := more; omega)] at front
    exact front

/-- A course that asks Link for `asked`. -/
private theorem course_held4 {now : U64} {link out : StackDriven.LinkState}
    {steps : List (ConfigureLinkCall × StackDriven.LinkState)} (course : ConfigureLinkCourse now link steps out) :
    ∀ asked : List U32, steps.map Prod.fst = (asked.map fun address => .address4 (.Install address)) →
      link.addresses_len.val ≤ 4 →
      held4 out = asked.foldl asks (held4 link) ∧ out.addresses_len.val ≤ 4 ∧
        out.broadcasts_capacity = link.broadcasts_capacity ∧
        ((∀ address ∈ asked, address ∈ held4 link ∨ (held4 link).length = 4) →
          out = { link with addresses := out.addresses } ∧
          out.addresses.val.drop link.addresses_len.val = link.addresses.val.drop link.addresses_len.val) := by
  induction course with
  | done link =>
    intro asked names rows
    have none : asked = [] := by simpa using names.symm
    subst none
    exact ⟨rfl, rows, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | @call link next out call rest run more ih =>
    intro asked names rows
    obtain _ | ⟨address, asked⟩ := asked
    · simp at names
    · simp only [List.map_cons, List.cons.injEq] at names
      obtain ⟨rfl, names⟩ := names
      have run : Link.address4 linkMem link (.Install address) = ok next := run
      obtain ⟨held, rows1⟩ := LinkAddress4.install_leaves rows run
      have held : held4 next = asks (held4 link) address := held
      obtain ⟨after, rows2, capacity, again⟩ := ih asked names rows1
      refine ⟨by rw [after, held]; rfl, rows2,
        capacity.trans (by rw [LinkAddress4.address4_frame linkMem run]), fun stays => ?_⟩
      obtain ⟨frame, past⟩ := LinkAddress4.install_again rows (stays address (by simp)) run
      have same := asks_perm (stays address (by simp))
      have count : next.addresses_len = link.addresses_len := by rw [frame]
      obtain ⟨frame2, past2⟩ := again fun other member => by
        rw [held, same.mem_iff, same.length_eq]
        exact stays other (by simp [member])
      rw [count] at past2
      refine ⟨?_, past2.trans past⟩
      rw [frame2, frame]

variable {before out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
  {routing : fictionet_layer_ip.given.Routing}

private theorem unpack_eq (t) : unpackConfigureKept4 t = unpackLoop0 t := rfl

/-- After the IPv4 stages Link holds the addresses given, or four of them. -/
theorem NativeStackConfigureStages.held4_given (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (rows : before.link.addresses_len.val ≤ 4) (distinct : (held4 before.link).Nodup) :
    Settled4 (installs4 v4 stages.len4 0#usize) (held4 stages.linkV4) ∧ stages.linkV4.addresses_len.val ≤ 4 ∧
      stages.linkV4.broadcasts_capacity = before.link.broadcasts_capacity := by
  obtain ⟨native, clear, cleared⟩ := stages.withdraw4
  obtain ⟨sub, asked, small, capacity, _⟩ := loop0_held4 clear rows (by simp)
  rw [← unpack_eq, ← cleared] at sub asked small capacity
  obtain ⟨steps, course, names⟩ := configure_loop1_course before.last_now stages.address4
  obtain ⟨held, small1, capacity1, _⟩ := course_held4 course _ names small
  refine ⟨?_, small1, capacity1.trans capacity⟩
  have settled := asks_all (installs4 v4 stages.len4 0#usize) [] (held4 stages.linkKept4) (held4 stages.linkKept4)
    (by simpa using installs4_nodup v4 stages.len4 0#usize) (by simp)
    (fun address member => installs4_mem.mpr (asked address member)) (sub.nodup distinct) (by simp)
  rw [held]
  simpa using settled

/-- Where Link holds the addresses given, or four of them, the IPv4 stages return it as it was. -/
theorem NativeStackConfigureStages.linkV4_same (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (rows : before.link.addresses_len.val ≤ 4)
    (held : Settled4 (installs4 v4 stages.len4 0#usize) (held4 before.link)) : stages.linkV4 = before.link := by
  obtain ⟨native, clear, cleared⟩ := stages.withdraw4
  obtain ⟨_, _, _, _, still⟩ := loop0_held4 clear rows (by simp)
  have still : stages.linkKept4 = before.link := by
    rw [cleared, unpack_eq]
    exact still fun address member => installs4_mem.mp (List.mem_filter.mp (held.ordered ▸ member)).1
  obtain ⟨steps, course, names⟩ := configure_loop1_course before.last_now stages.address4
  rw [still] at course
  obtain ⟨after, _, _, same⟩ := course_held4 course _ names rows
  obtain ⟨frame, past⟩ := same held.whole
  rw [asks_again (installs4_nodup _ _ _) held] at after
  have count : stages.linkV4.addresses_len = before.link.addresses_len := by rw [frame]
  have table : stages.linkV4.addresses = before.link.addresses := by
    rw [Std.Array.eq_iff]
    rw [held4, held4, count] at after
    rw [← List.take_append_drop before.link.addresses_len.val stages.linkV4.addresses.val, after, past,
      List.take_append_drop]
  rw [frame, table]

#print axioms NativeStackConfigureStages.held4_given
#print axioms NativeStackConfigureStages.linkV4_same

end StackGlue.Poll

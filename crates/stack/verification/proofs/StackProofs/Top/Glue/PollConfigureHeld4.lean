import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.Address4
import StackProofs.Top.Glue.PollConfigureAsked4
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollEntryRoutesLinkFactor
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureStack

/-! # The IPv4 addresses Link holds after a `Stack.configure`

They are ones asked for, in the order asked, and all of them unless Link holds
four. Asking for the same ones again returns the Link as it was, and where it
holds them all, no call on it names an IPv4 address. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open LinkAddress4 (held4)
open LinkLayerForm (set_ipv4_broadcasts_keeps)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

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

/-- Asking for `todo` after `done`, where `front` stays: those held of `done` stand last, in their order. -/
private theorem asks_all (front todo : List U32) : ∀ (done ahead held : List U32), (front ++ done ++ todo).Nodup →
    held = front ++ ahead ++ done.filter (fun address => address ∈ held) → (∀ address ∈ ahead, address ∈ todo) →
    held.Nodup → (∀ address ∈ done, address ∈ held ∨ held.length = 4) →
    Settled4 (front ++ done ++ todo) (todo.foldl asks held) := by
  induction todo with
  | nil =>
    intro done ahead held _ order rest _ whole
    have none : ahead = [] := List.eq_nil_iff_forall_not_mem.mpr fun address member => by simpa using rest address member
    subst none
    simp only [List.append_nil, List.foldl_nil] at order ⊢
    have stay : ∀ address ∈ front, address ∈ held := fun address member => order ▸ List.mem_append_left _ member
    refine ⟨?_, fun address member => (List.mem_append.mp member).elim (fun at_ => .inl (stay address at_)) (whole address)⟩
    rw [List.filter_append, List.filter_eq_self.mpr (by simpa using stay)]
    exact order
  | cons address todo ih =>
    intro done ahead held distinct order rest nodup whole
    have new : address ∉ front ++ done := fun member =>
      (List.nodup_append.mp distinct).2.2 _ member _ (by simp) rfl
    have fresh : address ∉ done := fun member => new (List.mem_append_right _ member)
    have moved : front ++ done ++ address :: todo = front ++ (done ++ [address]) ++ todo := by simp
    rw [List.foldl_cons, moved]
    rw [moved] at distinct
    by_cases member : address ∈ held
    · have step : asks held address = held.erase address ++ [address] := by rw [asks, ite_eq_left member]
      have same : (asks held address).Perm held := asks_perm (.inl member)
      have unmoved : address ∉ front := fun member => new (List.mem_append_left _ member)
      have inside : address ∈ ahead := by
        rw [order] at member
        rcases List.mem_append.mp member with first | back
        · exact (List.mem_append.mp first).resolve_left unmoved
        · exact absurd (List.mem_filter.mp back).1 fresh
      have alone : ahead.Nodup := (List.nodup_append.mp (List.nodup_append.mp (order ▸ nodup)).1).2.1
      refine ih _ (ahead.erase address) _ distinct ?_ (fun other inside => ?_) (same.nodup_iff.mpr nodup)
        fun other inside => ?_
      · have again : (done ++ [address]).filter (fun other => other ∈ asks held address) =
            done.filter (fun other => other ∈ held) ++ [address] := by
          simp only [same.mem_iff, List.filter_append, List.filter_cons, List.filter_nil, member, decide_true,
            ↓reduceIte]
        rw [again, step]
        conv_lhs => rw [order]
        rw [List.append_assoc front, List.erase_append_right _ unmoved, List.erase_append_left _ inside]
        simp only [List.append_assoc]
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
            exact absurd (by rw [order]; exact List.mem_append_left _ (List.mem_append_right _ inside)) member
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
          simp only [List.append_assoc]
        · rcases List.mem_cons.mp (rest other inside) with same | later
          · subst same
            exact absurd (by rw [order]; exact List.mem_append_left _ (List.mem_append_right _ inside)) member
          · exact later
        · exact List.nodup_append.mpr ⟨nodup, by simp, fun a held b last same =>
            member (List.mem_singleton.mp last ▸ same ▸ held)⟩
        · rcases List.mem_append.mp inside with earlier | last
          · rcases whole other earlier with held | most
            · exact .inl (List.mem_append_left _ held)
            · exact absurd most full
          · exact .inl (List.mem_append_right _ last)

/-- Where the first ones held stand in front of the ones asked for, asking for the rest leaves the ones asked for. -/
private theorem asks_rest {asked held rest : List U32} {n : Nat} (distinct : asked.Nodup) (nodup : held.Nodup)
    (named : ∀ address ∈ held, address ∈ asked) (split : held.take n ++ rest = asked) :
    Settled4 asked (rest.foldl asks held) := by
  have whole := List.take_append_drop n held
  have apart := (List.nodup_append.mp (whole.symm ▸ nodup)).2.2
  have settled := asks_all (held.take n) rest [] (held.drop n) held (by simpa [split] using distinct) (by simp)
    (fun address member => (List.mem_append.mp (split ▸ named address (List.mem_of_mem_drop member))).resolve_left
      fun front => apart _ front _ member rfl) nodup (by simp)
  simpa [split] using settled

/-- Asking again for the rest of what is settled changes nothing. -/
private theorem asks_again {asked held rest : List U32} {n : Nat} (distinct : asked.Nodup)
    (settled : Settled4 asked held) (split : held.take n ++ rest = asked) : rest.foldl asks held = held := by
  have same := asks_all_perm fun address member => settled.whole address (split ▸ List.mem_append_right _ member)
  have again := asks_rest distinct (settled.ordered ▸ distinct.filter _)
    (fun address member => (List.mem_filter.mp (settled.ordered ▸ member)).1) split
  refine again.ordered.trans (Eq.trans (List.filter_congr fun address _ => ?_) settled.ordered.symm)
  simp only [same.mem_iff]

/-- They are all held where four or fewer are asked for. -/
theorem Settled4.all {asked held : List U32} (settled : Settled4 asked held) (few : asked.length ≤ 4) :
    held = asked := by
  have sub : held.Sublist asked := settled.ordered ▸ List.filter_sublist
  by_cases four : held.length = 4
  · exact sub.eq_of_length (by have := sub.length_le; omega)
  · refine settled.ordered.trans (List.filter_eq_self.mpr fun address member => ?_)
    simpa using (settled.whole address member).resolve_right four

theorem eraseDups_nodup (count : Nat) : ∀ asked : List U32, asked.length ≤ count → asked.eraseDups.Nodup := by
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

private theorem given4_eq (asked : List U32) : StackEffect.given4 asked = asked.eraseDups.take 4 := by
  induction asked using List.reverseRecOn with
  | nil => rfl
  | append_singleton asked address ih =>
    rw [StackEffect.given4_append, ih, StackEffect.heldWith, List.eraseDups_append]
    by_cases full : asked.eraseDups.length < 4
    · rw [List.take_of_length_le (by omega)]
      by_cases again : address ∈ asked
      · rw [ite_eq_left (.inl (List.mem_eraseDups.mpr again))]
        simp [List.removeAll, again, List.take_of_length_le (Nat.le_of_lt full)]
      · rw [ite_eq_right (by rintro (member | four); exacts [again (List.mem_eraseDups.mp member), by omega])]
        rw [show [address].removeAll asked = [address] by simp [List.removeAll, again], List.take_of_length_le (by
          simp [List.eraseDups_cons]; omega)]
        simp [List.eraseDups_cons]
    · rw [ite_eq_left (.inr (by rw [List.length_take]; omega)), List.take_append_of_le_length (by omega)]

/-- What `kept_addrs4` calls the addresses given are the ones `configure` installs, four at the most. -/
private theorem given4_installs (addrs4 : Array Cidr4 8#usize) (len4 : Usize) :
    StackEffect.given4 (StackEffect.asks4 addrs4 len4.val) = (installs4 addrs4 len4 0#usize).take 4 := by
  rw [given4_eq, installs4, List.filter_eq_self.mpr (by simp [asked4])]
  rfl

/-- `configure_loop0` keeps the addresses asked for, in their order, and no other. -/
private theorem loop0_held4 {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize} {link : lm.State} {t : _}
    (run : Stack.configure_loop0 lm.mem im.mem addrs4 len4 link at_ = ok t) (rows : link.addresses_len.val ≤ 4)
    (front : ∀ address ∈ (held4 link).take at_.val, address ∈ asked4 addrs4 len4 0#usize) :
    (held4 (unpackLoop0 t)).Sublist (held4 link) ∧
      (∀ address ∈ held4 (unpackLoop0 t), address ∈ asked4 addrs4 len4 0#usize) ∧
      (unpackLoop0 t).addresses_len.val ≤ 4 ∧ (unpackLoop0 t).broadcasts_capacity = link.broadcasts_capacity ∧
      ((∀ address ∈ held4 link, address ∈ asked4 addrs4 len4 0#usize) → unpackLoop0 t = link) := by
  revert run rows front
  refine Stack.configure_loop0.fixpoint_induct lm.mem im.mem addrs4 len4
    (motive := fun f => ∀ (link : lm.State) (at_ : Usize) t, f link at_ = ok t →
      link.addresses_len.val ≤ 4 →
      (∀ address ∈ (held4 link).take at_.val, address ∈ asked4 addrs4 len4 0#usize) →
      (held4 (unpackLoop0 t)).Sublist (held4 link) ∧
        (∀ address ∈ held4 (unpackLoop0 t), address ∈ asked4 addrs4 len4 0#usize) ∧
        (unpackLoop0 t).addresses_len.val ≤ 4 ∧ (unpackLoop0 t).broadcasts_capacity = link.broadcasts_capacity ∧
        ((∀ address ∈ held4 link, address ∈ asked4 addrs4 len4 0#usize) → unpackLoop0 t = link))
    (Loop.answers_admissible2 fun (link : lm.State) (at_ : Usize) t => link.addresses_len.val ≤ 4 →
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
  · simp only [more, ↓reduceIte, LinkLayerState.array_as_ref_eq, Std.bind_ok, StackEffect.read_place] at run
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
        capacity.trans (by rw [LinkAddress4.address4_frame lm.mem call]), fun all => ?_⟩
      exact absurd (all address (List.mem_of_getElem? here)) unwanted
  · simp only [more, ↓reduceIte, ok.injEq] at run
    subst run
    refine ⟨.refl _, ?_, rows, rfl, fun _ => rfl⟩
    rw [List.take_of_length_le (by have : ¬ at_.val < link.addresses_len.val := more; omega)] at front
    exact front

/-- A course that asks Link for `asked`. -/
private theorem course_held4 {now : U64} {link out : lm.State}
    {steps : List (ConfigureLinkCall × lm.State)} (course : ConfigureLinkCourse now link steps out) :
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
      have run : Link.address4 lm.mem link (.Install address) = ok next := run
      obtain ⟨held, rows1⟩ := LinkAddress4.install_leaves rows run
      have held : held4 next = asks (held4 link) address := held
      obtain ⟨after, rows2, capacity, again⟩ := ih asked names rows1
      refine ⟨by rw [after, held]; rfl, rows2,
        capacity.trans (by rw [LinkAddress4.address4_frame lm.mem run]), fun stays => ?_⟩
      obtain ⟨frame, past⟩ := LinkAddress4.install_again rows (stays address (by simp)) run
      have same := asks_perm (stays address (by simp))
      have count : next.addresses_len = link.addresses_len := by rw [frame]
      obtain ⟨frame2, past2⟩ := again fun other member => by
        rw [held, same.mem_iff, same.length_eq]
        exact stays other (by simp [member])
      rw [count] at past2
      refine ⟨?_, past2.trans past⟩
      rw [frame2, frame]

variable {before out : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
  {routing : fictionet_layer_ip.given.Routing}

private theorem unpack_eq (t) : unpackConfigureKept4 t = unpackLoop0 (lm := lm) t := rfl

/-- The addresses that stay in front of Link are the first ones asked for, and the rest are what it is asked for. -/
private theorem NativeStackConfigureStages.asked_rest
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) (rows : before.link.addresses_len.val ≤ 4) :
    ∃ rest, (held4 stages.linkKept4).take stages.kept.val ++ rest = installs4 v4 stages.len4 0#usize ∧
      ((installs4 v4 stages.len4 0#usize).filter fun address =>
        address ∉ (held4 stages.linkKept4).take stages.kept.val) = rest := by
  obtain ⟨n, le, front⟩ := (stages.keeps rows).2.front
  obtain ⟨more, all⟩ := StackEffect.asks4_upto v4 le
  have ahead := StackEffect.given4_prefix (StackEffect.asks4 v4 n) more
  rw [← all, ← front, given4_installs] at ahead
  obtain ⟨rest, split⟩ := ahead.trans (List.take_prefix _ _)
  refine ⟨rest, split, ?_⟩
  have apart := (List.nodup_append.mp (split.symm ▸ installs4_nodup v4 stages.len4 0#usize)).2.2
  rw [← split, List.filter_append, List.filter_eq_nil_iff.mpr (by simp), List.nil_append, List.filter_eq_self]
  exact fun address member => by simpa using fun front => apart _ front _ member rfl

/-- After the IPv4 stages Link holds the addresses given, or four of them. -/
theorem NativeStackConfigureStages.held4_given (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (rows : before.link.addresses_len.val ≤ 4) (distinct : (held4 before.link).Nodup) :
    Settled4 (installs4 v4 stages.len4 0#usize) (held4 stages.linkV4) ∧ stages.linkV4.addresses_len.val ≤ 4 ∧
      stages.linkV4.broadcasts_capacity = before.link.broadcasts_capacity := by
  obtain ⟨native, clear, cleared⟩ := stages.withdraw4
  obtain ⟨sub, asked, small, capacity, _⟩ := loop0_held4 clear rows (by simp)
  rw [← unpack_eq, ← cleared] at sub asked small capacity
  obtain ⟨steps, added, course, names, wanted⟩ := configure_loop1_course before.last_now stages.address4
  obtain ⟨rest, split, left⟩ := stages.asked_rest rows
  obtain ⟨held, small1, capacity1, _⟩ := course_held4 course _ names small
  refine ⟨?_, small1, capacity1.trans capacity⟩
  rw [held, wanted small (stages.keeps rows).2.le, left]
  exact asks_rest (installs4_nodup _ _ _) (sub.nodup distinct)
    (fun address member => installs4_mem.mpr (asked address member)) split

/-- Where every address Link holds is asked for, the IPv4 withdrawals leave it as it was. -/
private theorem NativeStackConfigureStages.linkKept4_same
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) (rows : before.link.addresses_len.val ≤ 4)
    (asked : ∀ address ∈ held4 before.link, address ∈ asked4 v4 stages.len4 0#usize) :
    stages.linkKept4 = before.link := by
  obtain ⟨native, clear, cleared⟩ := stages.withdraw4
  rw [cleared, unpack_eq]
  exact (loop0_held4 clear rows (by simp)).2.2.2.2 asked

/-- Where Link holds the addresses given, or four of them, the IPv4 stages return it as it was. -/
theorem NativeStackConfigureStages.linkV4_same (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (rows : before.link.addresses_len.val ≤ 4)
    (held : Settled4 (installs4 v4 stages.len4 0#usize) (held4 before.link)) : stages.linkV4 = before.link := by
  have still := stages.linkKept4_same rows fun address member =>
    installs4_mem.mp (List.mem_filter.mp (held.ordered ▸ member)).1
  obtain ⟨steps, added, course, names, wanted⟩ := configure_loop1_course before.last_now stages.address4
  obtain ⟨rest, split, left⟩ := stages.asked_rest rows
  have wanted := (wanted (stages.keeps rows).1 (stages.keeps rows).2.le).trans left
  subst wanted
  rw [still] at course split
  obtain ⟨after, _, _, same⟩ := course_held4 course _ names rows
  obtain ⟨frame, past⟩ := same fun address member => held.whole address (split ▸ List.mem_append_right _ member)
  rw [asks_again (installs4_nodup _ _ _) held split] at after
  have count : stages.linkV4.addresses_len = before.link.addresses_len := by rw [frame]
  have table : stages.linkV4.addresses = before.link.addresses := by
    rw [Std.Array.eq_iff]
    rw [held4, held4, count] at after
    rw [← List.take_append_drop before.link.addresses_len.val stages.linkV4.addresses.val, after, past,
      List.take_append_drop]
  rw [frame, table]

/-- The stages after the IPv4 ones leave Link its IPv4 addresses. -/
theorem NativeStackConfigureStages.addresses_after
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    out.link.addresses = stages.linkV4.addresses ∧ out.link.addresses_len = stages.linkV4.addresses_len := by
  obtain ⟨native, withdraw, withdrawn⟩ := stages.withdraw6
  have kept := (configure_loop2_keeps withdraw).trans (withdrawn ▸ configure_loop3_keeps stages.install6)
  have set : stages.withBroadcasts.addresses = stages.linkV4.addresses ∧
      stages.withBroadcasts.addresses_len = stages.linkV4.addresses_len :=
    stages.from_broadcasts (P := fun link => link.addresses = stages.linkV4.addresses ∧
      link.addresses_len = stages.linkV4.addresses_len) ⟨rfl, rfl⟩ fun _ run =>
      ⟨(set_ipv4_broadcasts_keeps run).2.1, (set_ipv4_broadcasts_keeps run).2.2.1⟩
  rw [stages.returned_layers.1]
  exact ⟨kept.2.1.trans set.1, kept.2.2.1.trans set.2⟩

/-- **An accepted configuration with four different IPv4 addresses or fewer leaves Link holding them**, each once, in
the order given. -/
theorem NativeStackConfigureStages.holds_given (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (rows : before.link.addresses_len.val ≤ 4) (distinct : (held4 before.link).Nodup)
    (few : (installs4 v4 stages.len4 0#usize).length ≤ 4) :
    held4 out.link = installs4 v4 stages.len4 0#usize := by
  rw [held4, stages.addresses_after.1, stages.addresses_after.2]
  exact (stages.held4_given rows distinct).1.all few

/-- **A configuration with the IPv4 addresses Link holds, in their order, asks Link for none and withdraws none.** -/
theorem NativeStackConfigureStages.Calls4.none_same
    {stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out} {gone4 added4 : List U32}
    (calls : stages.Calls4 gone4 added4) (rows : before.link.addresses_len.val ≤ 4)
    (same : held4 before.link = installs4 v4 stages.len4 0#usize) : gone4 = [] ∧ added4 = [] := by
  have asked : ∀ address ∈ held4 before.link, address ∈ asked4 v4 stages.len4 0#usize := fun _ member =>
    installs4_mem.mp (same ▸ member)
  have size : (held4 before.link).length = before.link.addresses_len.val := by
    rw [List.length_take, show before.link.addresses.val.length = 4 from before.link.addresses.property]; omega
  have keeps := (stages.keeps rows).2
  have wanted := calls.added rows
  rw [stages.linkKept4_same rows asked] at keeps wanted
  have all := keeps.all (by rw [given4_installs, ← same, List.take_of_length_le (by omega)])
  rw [all, List.take_of_length_le (by omega), same, List.filter_eq_nil_iff.mpr (by simp)] at wanted
  exact ⟨calls.none_out asked, wanted⟩

/-- Its calls on Link are those for the broadcasts and the IPv6 addresses. -/
theorem NativeStackConfigureStages.linkCourse_same
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) {gone added : List U128}
    (calls : stages.LinkCalls gone added) (rows : before.link.addresses_len.val ≤ 4)
    (same : held4 before.link = installs4 v4 stages.len4 0#usize) :
    ∃ steps, ConfigureLinkCourse before.last_now before.link steps out.link ∧
      steps.map Prod.fst = stages.linkCallList [] [] gone added := by
  obtain ⟨steps, _, _, course, names, calls4⟩ := stages.linkCourse calls
  obtain ⟨rfl, rfl⟩ := calls4.none_same rows same
  exact ⟨steps, course, names⟩

#print axioms NativeStackConfigureStages.held4_given
#print axioms NativeStackConfigureStages.linkV4_same
#print axioms NativeStackConfigureStages.holds_given
#print axioms NativeStackConfigureStages.linkCourse_same

end StackGlue.Poll

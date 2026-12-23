import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollEntryRoutesLinkFactor
import StackProofs.Effect.Stack.KeptAddrs4
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Effect.AddressCount

/-! # The IPv4 addresses Link holds after a `Stack.configure`

They are the ones given, in order, with one given twice held once and four at
the most. Where Link holds those already, the IPv4 loops return it as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open LinkAddress4 (held4)
open StackEffect (given4 asks4 heldWith)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What a Link that holds `held` holds after `asked` are asked for in order. -/
private abbrev installs (held asked : List U32) : List U32 :=
  asked.foldl heldWith held

private theorem given_stays {asked : List U32} {address : U32} (mem : address ∈ asked) :
    heldWith (given4 asked) address = given4 asked := by
  rw [heldWith, ite_eq_left]
  obtain ⟨front, back, rfl⟩ := List.append_of_mem mem
  have ahead := StackEffect.given4_prefix (front ++ [address]) back
  rw [List.append_assoc, List.singleton_append, StackEffect.given4_append] at ahead
  by_cases stays : address ∈ given4 front ∨ (given4 front).length = 4
  · rw [heldWith, ite_eq_left stays] at ahead
    rcases stays with member | full
    · exact .inl (ahead.subset member)
    · refine .inr (Nat.le_antisymm ?_ (full ▸ ahead.length_le))
      exact given4_length _
  · rw [heldWith, ite_eq_right stays] at ahead
    exact .inl (ahead.subset (by simp))
where
  given4_length (asked : List U32) : (given4 asked).length ≤ 4 := by
    induction asked using List.reverseRecOn with
    | nil => simp [given4]
    | append_singleton asked address ih =>
      rw [StackEffect.given4_append, heldWith]
      split
      · exact ih
      · next new =>
        rw [List.length_append, List.length_singleton]
        have : (given4 asked).length ≠ 4 := fun full => new (.inr full)
        omega

private theorem installs_stay {held asked : List U32}
    (stay : ∀ address ∈ asked, heldWith held address = held) : installs held asked = held := by
  induction asked with
  | nil => rfl
  | cons address asked ih =>
    rw [installs, List.foldl_cons, stay address (by simp)]
    exact ih fun other mem => stay other (by simp [mem])

/-- Asking for all of them on top of what the first ones leave gives what all leave. -/
private theorem installs_given {asked more : List U32} :
    installs (given4 asked) (asked ++ more) = given4 (asked ++ more) := by
  rw [installs, List.foldl_append]
  have stay := installs_stay (held := given4 asked) (asked := asked) fun _ => given_stays
  unfold installs at stay
  rw [stay, given4, given4, List.foldl_append]

/-- `configure_loop0` leaves the addresses in front. -/
private theorem loop0_held4 {link : StackDriven.LinkState} {kept : Usize} {t : _}
    (run : Stack.configure_loop0 link kept = ok t) (rows : link.addresses_len.val ≤ 4)
    (distinct : (held4 link).Nodup) :
    held4 (unpackLoop0 t) = (held4 link).take kept.val ∧ (unpackLoop0 t).addresses_len.val ≤ 4 ∧
      (unpackLoop0 t).broadcasts_capacity = link.broadcasts_capacity := by
  revert run rows distinct
  refine Stack.configure_loop0.fixpoint_induct kept
    (motive := fun f => ∀ (link : StackDriven.LinkState) t, f link = ok t → link.addresses_len.val ≤ 4 →
      (held4 link).Nodup → held4 (unpackLoop0 t) = (held4 link).take kept.val ∧
        (unpackLoop0 t).addresses_len.val ≤ 4 ∧ (unpackLoop0 t).broadcasts_capacity = link.broadcasts_capacity)
    (Loop.answers_admissible1 fun (link : StackDriven.LinkState) t => link.addresses_len.val ≤ 4 →
      (held4 link).Nodup → held4 (unpackLoop0 t) = (held4 link).take kept.val ∧
        (unpackLoop0 t).addresses_len.val ≤ 4 ∧ (unpackLoop0 t).broadcasts_capacity = link.broadcasts_capacity)
    ?_ link t
  intro rec ih link t run rows distinct
  dsimp only at run
  have size : (held4 link).length = link.addresses_len.val := by
    rw [held4, List.length_take, show link.addresses.val.length = 4 from link.addresses.property]
    omega
  by_cases more : link.addresses_len > kept
  · simp only [more, ↓reduceIte] at run
    have below : kept.val < link.addresses_len.val := more
    obtain ⟨address, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, call, run⟩ := Library.bind_ok_inv run
    obtain ⟨done, answer⟩ := LinkAddress4.withdraw_answers link address rows
    obtain rfl := Library.ok_inj (call.symm.trans answer.run)
    have here : (held4 link)[kept.val]'(by omega) = address := by
      have at_ : link.addresses.val[kept.val]? = some address := by
        unfold Array.index_usize at read
        split at read
        · simp at read
        · next found => cases Library.ok_inj read; exact found
      rw [← List.getElem?_take_of_lt below] at at_
      exact (List.getElem?_eq_some_iff.mp at_).2
    have shorter : held4 next = (held4 link).eraseIdx kept.val := by
      rw [answer.held, ← here]
      exact distinct.erase_getElem _ (by omega)
    obtain ⟨held, rows', cap⟩ := ih next t run answer.len (by rw [shorter]; exact distinct.eraseIdx _)
    refine ⟨?_, rows', cap.trans (by rw [LinkAddress4.address4_frame linkMem call])⟩
    rw [held, shorter, List.take_eraseIdx_eq_take_of_le _ _ _ (Nat.le_refl _)]
  · simp only [more, ↓reduceIte, ok.injEq] at run
    subst run
    refine ⟨(List.take_of_length_le ?_).symm, rows, rfl⟩
    change (held4 link).length ≤ _
    rw [size]; exact Nat.le_of_not_lt more

/-- `configure_loop1` asks Link for each address given from place `at_` on. -/
private theorem loop1_held4 {addrs4 : Array Cidr4 8#usize} {len : Usize} (fits : len.val ≤ 8) :
    ∀ (left : Nat) {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
      {rows rows' : Array U32 4#usize} {count count' at_ : Usize}, len.val - at_.val ≤ left →
      Stack.configure_loop1 addrs4 len host link rows count at_ = ok (host', link', rows', count') →
      link.addresses_len.val ≤ 4 →
      held4 link' = installs (held4 link) ((asks4 addrs4 len.val).drop at_.val) ∧ link'.addresses_len.val ≤ 4 ∧
        link'.broadcasts_capacity = link.broadcasts_capacity ∧
        ((∀ address ∈ (asks4 addrs4 len.val).drop at_.val, heldWith (held4 link) address = held4 link) →
          link' = link) := by
  have size : (asks4 addrs4 len.val).length = len.val := by
    rw [asks4, List.length_map, List.length_take, show addrs4.val.length = 8 from addrs4.property]
    omega
  intro left
  induction left with
  | zero =>
    intro host host' link link' rows rows' count count' at_ bound run small
    have stop : ¬ at_ < len := by intro more; have : at_.val < len.val := more; omega
    rw [StackEffect.configure_loop1_eq, ite_eq_right stop] at run
    cases Library.ok_inj run
    rw [List.drop_of_length_le (by omega)]
    exact ⟨rfl, small, rfl, fun _ => rfl⟩
  | succ left ih =>
    intro host host' link link' rows rows' count count' at_ bound run small
    by_cases more : at_ < len
    · have below : at_.val < len.val := more
      rw [StackEffect.configure_loop1_eq, ite_eq_left more] at run
      obtain ⟨cidr, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨added, host1⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨host2, rows2, count2, cidr2⟩, noted, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, call, run⟩ := Library.bind_ok_inv run
      obtain ⟨at1, step, rest⟩ := Library.bind_ok_inv run
      have one : at1.val = at_.val + 1 := Library.add_val step
      have same : cidr2 = cidr := by
        cases added with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at noted
          cases Library.ok_inj noted; rfl
        | true =>
          simp only [↓reduceIte] at noted
          obtain ⟨⟨_, _, _⟩, _, noted⟩ := Library.bind_ok_inv noted
          cases Library.ok_inj noted; rfl
      subst same
      obtain ⟨done, answer⟩ := LinkAddress4.install_answers link cidr2.address small
      obtain rfl := Library.ok_inj (call.symm.trans answer.run)
      have asks : (asks4 addrs4 len.val).drop at_.val = cidr2.address :: (asks4 addrs4 len.val).drop at1.val := by
        have at_read : addrs4.val[at_.val]? = some cidr2 := by
          unfold Array.index_usize at read
          split at read
          · simp at read
          · next found => cases Library.ok_inj read; exact found
        rw [List.drop_eq_getElem_cons (by omega), one]
        congr 1
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem, asks4, List.getElem?_map, List.getElem?_take_of_lt below, at_read]
        rfl
      obtain ⟨held, small', cap, stays⟩ := ih (at_ := at1) (by omega) rest answer.len
      rw [asks]
      refine ⟨by rw [held, answer.held]; rfl, small',
        cap.trans (by rw [LinkAddress4.address4_frame linkMem call]), fun stay => ?_⟩
      have still := answer.same (by
        have first := stay cidr2.address (by simp)
        by_contra new
        rw [heldWith, ite_eq_right new] at first
        simp at first)
      subst still
      exact stays fun address mem => stay address (by simp [mem])
    · rw [StackEffect.configure_loop1_eq, ite_eq_right more] at run
      cases Library.ok_inj run
      rw [List.drop_of_length_le (by have : ¬ at_.val < len.val := more; omega)]
      exact ⟨rfl, small, rfl, fun _ => rfl⟩

variable {before out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
  {routing : fictionet_layer_ip.given.Routing}

private theorem NativeStackConfigureStages.fits4 (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    stages.len4.val ≤ 8 := by
  have := StackEffect.address_count_val stages.length4
  omega

private theorem unpack_eq (t) : unpackConfigureClearV4 t = unpackLoop0 t := rfl

/-- After the IPv4 stages Link holds the addresses given. -/
theorem NativeStackConfigureStages.held4_given (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (rows : before.link.addresses_len.val ≤ 4) (distinct : (held4 before.link).Nodup) :
    held4 stages.linkV4 = given4 (asks4 v4 stages.len4.val) ∧ stages.linkV4.addresses_len.val ≤ 4 ∧
      stages.linkV4.broadcasts_capacity = before.link.broadcasts_capacity := by
  obtain ⟨native, clear, cleared⟩ := stages.clearV4
  obtain ⟨kept, keeps⟩ := StackEffect.kept_addrs4_spec rows v4 stages.fits4
  obtain rfl := Library.ok_inj (stages.keeps4.symm.trans keeps.run)
  obtain ⟨front, small, cap⟩ := loop0_held4 clear rows distinct
  rw [← unpack_eq, ← cleared] at front small cap
  obtain ⟨held, small', cap', _⟩ := loop1_held4 stages.fits4 _ (Nat.le_refl _) stages.address4 small
  refine ⟨?_, small', cap'.trans cap⟩
  obtain ⟨n, le, given⟩ := keeps.front
  obtain ⟨more, all⟩ := StackEffect.asks4_upto v4 le
  rw [held, front, given, show ((0#usize : Usize).val) = 0 from rfl, List.drop_zero, all]
  exact installs_given

/-- Where Link holds the addresses given, the IPv4 stages return it as it was. -/
theorem NativeStackConfigureStages.linkV4_same (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (rows : before.link.addresses_len.val ≤ 4)
    (held : held4 before.link = given4 (asks4 v4 stages.len4.val)) : stages.linkV4 = before.link := by
  obtain ⟨native, clear, cleared⟩ := stages.clearV4
  obtain ⟨kept, keeps⟩ := StackEffect.kept_addrs4_spec rows v4 stages.fits4
  obtain rfl := Library.ok_inj (stages.keeps4.symm.trans keeps.run)
  have still : stages.linkCleared = before.link := by
    rw [keeps.all held, StackEffect.configure_loop0_eq,
      ite_eq_right (show ¬ before.link.addresses_len > before.link.addresses_len from Nat.lt_irrefl _)] at clear
    rw [cleared, ← Library.ok_inj clear]
    rfl
  obtain ⟨_, _, _, same⟩ := loop1_held4 stages.fits4 _ (Nat.le_refl _) stages.address4 (by rw [still]; exact rows)
  rw [still] at same
  refine same fun address mem => ?_
  rw [held]
  exact given_stays (List.mem_of_mem_drop mem)

#print axioms NativeStackConfigureStages.held4_given
#print axioms NativeStackConfigureStages.linkV4_same

end StackGlue.Poll

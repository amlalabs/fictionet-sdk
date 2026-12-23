import StackProofs.Top.Glue.PollConfigureLinkCalls
import LinkLayer.Lemmas.Nd.Core.WithDest

/-! # The IPv6 address rows a `Stack.configure` keeps

An address held before and asked for again keeps its whole row: its state,
its test and its deadline. The addresses left out go. A new row comes after
the kept ones. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open StackEffect.Tx (linkMem)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- The place read by a successful index. -/
theorem index_usize_read {α : Type} {n : Usize} {values : Array α n} {at_ : Usize} {value : α}
    (run : Array.index_usize values at_ = ok value) : values.val[at_.val]? = some value := by
  unfold Array.index_usize at run
  split at run
  · simp at run
  · next found => cases Library.ok_inj run; exact found

private theorem contains_addr6_loop_found {addrs6 : Array Cidr6 8#usize} {address : U128} {limit : Usize}
    (bound : limit.val ≤ 8) :
    ∀ (left : Nat) (at_ : Usize) (seen : Bool) {found : Bool}, limit.val - at_.val = left →
      contains_addr6_loop addrs6 address limit seen at_ = ok found →
      (found = true ↔ seen = true ∨ address ∈ ((addrs6.val.take limit.val).drop at_.val).map Cidr6.address) := by
  have size : addrs6.val.length = 8 := addrs6.property
  intro left
  induction left with
  | zero =>
    intro at_ seen found none run
    have stop : ¬ at_ < limit := by intro less; have : at_.val < limit.val := less; omega
    rw [contains_addr6_loop] at run
    simp only [stop, ↓reduceIte, ok.injEq] at run
    subst run
    rw [List.drop_of_length_le (by rw [List.length_take]; omega)]
    simp
  | succ left ih =>
    intro at_ seen found some run
    have go : at_ < limit := by change at_.val < limit.val; omega
    have goes : at_.val < limit.val := go
    rw [contains_addr6_loop] at run
    simp only [go, ↓reduceIte] at run
    obtain ⟨cidr, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨seen', mark, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, step, run⟩ := Library.bind_ok_inv run
    have place : next.val = at_.val + 1 := Library.add_val step
    have rest := ih next seen' (by omega) run
    have split : (addrs6.val.take limit.val).drop at_.val =
        cidr :: (addrs6.val.take limit.val).drop next.val := by
      have inside : at_.val < (addrs6.val.take limit.val).length := by rw [List.length_take]; omega
      rw [List.drop_eq_getElem_cons inside, place]
      congr 1
      have here := index_usize_read read
      rw [← List.getElem?_take_of_lt goes, List.getElem?_eq_getElem inside] at here
      exact Option.some.inj here
    rw [rest, split]
    by_cases same : cidr.address = address
    · simp only [same, ↓reduceIte, ok.injEq] at mark
      simp [← mark, same]
    · simp only [same, ↓reduceIte, ok.injEq] at mark
      subst mark
      simp [Ne.symm same]

/-- `contains_addr6` reads exactly the asked addresses. -/
theorem contains_addr6_asked {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {address : U128} {found : Bool}
    (run : contains_addr6 addrs6 len6 address = ok found) :
    found = true ↔ address ∈ asked6 addrs6 len6 := by
  unfold contains_addr6 at run
  rw [StackEffect.iface_max_addr_count_eq, Std.bind_ok] at run
  obtain ⟨limit, limited, run⟩ := Library.bind_ok_inv run
  have size : addrs6.val.length = 8 := addrs6.property
  have eight : (8#usize : Usize).val = 8 := rfl
  have bound : limit.val ≤ 8 ∧ addrs6.val.take limit.val = addrs6.val.take len6.val := by
    split at limited
    · next less =>
      cases Library.ok_inj limited
      have : len6.val < 8 := less
      exact ⟨by omega, rfl⟩
    · next less =>
      cases Library.ok_inj limited
      have : ¬ len6.val < 8 := less
      exact ⟨by omega, by rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]⟩
  have read := contains_addr6_loop_found bound.1 (limit.val - (0#usize : Usize).val) 0#usize false rfl run
  rw [read, bound.2]
  simp [asked6]

private theorem pop_owed_nd {link next : StackDriven.LinkState} {at_ : Usize} {item : Owed}
    (run : Link.pop_owed linkMem link at_ = ok (item, next)) : next.nd = link.nd := by
  unfold Link.pop_owed at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  rfl

private theorem drop_owed_na_nd {link next : StackDriven.LinkState} {address : U128}
    (run : discovery.Link.drop_owed_na linkMem link address = ok next) : next.nd = link.nd := by
  unfold discovery.Link.drop_owed_na at run
  obtain ⟨owed, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨t, loop, run⟩ := Library.bind_ok_inv run
  have same : next = unpackLoop0 t := by cases t; exact (Library.ok_inj run).symm
  rw [same]
  clear same run
  revert loop
  refine discovery.Link.drop_owed_na_loop.fixpoint_induct linkMem address (Slice.len owed)
    (motive := fun f => ∀ (link : StackDriven.LinkState) k t, f link k = ok t → (unpackLoop0 t).nd = link.nd)
    (Loop.answers_admissible2 fun (link : StackDriven.LinkState) _ t => (unpackLoop0 t).nd = link.nd)
    ?_ link 0#usize t
  intro rec ih link k t run
  dsimp only at run
  by_cases more : k < link.owed_len
  · simp only [more, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨gone, _, run⟩ := Library.bind_ok_inv run
    cases gone with
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨⟨_, popped⟩, pop, run⟩ := Library.bind_ok_inv run
      exact (ih popped k t run).trans (pop_owed_nd pop)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨next, _, run⟩ := Library.bind_ok_inv run
      exact ih link next t run
  · simp only [more, ↓reduceIte, ok.injEq] at run
    subst run
    rfl

/-- A withdrawal removes the rows of that address and keeps the others. -/
theorem request_withdraw_heldOwn {link next : StackDriven.LinkState} {now : U64} {address : U128}
    (small : link.nd.own_len.val ≤ 4) (distinct : ((heldOwn link).map nd.Own.address).Nodup)
    (call : discovery.Link.request linkMem link now (.Withdraw address) = ok next) :
    heldOwn next = (heldOwn link).filter (fun own => own.address != address) ∧
      next.nd.own_len.val ≤ 4 := by
  unfold discovery.Link.request at call
  dsimp only at call
  unfold discovery.Link.withdraw at call
  obtain ⟨dropped, drop, call⟩ := Library.bind_ok_inv call
  have same := drop_owed_na_nd drop
  obtain ⟨_, post⟩ := LinkLayerNdCore.withdraw_own_pure dropped address (by rw [same]; exact small)
    (by rw [same]; exact distinct)
  cases Library.ok_inj (call.symm.trans post.run)
  have rows := post.take_eq
  have count := post.own_len
  rw [same] at rows count
  exact ⟨rows, by rw [count]; split <;> omega⟩

/-- Installing an address not held keeps every row held, in place. -/
theorem request_install_missing_heldOwn {link next : StackDriven.LinkState} {now : U64} {address : U128}
    (small : link.nd.own_len.val ≤ 4)
    (missing : nd.Nd.own_place linkMem link.nd address = ok link.nd.own_len)
    (call : discovery.Link.request linkMem link now (.Install address false none none) = ok next) :
    heldOwn link <+: heldOwn next ∧ next.nd.own_len.val ≤ 4 := by
  unfold discovery.Link.request at call
  simp only [core.option.Option.is_some, Option.isSome, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at call
  unfold discovery.Link.install at call
  obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
  obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
  split at call
  · cases Library.ok_inj call; exact ⟨List.prefix_rfl, small⟩
  obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
  obtain ⟨keepNa, _, call⟩ := Library.bind_ok_inv call
  obtain ⟨s1, drop, call⟩ := Library.bind_ok_inv call
  have nd1 : s1.nd = link.nd := by
    cases keepNa with
    | true => simp only [↓reduceIte, ok.injEq] at drop; rw [drop]
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at drop; exact drop_owed_na_nd drop
  obtain ⟨s2, withdraw, call⟩ := Library.bind_ok_inv call
  have same : s2 = s1 := by
    unfold discovery.Link.withdraw_own at withdraw
    rw [nd1, missing, Std.bind_ok] at withdraw
    simp only [↓reduceIte] at withdraw
    exact (Library.ok_inj withdraw).symm
  subst s2
  obtain ⟨cap, capacity, call⟩ := Library.bind_ok_inv call
  have four : cap.val = 4 := by
    unfold nd.Nd.own_capacity at capacity
    simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok, ok.injEq] at capacity
    subst capacity
    simp [Slice.len, Array.val_to_slice]
  by_cases full : s1.nd.own_len = cap
  · simp only [full, ↓reduceIte, ok.injEq] at call
    subst call
    exact ⟨by rw [heldOwn, heldOwn, nd1], by rw [nd1]; exact small⟩
  simp only [full, ↓reduceIte] at call
  have room : link.nd.own_len.val < 4 := by
    have : s1.nd.own_len.val ≠ cap.val := fun same => full (UScalar.eq_of_val_eq same)
    rw [nd1] at this
    omega
  obtain ⟨⟨_, _⟩, _, call⟩ := Library.bind_ok_inv call
  obtain ⟨⟨_, _⟩, _, call⟩ := Library.bind_ok_inv call
  obtain ⟨s3, start, call⟩ := Library.bind_ok_inv call
  have own1 : s1.nd.own = link.nd.own := by rw [nd1]
  have len1 : s1.nd.own_len = link.nd.own_len := by rw [nd1]
  have rows3 : s3.nd.own = link.nd.own ∧ s3.nd.own_len = link.nd.own_len := by
    split at start
    · obtain ⟨_, _, start⟩ := Library.bind_ok_inv start
      obtain ⟨⟨_, _⟩, draw, start⟩ := Library.bind_ok_inv start
      unfold nd.Nd.draw at draw
      obtain ⟨⟨_, _⟩, _, draw⟩ := Library.bind_ok_inv draw
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj draw
      obtain ⟨_, _, start⟩ := Library.bind_ok_inv start
      obtain ⟨_, _, start⟩ := Library.bind_ok_inv start
      obtain ⟨_, _, start⟩ := Library.bind_ok_inv start
      have keeps := LinkEffect.schedule_keeps_parts linkMem start
      exact ⟨Eq.trans (keeps .ndOwn (by decide)) own1,
        Eq.trans (keeps .ndOwnLen (by decide)) len1⟩
    · cases Library.ok_inj start
      exact ⟨own1, len1⟩
  obtain ⟨⟨own, s4⟩, make, call⟩ := Library.bind_ok_inv call
  have rows4 : s4.nd.own = link.nd.own ∧ s4.nd.own_len = link.nd.own_len := by
    unfold discovery.Link.new_own at make
    obtain ⟨⟨_, _⟩, _, make⟩ := Library.bind_ok_inv make
    obtain ⟨_, _, make⟩ := Library.bind_ok_inv make
    split at make
    · obtain ⟨_, _, make⟩ := Library.bind_ok_inv make
      obtain ⟨⟨_, _⟩, nonce, make⟩ := Library.bind_ok_inv make
      unfold nd.Nd.draw_nonce at nonce
      obtain ⟨⟨_, _⟩, _, nonce⟩ := Library.bind_ok_inv nonce
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj nonce
      obtain ⟨_, schedule, make⟩ := Library.bind_ok_inv make
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj make
      have keeps := LinkEffect.schedule_keeps_parts linkMem schedule
      exact ⟨Eq.trans (keeps .ndOwn (by decide)) rows3.1, Eq.trans (keeps .ndOwnLen (by decide)) rows3.2⟩
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj make
      exact rows3
  obtain ⟨⟨state, assigned⟩, _, call⟩ := Library.bind_ok_inv call
  obtain ⟨⟨places, back⟩, mutable, call⟩ := Library.bind_ok_inv call
  obtain ⟨⟨_, rowBack⟩, row, call⟩ := Library.bind_ok_inv call
  obtain ⟨count, counted, call⟩ := Library.bind_ok_inv call
  obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
  have rows5 : next.nd.own = back (rowBack { own with state := state }) ∧ next.nd.own_len = count := by
    cases assigned with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at call; subst call; exact ⟨rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at call
      obtain ⟨⟨_, _⟩, owe, call⟩ := Library.bind_ok_inv call
      cases Library.ok_inj call
      unfold Link.owe_up at owe
      have keeps := LinkEffect.queue_up_keeps_parts linkMem owe
      exact ⟨keeps .ndOwn (by decide), keeps .ndOwnLen (by decide)⟩
  simp only [LinkLayerState.array_as_mut_eq, ok.injEq, Prod.mk.injEq] at mutable
  obtain ⟨rfl, rfl⟩ := mutable
  have size : s4.nd.own.val.length = 4 := s4.nd.own.property
  obtain ⟨place, placed, -, written⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s4.nd.own.to_slice s4.nd.own_len
      (by simp [Array.val_to_slice, size, rows4.2]; omega))
  have rowBackEq : rowBack = place.2 := congrArg Prod.snd (Library.ok_inj (row.symm.trans placed))
  have value : (place.2 { own with state := state }).val =
      s4.nd.own.val.set s4.nd.own_len.val { own with state := state } := by
    rw [written]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
  have rows : next.nd.own.val = link.nd.own.val.set link.nd.own_len.val { own with state := state } := by
    rw [rows5.1, rowBackEq, LinkLayerState.arrayMutBack_val _ _ (by rw [value]; simp), value, rows4.1, rows4.2]
  have longer : count.val = link.nd.own_len.val + 1 := by
    rw [Library.add_val counted, rows4.2]
    rfl
  refine ⟨?_, by rw [rows5.2]; omega⟩
  have front : heldOwn link = (heldOwn next).take link.nd.own_len.val := by
    rw [heldOwn, heldOwn, rows5.2, rows, List.take_take, Nat.min_eq_left (by omega),
      List.take_set_of_le (by omega)]
  rw [front]
  exact List.take_prefix _ _

private theorem ConfigureWithdrawals.heldOwn_from {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link out : StackDriven.LinkState} {gone : List U128}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out)
    (small : link.nd.own_len.val ≤ 4) (distinct : ((heldOwn link).map nd.Own.address).Nodup)
    (passed : ∀ own ∈ (heldOwn link).take at_.val, own.address ∈ asked6 addrs6 len6) :
    heldOwn out = (heldOwn link).filter (fun own => decide (own.address ∈ asked6 addrs6 len6)) ∧
      gone = ((heldOwn link).filter (fun own => decide (own.address ∉ asked6 addrs6 len6))).map nd.Own.address ∧
      out.nd.own_len.val ≤ 4 := by
  have split_at : ∀ {link : StackDriven.LinkState} {at_ : Usize} {own : nd.Own}, at_ < link.nd.own_len →
      Array.index_usize link.nd.own at_ = ok own →
      heldOwn link = (heldOwn link).take at_.val ++ own :: (heldOwn link).drop (at_.val + 1) ∧
        ((heldOwn link).take at_.val).length = at_.val := by
    intro link at_ own more read
    have goes : at_.val < link.nd.own_len.val := more
    have here := index_usize_read read
    rw [← List.getElem?_take_of_lt goes] at here
    change (heldOwn link)[at_.val]? = some own at here
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp here
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← List.take_append_drop at_.val (heldOwn link)]
      rw [List.drop_eq_getElem_cons inside, same]
    · rw [List.length_take]
      exact Nat.min_eq_left (Nat.le_of_lt inside)
  induction calls with
  | @done link at_ last =>
    have stop : ¬ at_.val < link.nd.own_len.val := last
    have all : ∀ own ∈ heldOwn link, own.address ∈ asked6 addrs6 len6 := by
      intro own mem
      refine passed own ?_
      rwa [List.take_of_length_le (by rw [heldOwn, List.length_take]; omega)]
    refine ⟨(List.filter_eq_self.mpr fun own mem => decide_eq_true (all own mem)).symm, ?_, small⟩
    rw [List.filter_eq_nil_iff.mpr fun own mem => by simpa using all own mem]
    rfl
  | @kept link out at_ next own gone more read wanted step rest ih =>
    obtain ⟨halves, front⟩ := split_at more read
    refine ih small distinct fun row mem => ?_
    have place : next.val = at_.val + 1 := Library.add_val step
    rw [place, List.take_add_one] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact passed row mem
    · have goes : at_.val < link.nd.own_len.val := more
      rw [heldOwn, List.getElem?_take_of_lt goes, index_usize_read read] at mem
      simp only [Option.toList_some, List.mem_singleton] at mem
      rw [mem]
      exact (contains_addr6_asked wanted).mp rfl
  | @withdrawn link next out at_ own gone more read unwanted call rest ih =>
    obtain ⟨halves, front⟩ := split_at more read
    have left : own.address ∉ asked6 addrs6 len6 := fun mem => by
      have := (contains_addr6_asked unwanted).mpr mem
      cases this
    obtain ⟨rows, small'⟩ := request_withdraw_heldOwn small distinct call
    have frontOther : ∀ row ∈ (heldOwn link).take at_.val, (row.address != own.address) = true := fun row mem =>
      bne_iff_ne.mpr fun same => left (same ▸ passed row mem)
    have tailOther : ∀ row ∈ (heldOwn link).drop (at_.val + 1), (row.address != own.address) = true := by
      intro row mem
      refine bne_iff_ne.mpr fun same => ?_
      rw [halves, List.map_append, List.map_cons] at distinct
      exact (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1
        (same ▸ List.mem_map_of_mem mem)
    have rows' : heldOwn next = (heldOwn link).take at_.val ++ (heldOwn link).drop (at_.val + 1) := by
      rw [rows]
      conv_lhs => rw [halves]
      rw [List.filter_append, List.filter_cons, List.filter_eq_self.mpr frontOther,
        List.filter_eq_self.mpr tailOther]
      simp
    obtain ⟨kept, goneEq, small''⟩ := ih small'
      (by rw [rows]; exact distinct.sublist (List.filter_sublist.map _))
      (fun row mem => passed row (by
        rwa [rows', List.take_left' front] at mem))
    have frontNone : ((heldOwn link).take at_.val).filter
        (fun row => decide (row.address ∉ asked6 addrs6 len6)) = [] :=
      List.filter_eq_nil_iff.mpr fun row mem => by simpa using passed row mem
    refine ⟨?_, ?_, small''⟩
    · rw [kept, rows']
      conv_rhs => rw [halves]
      simp [List.filter_append, left]
    · rw [goneEq, rows']
      conv_rhs => rw [halves]
      simp only [List.filter_append, List.filter_cons, frontNone, List.nil_append]
      simp [left]

/-- What `configure_loop2` leaves and withdraws. -/
theorem ConfigureWithdrawals.heldOwn_eq {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 : Usize}
    {link out : StackDriven.LinkState} {gone : List U128}
    (calls : ConfigureWithdrawals addrs6 now len6 link 0#usize gone out)
    (small : link.nd.own_len.val ≤ 4) (distinct : ((heldOwn link).map nd.Own.address).Nodup) :
    heldOwn out = (heldOwn link).filter (fun own => decide (own.address ∈ asked6 addrs6 len6)) ∧
      gone = ((heldOwn link).filter (fun own => decide (own.address ∉ asked6 addrs6 len6))).map nd.Own.address ∧
      out.nd.own_len.val ≤ 4 := by
  exact calls.heldOwn_from small distinct (by simp)

/-- What `configure_loop3` keeps and installs. -/
theorem ConfigureInstalls.heldOwn_prefix {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : StackDriven.LinkState} {added : List U128}
    (calls : ConfigureInstalls addrs6 now len6 link j added out)
    (small : link.nd.own_len.val ≤ 4) :
    heldOwn link <+: heldOwn out ∧
      ∀ address ∈ added, address ∈ asked6 addrs6 len6 ∧ address ∉ (heldOwn link).map nd.Own.address := by
  induction calls with
  | done _ => exact ⟨List.prefix_rfl, by simp⟩
  | held _ _ _ _ _ _ ih => exact ih small
  | @installed link after out j next cidr added more read missing call step rest ih =>
    obtain ⟨front, small'⟩ := request_install_missing_heldOwn small missing call
    obtain ⟨front', new⟩ := ih small'
    refine ⟨front.trans front', ?_⟩
    intro address mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨?_, ?_⟩
      · have goes : j.val < len6.val := more
        have here := index_usize_read read
        rw [← List.getElem?_take_of_lt goes] at here
        exact List.mem_map_of_mem (List.mem_of_getElem? here)
      · intro held
        obtain ⟨row, mem, same⟩ := List.mem_map.mp held
        obtain ⟨_, post⟩ := LinkLayerNdCore.own_place_spec link.nd cidr.address small
        cases Library.ok_inj (missing.symm.trans post.run)
        obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
        have less : i < link.nd.own_len.val := by
          rw [heldOwn, List.length_take] at inside
          omega
        refine post.before i less ?_
        rw [← List.getElem?_take_of_lt less]
        change ((heldOwn link)[i]?).map nd.Own.address = _
        rw [List.getElem?_eq_getElem inside, Option.map_some]
        exact congrArg some same
    · obtain ⟨wanted, absent⟩ := new address mem
      exact ⟨wanted, fun held => absent ((front.map _).subset held)⟩

variable {R MB : Usize} {before out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize}
  {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
  {stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out} {gone added : List U128}

/-- The rows of the returned Link, read from the rows before the call. -/
theorem NativeStackConfigureStages.LinkCalls.returned_rows (calls : stages.LinkCalls gone added)
    (small : before.link.nd.own_len.val ≤ 4) (distinct : ((heldOwn before.link).map nd.Own.address).Nodup) :
    (heldOwn before.link).filter (fun own => decide (own.address ∈ asked6 v6 stages.len6)) <+: heldOwn out.link ∧
      gone = ((heldOwn before.link).filter (fun own => decide (own.address ∉ asked6 v6 stages.len6))).map
        nd.Own.address ∧
      ∀ address ∈ added, address ∈ asked6 v6 stages.len6 ∧
        address ∉ (heldOwn before.link).map nd.Own.address := by
  obtain ⟨own, len⟩ := stages.rows_before_withdrawals
  have rows : heldOwn stages.withBroadcasts = heldOwn before.link := by rw [heldOwn, heldOwn, own, len]
  obtain ⟨kept, goneEq, small'⟩ := calls.withdrawals.heldOwn_eq (by rw [len]; exact small)
    (by rw [rows]; exact distinct)
  obtain ⟨front, new⟩ := calls.installs.heldOwn_prefix small'
  rw [rows] at kept goneEq
  rw [stages.returned_layers.1]
  refine ⟨kept ▸ front, goneEq, fun address mem => ⟨(new address mem).1, fun held => (new address mem).2 ?_⟩⟩
  obtain ⟨row, mem', same⟩ := List.mem_map.mp held
  rw [kept]
  exact List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨mem', by
    simpa [same] using (new address mem).1⟩, same⟩

#print axioms contains_addr6_asked
#print axioms request_withdraw_heldOwn
#print axioms request_install_missing_heldOwn
#print axioms ConfigureWithdrawals.heldOwn_eq
#print axioms ConfigureInstalls.heldOwn_prefix
#print axioms NativeStackConfigureStages.LinkCalls.returned_rows

end StackGlue.Poll

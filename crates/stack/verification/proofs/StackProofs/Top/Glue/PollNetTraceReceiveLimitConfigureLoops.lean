import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureCourse
import StackProofs.Top.Glue.PollConfigureAsked4
import StackProofs.Top.Glue.PollConfigureLinkHeld
import LinkLayer.Top.Address4

/-! # The four native loops of one configuration under any receive limit

Each loop, run on the comparison Link, returns the comparison of the Link it returned
on the actual one, and everything else unchanged. Its Link calls form a course: the
withdrawals and installs of IPv4 addresses, and those of IPv6 addresses by the lists
of `ConfigureWithdrawals` and `ConfigureInstalls`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open LinkReceiveLimit (unboundedReceive unboundedReceive_address4 unboundedReceive_request)

set_option autoImplicit false

open LinkLayerForm
open LinkAddress4 (held4)

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- `configure_loop0` as the tuple it returns. -/
theorem loop0_row {im : IpMemory} {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize}
    {link : lm.State} {t : _}
    (run : Stack.configure_loop0 lm.mem im.mem addrs4 len4 link at_ = ok t) :
    Stack.configure_loop0 lm.mem im.mem addrs4 len4 (unboundedReceive link) at_ = ok (LinkReceiveLimit.limitRow (M := lm.M) core.num.Usize.MAX t) ∧
      (unpackLoop0 t).receive_limit = link.receive_limit := by
  revert run
  refine Stack.configure_loop0.fixpoint_induct lm.mem im.mem addrs4 len4
    (motive := fun f => ∀ (link : lm.State) at_ t, f link at_ = ok t →
      Stack.configure_loop0 lm.mem im.mem addrs4 len4 (unboundedReceive link) at_ = ok (LinkReceiveLimit.limitRow (M := lm.M) core.num.Usize.MAX t) ∧
        (unpackLoop0 t).receive_limit = link.receive_limit)
    (Loop.answers_admissible2 fun (link : lm.State) at_ t =>
      Stack.configure_loop0 lm.mem im.mem addrs4 len4 (unboundedReceive link) at_ = ok (LinkReceiveLimit.limitRow (M := lm.M) core.num.Usize.MAX t) ∧
        (unpackLoop0 t).receive_limit = link.receive_limit)
    ?_ link at_ t
  intro rec ih link at_ t h
  dsimp only at h
  rw [Stack.configure_loop0, show (unboundedReceive link).addresses_len = link.addresses_len from rfl,
    show (unboundedReceive link).addresses = link.addresses from rfl]
  by_cases more : at_ < link.addresses_len
  · simp only [more, ↓reduceIte, LinkLayerState.array_as_ref_eq, Std.bind_ok, StackEffect.read_place] at h ⊢
    obtain ⟨_, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨asked, scan, h⟩ := Library.bind_ok_inv h
    rw [read, Std.bind_ok, scan, Std.bind_ok]
    cases asked with
    | true =>
      simp only [↓reduceIte] at h ⊢
      obtain ⟨next, step, h⟩ := Library.bind_ok_inv h
      rw [step, Std.bind_ok]
      exact ih link next t h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
      obtain ⟨called, same⟩ := unboundedReceive_address4 call
      obtain ⟨rest, kept⟩ := ih next at_ t h
      refine ⟨?_, kept.trans same⟩
      erw [called]
      rw [Std.bind_ok]
      exact rest
  · simp only [more, ↓reduceIte, ok.injEq] at h ⊢
    subst h
    exact ⟨rfl, rfl⟩

/-- `configure_loop2` as the tuple it returns. -/
theorem loop2_row {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize} {link : lm.State} {t : _}
    (run : Stack.configure_loop2 lm.mem addrs6 now len6 link at_ = ok t) :
    Stack.configure_loop2 lm.mem addrs6 now len6 (unboundedReceive link) at_ = ok (LinkReceiveLimit.limitRow49 (M := lm.M) core.num.Usize.MAX t) ∧
      (unpackLoop3 t).receive_limit = link.receive_limit := by
  revert run
  refine Stack.configure_loop2.fixpoint_induct lm.mem addrs6 now len6
    (motive := fun f => ∀ (link : lm.State) (at_ : Usize) t, f link at_ = ok t →
      Stack.configure_loop2 lm.mem addrs6 now len6 (unboundedReceive link) at_ = ok (LinkReceiveLimit.limitRow49 (M := lm.M) core.num.Usize.MAX t) ∧
        (unpackLoop3 t).receive_limit = link.receive_limit)
    (Loop.answers_admissible2 fun (link : lm.State) (at_ : Usize) t =>
      Stack.configure_loop2 lm.mem addrs6 now len6 (unboundedReceive link) at_ = ok (LinkReceiveLimit.limitRow49 (M := lm.M) core.num.Usize.MAX t) ∧
        (unpackLoop3 t).receive_limit = link.receive_limit)
    ?_ link at_ t
  intro rec ih link at_ t h
  dsimp only at h
  rw [Stack.configure_loop2, show (unboundedReceive link).nd = link.nd from rfl]
  by_cases more : at_ < link.nd.own_len
  · simp only [more, ↓reduceIte, LinkLayerState.array_as_ref_eq, Std.bind_ok, StackEffect.read_place] at h ⊢
    obtain ⟨own, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨wanted, asked, h⟩ := Library.bind_ok_inv h
    rw [read, Std.bind_ok, asked, Std.bind_ok]
    cases wanted with
    | true =>
      simp only [↓reduceIte] at h ⊢
      obtain ⟨next, step, h⟩ := Library.bind_ok_inv h
      rw [step, Std.bind_ok]
      exact ih link next t h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
      obtain ⟨called, same⟩ := unboundedReceive_request call
      obtain ⟨rest, kept⟩ := ih next at_ t h
      refine ⟨?_, kept.trans same⟩
      erw [called]
      rw [Std.bind_ok]
      exact rest
  · simp only [more, ↓reduceIte, ok.injEq] at h ⊢
    subst h
    exact ⟨rfl, rfl⟩

theorem configure_loop0_unbounded {im : IpMemory} {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize}
    {link : lm.State} {t : _}
    (run : Stack.configure_loop0 lm.mem im.mem addrs4 len4 link at_ = ok t) :
    (∃ u, Stack.configure_loop0 lm.mem im.mem addrs4 len4 (unboundedReceive link) at_ = ok u ∧ unpackLoop0 u = unboundedReceive (unpackLoop0 t)) ∧
      (unpackLoop0 t).receive_limit = link.receive_limit := by
  obtain ⟨same, kept⟩ := loop0_row run
  exact ⟨⟨_, same, rfl⟩, kept⟩

theorem configure_loop0_course {im : IpMemory} {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize}
    {link : lm.State} {t : _} (now : U64)
    (run : Stack.configure_loop0 lm.mem im.mem addrs4 len4 link at_ = ok t) :
    ∃ steps, ∃ gone : List U32, ConfigureLinkCourse now link steps (unpackLoop0 t) ∧
      steps.map Prod.fst = (gone.map fun address => .address4 (.Withdraw address)) ∧
      (∀ address ∈ gone, address ∉ asked4 addrs4 len4 0#usize) ∧
      ((∀ address ∈ held4 link, address ∈ asked4 addrs4 len4 0#usize) → gone = []) := by
  revert run
  refine Stack.configure_loop0.fixpoint_induct lm.mem im.mem addrs4 len4
    (motive := fun f => ∀ (link : lm.State) at_ t, f link at_ = ok t →
      ∃ steps, ∃ gone : List U32, ConfigureLinkCourse now link steps (unpackLoop0 t) ∧
        steps.map Prod.fst = (gone.map fun address => .address4 (.Withdraw address)) ∧
      (∀ address ∈ gone, address ∉ asked4 addrs4 len4 0#usize) ∧
      ((∀ address ∈ held4 link, address ∈ asked4 addrs4 len4 0#usize) → gone = []))
    (Loop.answers_admissible2 fun (link : lm.State) _ t =>
      ∃ steps, ∃ gone : List U32, ConfigureLinkCourse now link steps (unpackLoop0 t) ∧
        steps.map Prod.fst = (gone.map fun address => .address4 (.Withdraw address)) ∧
      (∀ address ∈ gone, address ∉ asked4 addrs4 len4 0#usize) ∧
      ((∀ address ∈ held4 link, address ∈ asked4 addrs4 len4 0#usize) → gone = []))
    ?_ link at_ t
  intro rec ih link at_ t h
  dsimp only at h
  by_cases more : at_ < link.addresses_len
  · simp only [more, ↓reduceIte, LinkLayerState.array_as_ref_eq, Std.bind_ok, StackEffect.read_place] at h
    obtain ⟨held, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨asked, scan, h⟩ := Library.bind_ok_inv h
    cases asked with
    | true =>
      obtain ⟨next, _, h⟩ := Library.bind_ok_inv h
      exact ih link next t h
    | false =>
      obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
      obtain ⟨steps, gone, course, names, out, _⟩ := ih next at_ t h
      obtain ⟨_, answers, reads⟩ := contains_addr4_answers addrs4 len4 held
      cases Library.ok_inj (scan.symm.trans answers)
      have unwanted : held ∉ asked4 addrs4 len4 0#usize := fun wanted => Bool.false_ne_true (reads.mpr wanted)
      refine ⟨_, held :: gone, .call (call := .address4 (.Withdraw held)) call course, by simp [names], ?_, fun all => ?_⟩
      · rintro address (_ | ⟨_, left⟩)
        · exact unwanted
        · exact out address left
      · refine absurd (all held (List.mem_of_getElem? (i := at_.val) ?_)) unwanted
        rw [held4, List.getElem?_take_of_lt more]
        exact index_usize_read read
  · simp only [more, ↓reduceIte, ok.injEq] at h
    subst h
    exact ⟨[], [], .done link, rfl, by simp, fun _ => rfl⟩

theorem configure_loop1_unbounded {im : IpMemory} {addrs4 : Array Cidr4 8#usize} {len4 kept : Usize}
    {host host' : StackHost im} {link link' : lm.State}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    (run : Stack.configure_loop1 lm.mem im.mem addrs4 len4 host link kept bcasts cnt i = ok (host', link', bcasts', cnt')) :
    Stack.configure_loop1 lm.mem im.mem addrs4 len4 host (unboundedReceive link) kept bcasts cnt i =
        ok (host', unboundedReceive link', bcasts', cnt') ∧
      link'.receive_limit = link.receive_limit := by
  rw [StackEffect.configure_loop1_rounds] at run ⊢
  induction run with
  | done last => exact ⟨.done last, rfl⟩
  | round cidr host1 more read add note scan found call step _ ih =>
    have place := (LinkAddress4.place4_reads rfl rfl cidr.address).trans found
    split at call
    · next asks =>
      obtain ⟨called, same⟩ := unboundedReceive_address4 call
      exact ⟨.round cidr host1 more read add note scan place ((ite_eq_left asks).trans called) step ih.1,
        ih.2.trans same⟩
    · next stays =>
      cases Library.ok_inj call
      exact ⟨.round cidr host1 more read add note scan place (ite_eq_right stays) step ih.1, ih.2⟩

/-- Installing an address that is not one of the first `n` leaves those where they are. -/
private theorem install_behind {link next : lm.State} {address : U32} {n : Nat}
    (rows : link.addresses_len.val ≤ 4) (le : n ≤ link.addresses_len.val) (new : address ∉ (held4 link).take n)
    (run : Link.address4 lm.mem link (.Install address) = ok next) :
    (held4 next).take n = (held4 link).take n := by
  have size : ((held4 link).take n).length = n := by
    rw [List.length_take, List.length_take, show link.addresses.val.length = 4 from link.addresses.property]; omega
  have ahead : ∀ behind, ((held4 link).take n ++ behind).take n = (held4 link).take n := fun behind => by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [(LinkAddress4.install_leaves rows run).1]
  split
  · conv_lhs => rw [← List.take_append_drop n (held4 link), List.erase_append_right _ new, List.append_assoc, ahead]
  · split
    · rfl
    · conv_lhs => rw [← List.take_append_drop n (held4 link), List.append_assoc, ahead]

/-- Link is asked to install the addresses given but the `kept` it has in front, in the order given. -/
theorem configure_loop1_course {im : IpMemory} {addrs4 : Array Cidr4 8#usize} {len4 kept : Usize}
    {host host' : StackHost im} {link link' : lm.State}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize} (now : U64)
    (run : Stack.configure_loop1 lm.mem im.mem addrs4 len4 host link kept bcasts cnt i = ok (host', link', bcasts', cnt')) :
    ∃ steps, ∃ added : List U32, ConfigureLinkCourse now link steps link' ∧
      steps.map Prod.fst = (added.map fun address => .address4 (.Install address)) ∧
      (link.addresses_len.val ≤ 4 → kept.val ≤ link.addresses_len.val →
        added = (installs4 addrs4 len4 i).filter fun address => address ∉ (held4 link).take kept.val) := by
  replace run := StackEffect.configure_loop1_rounds.mp run
  induction run with
  | done last => exact ⟨[], [], .done _, rfl, fun _ _ => by rw [installs4_past last]; rfl⟩
  | @round _ _ link link1 _ _ _ _ _ _ _ place _ named i next cidr _ more read _ _ scan found call step _ ih =>
    obtain ⟨steps, added, course, names, asked⟩ := ih
    obtain ⟨_, answers, reads⟩ := contains_addr4_answers addrs4 i cidr.address
    cases Library.ok_inj (scan.symm.trans answers)
    have after := Library.add_val step
    have front : ∀ rows : link.addresses_len.val ≤ 4, kept.val ≤ link.addresses_len.val →
        (cidr.address ∈ (held4 link).take kept.val ↔ place < kept) := fun rows le => by
      obtain ⟨_, answer⟩ := LinkAddress4.place4_answers link cidr.address rows
      cases Library.ok_inj (found.symm.trans answer.run)
      exact answer.among le
    split at call
    · next asks =>
      have new := installs4_new more read after fun held => Bool.false_ne_true (asks.1.symm.trans (reads.mpr held))
      refine ⟨_, cidr.address :: added, .call (call := .address4 (.Install cidr.address)) call course,
        by rw [List.map_cons, names, List.map_cons], fun rows le => ?_⟩
      have behind : cidr.address ∉ (held4 link).take kept.val := fun member =>
        absurd ((front rows le).mp member) (Nat.not_lt.mpr asks.2)
      have same := install_behind rows le behind call
      have few := (LinkAddress4.install_leaves rows call).2
      have room : kept.val ≤ link1.addresses_len.val := by
        have size := congrArg List.length same
        rw [List.length_take, List.length_take, List.length_take, List.length_take,
          show link.addresses.val.length = 4 from link.addresses.property,
          show link1.addresses.val.length = 4 from link1.addresses.property] at size
        omega
      rw [new, List.filter_cons_of_pos (by simpa using behind), asked few room, same]
    · next stays =>
      cases Library.ok_inj call
      refine ⟨steps, added, course, names, fun rows le => ?_⟩
      rw [asked rows le]
      cases named with
      | true => rw [installs4_named more read after (reads.mp rfl)]
      | false =>
        have member := (front rows le).mpr (Nat.lt_of_not_le fun past => stays ⟨rfl, past⟩)
        rw [installs4_new more read after fun held => Bool.false_ne_true (reads.mpr held),
          List.filter_cons_of_neg (by simpa using member)]

theorem configure_loop2_unbounded {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link : lm.State} {t : _} (run : Stack.configure_loop2 lm.mem addrs6 now len6 link at_ = ok t) :
    (∃ u, Stack.configure_loop2 lm.mem addrs6 now len6 (unboundedReceive link) at_ = ok u ∧
        unpackLoop3 u = unboundedReceive (unpackLoop3 t)) ∧
      (unpackLoop3 t).receive_limit = link.receive_limit := by
  obtain ⟨same, kept⟩ := loop2_row run
  exact ⟨⟨_, same, rfl⟩, kept⟩

theorem configure_loop3_unbounded {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : lm.State} (run : Stack.configure_loop3 lm.mem addrs6 now len6 link j = ok out) :
    Stack.configure_loop3 lm.mem addrs6 now len6 (unboundedReceive link) j = ok (unboundedReceive out) ∧
      out.receive_limit = link.receive_limit := by
  revert run
  refine Stack.configure_loop3.fixpoint_induct lm.mem addrs6 now len6
    (motive := fun f => ∀ (link : lm.State) j (out : lm.State), f link j = ok out →
      Stack.configure_loop3 lm.mem addrs6 now len6 (unboundedReceive link) j = ok (unboundedReceive out) ∧
        out.receive_limit = link.receive_limit)
    (Loop.answers_admissible2 fun (link : lm.State) j (out : lm.State) =>
      Stack.configure_loop3 lm.mem addrs6 now len6 (unboundedReceive link) j = ok (unboundedReceive out) ∧
        out.receive_limit = link.receive_limit)
    ?_ link j out
  intro rec ih link j out h
  dsimp only at h
  rw [Stack.configure_loop3, show (unboundedReceive link).nd = link.nd from rfl]
  by_cases more : j < len6
  · simp only [more, ↓reduceIte] at h ⊢
    obtain ⟨cidr, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨slot, place, h⟩ := Library.bind_ok_inv h
    obtain ⟨after, call, h⟩ := Library.bind_ok_inv h
    obtain ⟨next, step, h⟩ := Library.bind_ok_inv h
    obtain ⟨rest, kept⟩ := ih after next out h
    rw [read, Std.bind_ok, place, Std.bind_ok]
    by_cases missing : slot = link.nd.own_len
    · simp only [missing, ↓reduceIte] at call ⊢
      obtain ⟨called, same⟩ := unboundedReceive_request call
      refine ⟨?_, kept.trans same⟩
      erw [called]
      rw [Std.bind_ok, step, Std.bind_ok]
      exact rest
    · simp only [missing, ↓reduceIte, ok.injEq] at call ⊢
      subst call
      refine ⟨?_, kept⟩
      rw [Std.bind_ok, step, Std.bind_ok]
      exact rest
  · simp only [more, ↓reduceIte, ok.injEq] at h ⊢
    subst h
    exact ⟨rfl, rfl⟩

/-- The withdrawals read the same rows and withdraw the same addresses. -/
theorem ConfigureWithdrawals.unbounded {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link out : lm.State} {gone : List U128}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out) :
    ConfigureWithdrawals addrs6 now len6 (unboundedReceive link) at_ gone (unboundedReceive out) := by
  induction calls with
  | done last => exact .done last
  | kept more read wanted step _ ih => exact .kept more read wanted step ih
  | withdrawn more read unwanted call _ ih => exact .withdrawn more read unwanted (unboundedReceive_request call).1 ih

theorem ConfigureWithdrawals.course {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link out : lm.State} {gone : List U128}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out) :
    ∃ steps, ConfigureLinkCourse now link steps out ∧
      steps.map Prod.fst = gone.map fun address => .request (.Withdraw address) := by
  induction calls with
  | done _ => exact ⟨[], .done _, rfl⟩
  | kept _ _ _ _ _ ih => exact ih
  | @withdrawn link next out at_ own gone _ _ _ call _ ih =>
    obtain ⟨steps, course, names⟩ := ih
    exact ⟨_, .call (call := .request (.Withdraw own.address)) call course, by simp [names]⟩

/-- The installs find the same places and install the same addresses. -/
theorem ConfigureInstalls.unbounded {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : lm.State} {added : List U128}
    (calls : ConfigureInstalls addrs6 now len6 link j added out) :
    ConfigureInstalls addrs6 now len6 (unboundedReceive link) j added (unboundedReceive out) := by
  induction calls with
  | done last => exact .done last
  | held more read place found step _ ih => exact .held more read place found step ih
  | installed more read missing call step _ ih =>
    exact .installed more read missing (unboundedReceive_request call).1 step ih

theorem ConfigureInstalls.course {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : lm.State} {added : List U128}
    (calls : ConfigureInstalls addrs6 now len6 link j added out) :
    ∃ steps, ConfigureLinkCourse now link steps out ∧
      steps.map Prod.fst = added.map fun address => .request (.Install address false none none) := by
  induction calls with
  | done _ => exact ⟨[], .done _, rfl⟩
  | held _ _ _ _ _ _ ih => exact ih
  | @installed link after out j next cidr added _ _ _ call _ _ ih =>
    obtain ⟨steps, course, names⟩ := ih
    exact ⟨_, .call (call := .request (.Install cidr.address false none none)) call course, by simp [names]⟩

#print axioms configure_loop0_unbounded
#print axioms configure_loop0_course
#print axioms configure_loop1_unbounded
#print axioms configure_loop1_course
#print axioms configure_loop2_unbounded
#print axioms configure_loop3_unbounded
#print axioms ConfigureWithdrawals.unbounded
#print axioms ConfigureWithdrawals.course
#print axioms ConfigureInstalls.unbounded
#print axioms ConfigureInstalls.course

end StackGlue.Poll

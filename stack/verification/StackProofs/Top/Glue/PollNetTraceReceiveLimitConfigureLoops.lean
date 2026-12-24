import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureCourse
import StackProofs.Top.Glue.PollConfigureLinkHeld

/-! # The four native loops of one configuration under any receive limit

Each loop, run on the comparison Link, returns the comparison of the Link it returned
on the actual one, and everything else unchanged. Its Link calls form a course: the
withdrawals and installs of IPv4 addresses, and those of IPv6 addresses by the lists
of `ConfigureWithdrawals` and `ConfigureInstalls`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- The IPv4 addresses asked for from place `i`, in their order. -/
def asked4 (addrs4 : Array Cidr4 8#usize) (len4 i : Usize) : List U32 :=
  ((addrs4.val.take len4.val).drop i.val).map Cidr4.address

/-- `configure_loop0` as the tuple it returns. -/
theorem loop0_row {link : StackDriven.LinkState} {kept : Usize} {t : _}
    (run : Stack.configure_loop0 link kept = ok t) :
    Stack.configure_loop0 (unboundedReceive link) kept = ok (ReceiveLimit.limitRow (M := memory.Arrays) core.num.Usize.MAX t) ∧
      (unpackLoop0 t).receive_limit = link.receive_limit := by
  revert run
  refine Stack.configure_loop0.fixpoint_induct kept
    (motive := fun f => ∀ (link : StackDriven.LinkState) t, f link = ok t →
      Stack.configure_loop0 (unboundedReceive link) kept = ok (ReceiveLimit.limitRow (M := memory.Arrays) core.num.Usize.MAX t) ∧
        (unpackLoop0 t).receive_limit = link.receive_limit)
    (Loop.answers_admissible1 fun (link : StackDriven.LinkState) t =>
      Stack.configure_loop0 (unboundedReceive link) kept = ok (ReceiveLimit.limitRow (M := memory.Arrays) core.num.Usize.MAX t) ∧
        (unpackLoop0 t).receive_limit = link.receive_limit)
    ?_ link t
  intro rec ih link t h
  dsimp only at h
  rw [Stack.configure_loop0, show (unboundedReceive link).addresses_len = link.addresses_len from rfl,
    show (unboundedReceive link).addresses = link.addresses from rfl]
  by_cases more : link.addresses_len > kept
  · simp only [more, ↓reduceIte] at h ⊢
    obtain ⟨_, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
    obtain ⟨called, same⟩ := unboundedReceive_address4 call
    obtain ⟨rest, kept⟩ := ih next t h
    refine ⟨?_, kept.trans same⟩
    rw [read, Std.bind_ok]
    erw [called]
    rw [Std.bind_ok]
    exact rest
  · simp only [more, ↓reduceIte, ok.injEq] at h ⊢
    subst h
    exact ⟨rfl, rfl⟩

/-- `configure_loop2` as the tuple it returns. -/
theorem loop2_row {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize} {link : StackDriven.LinkState} {t : _}
    (run : Stack.configure_loop2 addrs6 now len6 link at_ = ok t) :
    Stack.configure_loop2 addrs6 now len6 (unboundedReceive link) at_ = ok (ReceiveLimit.limitRow49 (M := memory.Arrays) core.num.Usize.MAX t) ∧
      (unpackLoop3 t).receive_limit = link.receive_limit := by
  revert run
  refine Stack.configure_loop2.fixpoint_induct addrs6 now len6
    (motive := fun f => ∀ (link : StackDriven.LinkState) (at_ : Usize) t, f link at_ = ok t →
      Stack.configure_loop2 addrs6 now len6 (unboundedReceive link) at_ = ok (ReceiveLimit.limitRow49 (M := memory.Arrays) core.num.Usize.MAX t) ∧
        (unpackLoop3 t).receive_limit = link.receive_limit)
    (Loop.answers_admissible2 fun (link : StackDriven.LinkState) (at_ : Usize) t =>
      Stack.configure_loop2 addrs6 now len6 (unboundedReceive link) at_ = ok (ReceiveLimit.limitRow49 (M := memory.Arrays) core.num.Usize.MAX t) ∧
        (unpackLoop3 t).receive_limit = link.receive_limit)
    ?_ link at_ t
  intro rec ih link at_ t h
  dsimp only at h
  rw [Stack.configure_loop2, show (unboundedReceive link).nd = link.nd from rfl]
  by_cases more : at_ < link.nd.own_len
  · simp only [more, ↓reduceIte] at h ⊢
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

/-- The address read at place `i` is the next one asked for. -/
theorem asked4_next {addrs4 : Array Cidr4 8#usize} {len4 i next : Usize} {cidr : Cidr4} (more : i < len4)
    (read : Array.index_usize addrs4 i = ok cidr) (step : i + 1#usize = ok next) :
    asked4 addrs4 len4 i = cidr.address :: asked4 addrs4 len4 next := by
  have after : next.val = i.val + 1 := by
    obtain ⟨_, stepped, value⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain rfl := Library.ok_inj (step.symm.trans stepped)
    simpa using value
  have here := index_usize_read read
  have at_ : (addrs4.val.take len4.val)[i.val]? = some cidr := by
    rw [List.getElem?_take_of_lt more]; exact here
  obtain ⟨below, same⟩ := List.getElem?_eq_some_iff.mp at_
  unfold asked4
  rw [List.drop_eq_getElem_cons below, List.map_cons, same, after]

theorem configure_loop0_unbounded {link : StackDriven.LinkState} {kept : Usize} {t : _}
    (run : Stack.configure_loop0 link kept = ok t) :
    (∃ u, Stack.configure_loop0 (unboundedReceive link) kept = ok u ∧ unpackLoop0 u = unboundedReceive (unpackLoop0 t)) ∧
      (unpackLoop0 t).receive_limit = link.receive_limit := by
  obtain ⟨same, kept⟩ := loop0_row run
  exact ⟨⟨_, same, rfl⟩, kept⟩

/-- The run of `configure_loop0`, with the addresses it withdrew: at each turn the one Link holds at place
`kept`, until Link holds none there. -/
inductive ConfigureClears4 (kept : Usize) : StackDriven.LinkState → List U32 → StackDriven.LinkState → Prop
  | done {link : StackDriven.LinkState} (last : ¬ link.addresses_len > kept) : ConfigureClears4 kept link [] link
  | withdrawn {link next out : StackDriven.LinkState} {held : U32} {gone : List U32}
      (more : link.addresses_len > kept) (read : Array.index_usize link.addresses kept = ok held)
      (call : Link.address4 StackEffect.Tx.linkMem link (.Withdraw held) = ok next)
      (rest : ConfigureClears4 kept next gone out) : ConfigureClears4 kept link (held :: gone) out

theorem configure_loop0_course {link : StackDriven.LinkState} {kept : Usize} {t : _} (now : U64)
    (run : Stack.configure_loop0 link kept = ok t) :
    ∃ steps, ∃ gone : List U32, ConfigureLinkCourse now link steps (unpackLoop0 t) ∧
      ConfigureClears4 kept link gone (unpackLoop0 t) ∧
      steps.map Prod.fst = gone.map fun address => .address4 (.Withdraw address) := by
  revert run
  refine Stack.configure_loop0.fixpoint_induct kept
    (motive := fun f => ∀ (link : StackDriven.LinkState) t, f link = ok t →
      ∃ steps, ∃ gone : List U32, ConfigureLinkCourse now link steps (unpackLoop0 t) ∧
        ConfigureClears4 kept link gone (unpackLoop0 t) ∧
        steps.map Prod.fst = gone.map fun address => .address4 (.Withdraw address))
    (Loop.answers_admissible1 fun (link : StackDriven.LinkState) t =>
      ∃ steps, ∃ gone : List U32, ConfigureLinkCourse now link steps (unpackLoop0 t) ∧
        ConfigureClears4 kept link gone (unpackLoop0 t) ∧
        steps.map Prod.fst = gone.map fun address => .address4 (.Withdraw address))
    ?_ link t
  intro rec ih link t h
  dsimp only at h
  by_cases more : link.addresses_len > kept
  · simp only [more, ↓reduceIte] at h
    obtain ⟨held, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
    obtain ⟨steps, gone, course, clears, names⟩ := ih next t h
    exact ⟨_, held :: gone, .call (call := .address4 (.Withdraw held)) call course, .withdrawn more read call clears,
      by simp [names]⟩
  · simp only [more, ↓reduceIte, ok.injEq] at h
    subst h
    exact ⟨[], [], .done link, .done more, rfl⟩

theorem configure_loop1_unbounded {R MB : Usize} {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok (host', link', bcasts', cnt')) :
    Stack.configure_loop1 addrs4 len4 host (unboundedReceive link) bcasts cnt i =
        ok (host', unboundedReceive link', bcasts', cnt') ∧
      link'.receive_limit = link.receive_limit := by
  revert run
  refine Stack.configure_loop1.fixpoint_induct addrs4 len4
    (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize), f host link bcasts cnt i = ok r →
      Stack.configure_loop1 addrs4 len4 host (unboundedReceive link) bcasts cnt i =
        ok (r.1, unboundedReceive r.2.1, r.2.2.1, r.2.2.2) ∧ r.2.1.receive_limit = link.receive_limit)
    (Loop.answers_admissible5 fun (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize) =>
      Stack.configure_loop1 addrs4 len4 host (unboundedReceive link) bcasts cnt i =
        ok (r.1, unboundedReceive r.2.1, r.2.2.1, r.2.2.2) ∧ r.2.1.receive_limit = link.receive_limit)
    ?_ host link bcasts cnt i (host', link', bcasts', cnt')
  intro rec ih host link bcasts cnt i r h
  dsimp only at h
  rw [Stack.configure_loop1]
  by_cases more : i < len4
  · simp only [more, ↓reduceIte] at h ⊢
    obtain ⟨_, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, add, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨host1, bcasts1, cnt1, _⟩, took, h⟩ := Library.bind_ok_inv h
    obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, step, h⟩ := Library.bind_ok_inv h
    obtain ⟨called, same⟩ := unboundedReceive_address4 call
    obtain ⟨rest, kept⟩ := ih host1 next bcasts1 cnt1 i1 r h
    refine ⟨?_, kept.trans same⟩
    refine ReceiveLimit.bind_ran read (ReceiveLimit.bind_ran add (ReceiveLimit.bind_ran took
      (ReceiveLimit.bind_ran called (ReceiveLimit.bind_ran step ?_))))
    exact rest
  · simp only [more, ↓reduceIte, ok.injEq] at h ⊢
    subst h
    exact ⟨rfl, rfl⟩

theorem configure_loop1_course {R MB : Usize} {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize} (now : U64)
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok (host', link', bcasts', cnt')) :
    ∃ steps, ConfigureLinkCourse now link steps link' ∧
      steps.map Prod.fst = (asked4 addrs4 len4 i).map fun address => .address4 (.Install address) := by
  revert run
  refine Stack.configure_loop1.fixpoint_induct addrs4 len4
    (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize), f host link bcasts cnt i = ok r →
      ∃ steps, ConfigureLinkCourse now link steps r.2.1 ∧
        steps.map Prod.fst = (asked4 addrs4 len4 i).map fun address => .address4 (.Install address))
    (Loop.answers_admissible5 fun (_ : StackHost R MB) (link : StackDriven.LinkState) _ _ (i : Usize)
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize) =>
      ∃ steps, ConfigureLinkCourse now link steps r.2.1 ∧
        steps.map Prod.fst = (asked4 addrs4 len4 i).map fun address => .address4 (.Install address))
    ?_ host link bcasts cnt i (host', link', bcasts', cnt')
  intro rec ih host link bcasts cnt i r h
  dsimp only at h
  by_cases more : i < len4
  · simp only [more, ↓reduceIte] at h
    obtain ⟨cidr, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨added, host0⟩, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨host1, bcasts1, cnt1, cidr1⟩, took, h⟩ := Library.bind_ok_inv h
    obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, step, h⟩ := Library.bind_ok_inv h
    obtain ⟨steps, course, names⟩ := ih host1 next bcasts1 cnt1 i1 r h
    have same : cidr1 = cidr := by
      split at took
      · obtain ⟨⟨_, _, _⟩, _, took⟩ := Library.bind_ok_inv took
        have out := Library.ok_inj took
        exact (congrArg (fun p => p.2.2.2) out).symm
      · have out := Library.ok_inj took
        exact (congrArg (fun p => p.2.2.2) out).symm
    subst same
    refine ⟨_, .call (call := .address4 (.Install cidr1.address)) call course, ?_⟩
    rw [List.map_cons, names, asked4_next more read step, List.map_cons]
  · simp only [more, ↓reduceIte, ok.injEq] at h
    subst h
    refine ⟨[], .done link, ?_⟩
    have past : len4.val ≤ i.val := Nat.le_of_not_lt more
    have none_ : asked4 addrs4 len4 i = [] := by
      unfold asked4
      rw [List.drop_eq_nil_of_le ((List.length_take_le _ _).trans past)]; rfl
    rw [none_]; rfl

theorem configure_loop2_unbounded {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link : StackDriven.LinkState} {t : _} (run : Stack.configure_loop2 addrs6 now len6 link at_ = ok t) :
    (∃ u, Stack.configure_loop2 addrs6 now len6 (unboundedReceive link) at_ = ok u ∧
        unpackLoop3 u = unboundedReceive (unpackLoop3 t)) ∧
      (unpackLoop3 t).receive_limit = link.receive_limit := by
  obtain ⟨same, kept⟩ := loop2_row run
  exact ⟨⟨_, same, rfl⟩, kept⟩

theorem configure_loop3_unbounded {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : StackDriven.LinkState} (run : Stack.configure_loop3 addrs6 now len6 link j = ok out) :
    Stack.configure_loop3 addrs6 now len6 (unboundedReceive link) j = ok (unboundedReceive out) ∧
      out.receive_limit = link.receive_limit := by
  revert run
  refine Stack.configure_loop3.fixpoint_induct addrs6 now len6
    (motive := fun f => ∀ (link : StackDriven.LinkState) j (out : StackDriven.LinkState), f link j = ok out →
      Stack.configure_loop3 addrs6 now len6 (unboundedReceive link) j = ok (unboundedReceive out) ∧
        out.receive_limit = link.receive_limit)
    (Loop.answers_admissible2 fun (link : StackDriven.LinkState) j (out : StackDriven.LinkState) =>
      Stack.configure_loop3 addrs6 now len6 (unboundedReceive link) j = ok (unboundedReceive out) ∧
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
    {link out : StackDriven.LinkState} {gone : List U128}
    (calls : ConfigureWithdrawals addrs6 now len6 link at_ gone out) :
    ConfigureWithdrawals addrs6 now len6 (unboundedReceive link) at_ gone (unboundedReceive out) := by
  induction calls with
  | done last => exact .done last
  | kept more read wanted step _ ih => exact .kept more read wanted step ih
  | withdrawn more read unwanted call _ ih => exact .withdrawn more read unwanted (unboundedReceive_request call).1 ih

theorem ConfigureWithdrawals.course {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link out : StackDriven.LinkState} {gone : List U128}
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
    {link out : StackDriven.LinkState} {added : List U128}
    (calls : ConfigureInstalls addrs6 now len6 link j added out) :
    ConfigureInstalls addrs6 now len6 (unboundedReceive link) j added (unboundedReceive out) := by
  induction calls with
  | done last => exact .done last
  | held more read place found step _ ih => exact .held more read place found step ih
  | installed more read missing call step _ ih =>
    exact .installed more read missing (unboundedReceive_request call).1 step ih

theorem ConfigureInstalls.course {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link out : StackDriven.LinkState} {added : List U128}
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

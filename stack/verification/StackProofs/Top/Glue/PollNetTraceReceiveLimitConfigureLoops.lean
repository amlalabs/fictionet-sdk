import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureCourse
import StackProofs.Top.Glue.PollConfigureAsked4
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

/-- `configure_loop0` as the tuple it returns. -/
theorem loop0_row {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize}
    {link : StackDriven.LinkState} {t : _}
    (run : Stack.configure_loop0 addrs4 len4 link at_ = ok t) :
    Stack.configure_loop0 addrs4 len4 (unboundedReceive link) at_ = ok (ReceiveLimit.limitRow (M := memory.Arrays) core.num.Usize.MAX t) ∧
      (unpackLoop0 t).receive_limit = link.receive_limit := by
  revert run
  refine Stack.configure_loop0.fixpoint_induct addrs4 len4
    (motive := fun f => ∀ (link : StackDriven.LinkState) at_ t, f link at_ = ok t →
      Stack.configure_loop0 addrs4 len4 (unboundedReceive link) at_ = ok (ReceiveLimit.limitRow (M := memory.Arrays) core.num.Usize.MAX t) ∧
        (unpackLoop0 t).receive_limit = link.receive_limit)
    (Loop.answers_admissible2 fun (link : StackDriven.LinkState) at_ t =>
      Stack.configure_loop0 addrs4 len4 (unboundedReceive link) at_ = ok (ReceiveLimit.limitRow (M := memory.Arrays) core.num.Usize.MAX t) ∧
        (unpackLoop0 t).receive_limit = link.receive_limit)
    ?_ link at_ t
  intro rec ih link at_ t h
  dsimp only at h
  rw [Stack.configure_loop0, show (unboundedReceive link).addresses_len = link.addresses_len from rfl,
    show (unboundedReceive link).addresses = link.addresses from rfl]
  by_cases more : at_ < link.addresses_len
  · simp only [more, ↓reduceIte] at h ⊢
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

theorem configure_loop0_unbounded {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize}
    {link : StackDriven.LinkState} {t : _}
    (run : Stack.configure_loop0 addrs4 len4 link at_ = ok t) :
    (∃ u, Stack.configure_loop0 addrs4 len4 (unboundedReceive link) at_ = ok u ∧ unpackLoop0 u = unboundedReceive (unpackLoop0 t)) ∧
      (unpackLoop0 t).receive_limit = link.receive_limit := by
  obtain ⟨same, kept⟩ := loop0_row run
  exact ⟨⟨_, same, rfl⟩, kept⟩

theorem configure_loop0_course {addrs4 : Array Cidr4 8#usize} {len4 at_ : Usize}
    {link : StackDriven.LinkState} {t : _} (now : U64)
    (run : Stack.configure_loop0 addrs4 len4 link at_ = ok t) :
    ∃ steps, ∃ gone : List U32, ConfigureLinkCourse now link steps (unpackLoop0 t) ∧
      steps.map Prod.fst = (gone.map fun address => .address4 (.Withdraw address)) ∧
      ∀ address ∈ gone, address ∉ asked4 addrs4 len4 0#usize := by
  revert run
  refine Stack.configure_loop0.fixpoint_induct addrs4 len4
    (motive := fun f => ∀ (link : StackDriven.LinkState) at_ t, f link at_ = ok t →
      ∃ steps, ∃ gone : List U32, ConfigureLinkCourse now link steps (unpackLoop0 t) ∧
        steps.map Prod.fst = (gone.map fun address => .address4 (.Withdraw address)) ∧
      ∀ address ∈ gone, address ∉ asked4 addrs4 len4 0#usize)
    (Loop.answers_admissible2 fun (link : StackDriven.LinkState) _ t =>
      ∃ steps, ∃ gone : List U32, ConfigureLinkCourse now link steps (unpackLoop0 t) ∧
        steps.map Prod.fst = (gone.map fun address => .address4 (.Withdraw address)) ∧
      ∀ address ∈ gone, address ∉ asked4 addrs4 len4 0#usize)
    ?_ link at_ t
  intro rec ih link at_ t h
  dsimp only at h
  by_cases more : at_ < link.addresses_len
  · simp only [more, ↓reduceIte] at h
    obtain ⟨held, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨asked, scan, h⟩ := Library.bind_ok_inv h
    cases asked with
    | true =>
      obtain ⟨next, _, h⟩ := Library.bind_ok_inv h
      exact ih link next t h
    | false =>
      obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
      obtain ⟨steps, gone, course, names, out⟩ := ih next at_ t h
      obtain ⟨_, answers, reads⟩ := contains_addr4_answers addrs4 len4 held
      cases Library.ok_inj (scan.symm.trans answers)
      refine ⟨_, held :: gone, .call (call := .address4 (.Withdraw held)) call course, by simp [names], ?_⟩
      rintro address (_ | ⟨_, left⟩)
      · exact fun wanted => Bool.false_ne_true (reads.mpr wanted)
      · exact out address left
  · simp only [more, ↓reduceIte, ok.injEq] at h
    subst h
    exact ⟨[], [], .done link, rfl, by simp⟩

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
    obtain ⟨⟨host1, bcasts1, cnt1, cidr1⟩, took, h⟩ := Library.bind_ok_inv h
    obtain ⟨named, scan, h⟩ := Library.bind_ok_inv h
    obtain ⟨next, call, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, step, h⟩ := Library.bind_ok_inv h
    obtain ⟨called, same⟩ : (if named = true then ok (unboundedReceive link)
        else Link.address4 StackEffect.Tx.linkMem (unboundedReceive link) (.Install cidr1.address)) =
          ok (unboundedReceive next) ∧ next.receive_limit = link.receive_limit := by
      cases named with
      | true => cases Library.ok_inj call; exact ⟨rfl, rfl⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at call ⊢
        exact unboundedReceive_address4 call
    obtain ⟨rest, kept⟩ := ih host1 next bcasts1 cnt1 i1 r h
    refine ⟨?_, kept.trans same⟩
    refine ReceiveLimit.bind_ran read (ReceiveLimit.bind_ran add (ReceiveLimit.bind_ran took
      (ReceiveLimit.bind_ran scan (ReceiveLimit.bind_ran called (ReceiveLimit.bind_ran step ?_)))))
    exact rest
  · simp only [more, ↓reduceIte, ok.injEq] at h ⊢
    subst h
    exact ⟨rfl, rfl⟩

theorem configure_loop1_course {R MB : Usize} {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize} (now : U64)
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok (host', link', bcasts', cnt')) :
    ∃ steps, ConfigureLinkCourse now link steps link' ∧
      steps.map Prod.fst = (installs4 addrs4 len4 i).map fun address => .address4 (.Install address) := by
  revert run
  refine Stack.configure_loop1.fixpoint_induct addrs4 len4
    (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize), f host link bcasts cnt i = ok r →
      ∃ steps, ConfigureLinkCourse now link steps r.2.1 ∧
        steps.map Prod.fst = (installs4 addrs4 len4 i).map fun address => .address4 (.Install address))
    (Loop.answers_admissible5 fun (_ : StackHost R MB) (link : StackDriven.LinkState) _ _ (i : Usize)
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize) =>
      ∃ steps, ConfigureLinkCourse now link steps r.2.1 ∧
        steps.map Prod.fst = (installs4 addrs4 len4 i).map fun address => .address4 (.Install address))
    ?_ host link bcasts cnt i (host', link', bcasts', cnt')
  intro rec ih host link bcasts cnt i r h
  dsimp only at h
  by_cases more : i < len4
  · simp only [more, ↓reduceIte] at h
    obtain ⟨cidr, read, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨added, host0⟩, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨host1, bcasts1, cnt1, cidr1⟩, took, h⟩ := Library.bind_ok_inv h
    obtain ⟨named, scan, h⟩ := Library.bind_ok_inv h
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
    obtain ⟨_, answers, reads⟩ := contains_addr4_answers addrs4 i cidr1.address
    cases Library.ok_inj (scan.symm.trans answers)
    have after := Library.add_val step
    cases named with
    | true =>
      cases Library.ok_inj call
      exact ⟨steps, course, by rw [names, installs4_named more read after (reads.mp rfl)]⟩
    | false =>
      refine ⟨_, .call (call := .address4 (.Install cidr1.address)) call course, ?_⟩
      rw [List.map_cons, names, installs4_new more read after fun held => Bool.false_ne_true (reads.mpr held),
        List.map_cons]
  · simp only [more, ↓reduceIte, ok.injEq] at h
    subst h
    exact ⟨[], .done link, by rw [installs4_past more]; rfl⟩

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

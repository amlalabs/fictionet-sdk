import RfcFormIpHostDraws4Owed
import RfcFormIpHostOwedFirst

/-! # The next hop of the rest of a datagram that has begun to leave

`out` lets a later fragment go by the hop it has, whatever the routes are now (`OwedHop`). `out_followed`: that hop was a first hop
of its path before, so no host may send the rest of a datagram to a neighbor that never was one. No event makes the host owe the
rest of a datagram without its start (`owes_first`), so there is no other case. -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

variable (H : Hosts) (ch : Choices)

/-- In the run `log` the hop of `f` was a first hop of its path at some time. -/
def WasFirst (log : List Ev) (f : StackBoundary.Frame) : Prop :=
  ∃ pre q k, pre <+: log ∧ Rfc.Runs (fun q => State.Initial q ∧ H.Start q) (HostStep H ch) pre q ∧
    (k = frameKey f ∨ k = key4 f.bytes) ∧ FirstHop (H.now q) q.paths k f.nextHop

variable {H ch} {log : List Ev} {q q' : State} {e : Ev}

private theorem WasFirst.grow {f : StackBoundary.Frame} (was : WasFirst H ch log f) : WasFirst H ch (log ++ [e]) f :=
  let ⟨pre, q, k, le, rest⟩ := was
  ⟨pre, q, k, le.trans (List.prefix_append ..), rest⟩

private theorem mem_front_append {a b : List StackBoundary.Frame} {g : StackBoundary.Frame}
    (here : g ∈ (a ++ b).takeWhile laterFragment) :
    g ∈ a.takeWhile laterFragment ∨ g ∈ b.takeWhile laterFragment := by
  rw [List.takeWhile_append] at here
  split at here
  · next all =>
    rcases List.mem_append.mp here with left | right
    · exact .inl (by rwa [(List.takeWhile_prefix _).eq_of_length all])
    · exact .inr right
  · exact .inl here

private theorem front_whole {owe : List StackBoundary.Frame} (first : FirstWhole owe) : owe.takeWhile laterFragment = [] := by
  cases owe with
  | nil => rfl
  | cons f owe => simp [first f rfl]

private theorem front_owe {owe : List StackBoundary.Frame} (is : q'.owed = q.owed ++ owe) (first : FirstWhole owe)
    (inv : ∀ g ∈ q.owed.takeWhile laterFragment, WasFirst H ch log g) :
    ∀ g ∈ q'.owed.takeWhile laterFragment, WasFirst H ch (log ++ [e]) g := fun g here =>
  (mem_front_append (is ▸ here)).elim (fun old => (inv g old).grow) fun new => nomatch front_whole first ▸ new

private theorem front_same (is : q'.owed = q.owed) (inv : ∀ g ∈ q.owed.takeWhile laterFragment, WasFirst H ch log g) :
    ∀ g ∈ q'.owed.takeWhile laterFragment, WasFirst H ch (log ++ [e]) g := fun g here => (inv g (is ▸ here)).grow

/-! ## When messages are taken off -/

private theorem same_way {f : StackBoundary.Frame} {rest : List StackBoundary.Frame} (way : SameWay (f :: rest)) :
    ∀ g ∈ rest.takeWhile laterFragment, frameKey g = frameKey f ∧ g.nextHop = f.nextHop := by
  induction rest generalizing f with
  | nil => simp
  | cons x rest ih =>
    intro g here
    obtain ⟨next, tail⟩ := List.isChain_cons_cons.mp way
    rw [List.takeWhile_cons] at here
    split at here
    · next later =>
      rcases List.mem_cons.mp here with rfl | here
      · exact next later
      · have far := ih tail g here
        have near := next later
        exact ⟨far.1.trans near.1, far.2.trans near.2⟩
    · cases here

private theorem front_tail {f : StackBoundary.Frame} {rest : List StackBoundary.Frame}
    (run : Rfc.Runs (fun q => State.Initial q ∧ H.Start q) (HostStep H ch) log q) (is : q.owed = f :: rest) (way : SameWay q.owed)
    (goes : OwedHop (H.now q) (FirstHop (H.now q) q.paths (frameKey f)) (laterFragment f) f f.nextHop)
    (inv : ∀ g ∈ q.owed.takeWhile laterFragment, WasFirst H ch log g) :
    ∀ g ∈ rest.takeWhile laterFragment, WasFirst H ch (log ++ [e]) g := by
  intro g here
  rw [is] at way inv
  cases later : laterFragment f with
  | true => exact (inv g (by simp [later, here])).grow
  | false =>
    obtain ⟨samePath, sameHop⟩ := same_way way g here
    rw [later] at goes
    exact WasFirst.grow ⟨log, q, frameKey f, List.prefix_refl _, run, .inl samePath.symm, sameHop ▸ goes⟩

/-- A fragment that can't go leaves no rest. -/
private theorem front_gone (owed : List StackBoundary.Frame) : (owed.dropWhile laterFragment).takeWhile laterFragment = [] := by
  induction owed with
  | nil => rfl
  | cons f _ ih => cases later : laterFragment f <;> simp [later, ih]

private theorem front_dropped {nh : List UInt8} {f : StackBoundary.Frame} {rest : List StackBoundary.Frame}
    (way : SameWay (f :: rest))
    (gone : f.nextHop = nh) : (rest.filter fun f => decide (f.nextHop ≠ nh)).takeWhile laterFragment = [] := by
  induction rest generalizing f with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨next, tail⟩ := List.isChain_cons_cons.mp way
    by_cases same : g.nextHop = nh
    · simpa [same] using ih tail same
    · have whole : laterFragment g = false := Bool.eq_false_of_not_eq_true fun later => same ((next later).2.trans gone)
      simp [same, whole]

private theorem front_filter {nh : List UInt8} {owed : List StackBoundary.Frame} (way : SameWay owed) :
    ∀ g ∈ (owed.filter fun f => decide (f.nextHop ≠ nh)).takeWhile laterFragment, g ∈ owed.takeWhile laterFragment := by
  induction owed with
  | nil => simp
  | cons f rest ih =>
    intro g here
    by_cases same : f.nextHop = nh
    · rw [List.filter_cons_of_neg (by simp [same]), front_dropped way same] at here
      cases here
    · cases later : laterFragment f with
      | false => simp [same, later] at here
      | true =>
        simp only [List.filter_cons, same, not_false_eq_true, ne_eq, decide_true, ite_true, List.takeWhile_cons, later,
            List.mem_cons] at here ⊢
        exact here.imp_right (ih (List.IsChain.tail way) g)

/-! ## When the hops are asked for again -/

/-- The hop of `f` is a first hop of its path under these settings. -/
private def Goes (cfg : HostConfig) (st : HostPaths) (f : StackBoundary.Frame) : Prop :=
  ∃ k, (k = frameKey f ∨ k = key4 f.bytes) ∧ FirstHop cfg st k f.nextHop

private theorem Goes.followed {f : StackBoundary.Frame} (goes : Goes (H.now q) q.paths f)
    (run : Rfc.Runs (fun q => State.Initial q ∧ H.Start q) (HostStep H ch) log q) : WasFirst H ch log f :=
  let ⟨k, key, first⟩ := goes
  ⟨log, q, k, List.prefix_refl _, run, key, first⟩

variable {cfg : HostConfig} {st : HostPaths} {o o' : List StackBoundary.Frame}

private theorem frameKey_six {f : StackBoundary.Frame} (packet : 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6) :
    frameKey f = key6 f.bytes := ite_eq_left (decide_eq_true packet)

private theorem kept6 (kept : Revalidated6 cfg st true o o') : ∀ g ∈ o', g ∈ o := by
  induction kept with
  | nil => simp
  | keep4 _ _ ih => grind
  | keep6 _ _ _ same _ ih => cases same.1; exact List.cons_subset_cons _ ih
  | drop6 _ _ _ ih => grind

private theorem kept4 (kept : Revalidated4 cfg st true o o') : ∀ g ∈ o', g ∈ o := by
  induction kept with
  | nil => simp
  | keep6 _ _ ih => grind
  | keep4 _ _ same _ ih => cases same.1; exact List.cons_subset_cons _ ih
  | drop4 _ _ _ ih => grind

private theorem others6 (kept : Revalidated6 cfg st false o o') (way : SameWay o)
    (whole : ∀ f ∈ o.head?, laterFragment f = true → f.nextHop.length ≠ 4) : ∀ g ∈ o'.takeWhile laterFragment, Goes cfg st g := by
  induction kept with
  | nil => simp
  | @keep4 f _ _ v4 _ _ =>
    have : laterFragment f = false := Bool.eq_false_of_not_eq_true fun later => whole f rfl later v4
    simp [this]
  | @keep6 f rest _ hop v6 packet _ first _ ih =>
    intro g here
    have next : ∀ x ∈ rest.head?, laterFragment x = true → x.nextHop.length ≠ 4 := fun x at_ later => by
      cases rest <;> cases at_
      rw [((List.isChain_cons_cons.mp way).1 later).2]; exact v6
    rw [List.takeWhile_cons] at here
    split at here
    · rcases List.mem_cons.mp here with rfl | here
      · exact ⟨_, .inl (frameKey_six (f := { f with nextHop := hop }) packet).symm, first⟩
      · exact ih (List.IsChain.tail way) next g here
    · cases here
  | @drop6 f rest _ v6 _ _ ih =>
    refine ih (List.IsChain.tail way) fun x at_ later => ?_
    cases rest <;> cases at_
    rw [((List.isChain_cons_cons.mp way).1 later).2]; exact v6

private theorem others4 (kept : Revalidated4 cfg st false o o') (way : SameWay o)
    (whole : ∀ f ∈ o.head?, laterFragment f = true → f.nextHop.length = 4) : ∀ g ∈ o'.takeWhile laterFragment, Goes cfg st g := by
  induction kept with
  | nil => simp
  | @keep6 f _ _ v6 _ _ =>
    have : laterFragment f = false := Bool.eq_false_of_not_eq_true fun later => v6 (whole f rfl later)
    simp [this]
  | @keep4 f rest _ hop v4 _ first _ ih =>
    intro g here
    have next : ∀ x ∈ rest.head?, laterFragment x = true → x.nextHop.length = 4 := fun x at_ later => by
      cases rest <;> cases at_
      rw [((List.isChain_cons_cons.mp way).1 later).2]; exact v4
    rw [List.takeWhile_cons] at here
    split at here
    · rcases List.mem_cons.mp here with rfl | here
      · exact ⟨_, .inr rfl, first⟩
      · exact ih (List.IsChain.tail way) next g here
    · cases here
  | @drop4 f rest _ v4 _ _ ih =>
    refine ih (List.IsChain.tail way) fun x at_ later => ?_
    cases rest <;> cases at_
    rw [((List.isChain_cons_cons.mp way).1 later).2]; exact v4

private theorem front_each {check : Bool → List StackBoundary.Frame → List StackBoundary.Frame → Prop}
    (kept : ∀ {o o'}, check true o o' → ∀ g ∈ o', g ∈ o)
    (others : ∀ {o o'}, check false o o' → SameWay o → (∀ f ∈ o.head?, laterFragment f = false) → ∀ g ∈ o'.takeWhile laterFragment,
        Goes cfg st g)
    (each : EachOwed check o o') : ∀ g ∈ o'.takeWhile laterFragment, g ∈ o.takeWhile laterFragment ∨ Goes cfg st g := by
  obtain ⟨way, _, _, front, back, rfl⟩ := each
  intro g here
  rcases mem_front_append here with begun | rest
  · exact .inl (kept front g ((List.takeWhile_prefix _).subset begun))
  · exact .inr (others back (List.IsChain.suffix way (List.dropWhile_suffix _))
      (fun f at_ => by have := List.head?_dropWhile_not laterFragment o; simp_all) g rest)

private theorem rerouted {owed owed' : List StackBoundary.Frame} (moved : Rerouted cfg st owed owed') :
    ∀ g ∈ owed'.takeWhile laterFragment, g ∈ owed.takeWhile laterFragment := by
  obtain ⟨others, rfl, moved⟩ := moved
  intro g here
  rcases mem_front_append here with old | new
  · exact (List.takeWhile_prefix _).subset old
  · have none := front_gone owed
    generalize owed.dropWhile laterFragment = behind at moved none
    cases moved with
    | nil => cases new
    | cons same _ =>
      obtain ⟨bytes, -, -⟩ := same
      simp only [List.takeWhile_cons, laterFragment, frameKey, bytes] at none new
      split at none <;> simp_all

/-- **The rest of a datagram follows by a hop that was a first hop of its path.** -/
theorem front_followed (run : Rfc.Runs (fun q => State.Initial q ∧ H.Start q) (HostStep H ch) log q) :
    ∀ g ∈ q.owed.takeWhile laterFragment, WasFirst H ch log g := by
  induction run with
  | nil start => simp [start.1.2.1]
  | @snoc log q q' e before step ih =>
    have after := before.snoc step
    have settled {o : List StackBoundary.Frame} (each : ∀ g ∈ o.takeWhile laterFragment,
        g ∈ q.owed.takeWhile laterFragment ∨ Goes (H.now q') q'.paths g) : ∀ g ∈ o.takeWhile laterFragment, WasFirst H ch (log ++ [e]) g :=
      fun g here => (each g here).elim (fun old => (ih g old).grow) (·.followed after)
    have six (each : EachOwed (Revalidated6 (H.now q') q'.paths) q.owed q'.owed) := settled
      (front_each kept6 (fun back way whole => others6 back way fun f at_ later => by simp [whole f at_] at later) each)
    cases e with
    | out now f =>
      have is := owed_out H ch _ _ _ _ step
      simp only [HostStep, Step] at step
      obtain ⟨_, _, -, -, -, goes, way, -⟩ := step
      exact front_tail before is way goes ih
    | outUnsent f why =>
      obtain ⟨rest, -, is⟩ := owed_outUnsent H ch _ _ _ _ step
      simp [is, front_gone]
    | outTooBig now f =>
      obtain ⟨rest, -, is⟩ := owed_outTooBig H ch _ _ _ _ step
      simp [is, front_gone]
    | linkUnreachable nh silent =>
      have is := owed_linkUnreachable H ch _ _ _ _ step
      simp only [HostStep, Step] at step
      exact fun g here => (ih g (front_filter step.1 g (is ▸ here))).grow
    | linkMtu l =>
      rcases owed_linkMtu H ch _ _ _ step with ⟨-, is⟩ | ⟨-, each⟩
      · exact fun g here => (ih g (is ▸ here)).grow
      · exact six each
    | linkAddress r =>
      rcases owed_linkAddress H ch _ _ _ step with ⟨-, is⟩ | ⟨-, each⟩
      · exact fun g here => (ih g (is ▸ here)).grow
      · exact six each
    | setGateway4 g learned =>
      exact settled (front_each kept4 (fun back way whole => others4 back way fun f at_ later => by simp [whole f at_] at later)
        (owed_setGateway4 H ch _ _ _ _ step))
    | icmp4 now p link out act owe =>
      have first := owes_first step
      simp only [HostStep, Step] at step
      obtain ⟨-, -, -, _, _, -, moved, rfl⟩ := step
      intro g here
      rcases mem_front_append here with old | new
      · exact (ih g (rerouted moved g old)).grow
      · exact nomatch front_whole first ▸ new
    | completeReasmIcmp4 now k full link out act owe =>
      have first := owes_first step
      simp only [HostStep, Step] at step
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, -, moved, rfl⟩ := step
      intro g here
      rcases mem_front_append here with old | new
      · exact (ih g (rerouted moved g old)).grow
      · exact nomatch front_whole first ▸ new
    | send4 => exact front_same (owed_send4 (h := step)) ih
    | recv4 => exact front_same (owed_recv4 (h := step)) ih
    | recv6 => exact front_same (owed_recv6 (h := step)) ih
    | reject6 => exact front_owe (owed_reject6 (h := step)) (owes_first step) ih
    | icmp6 => exact front_owe (owed_icmp6 (h := step)) (owes_first step) ih
    | handBack4 => exact front_owe (owed_handBack4 (h := step)) (owes_first step) ih
    | handBack6 => exact front_owe (owed_handBack6 (h := step)) (owes_first step) ih
    | send4Unsent => exact front_same (owed_send4Unsent (h := step)) ih
    | send4Refused => exact front_same (owed_send4Refused (h := step)) ih
    | send6 => exact front_same (owed_send6 (h := step)) ih
    | send6Unsent => exact front_same (owed_send6Unsent (h := step)) ih
    | send6Refused => exact front_same (owed_send6Refused (h := step)) ih
    | errorBack => exact front_same (owed_errorBack (h := step)) ih
    | frag4 => exact front_same (owed_frag4 (h := step)) ih
    | discardOverlap4 => exact front_same (owed_discardOverlap4 (h := step)) ih
    | completeReasm4 => exact front_same (owed_completeReasm4 (h := step)) ih
    | dropReasm4 => exact front_same (owed_dropReasm4 (h := step)) ih
    | expireReasm4 => exact front_owe (owed_expireReasm4 (h := step)) (owes_first step) ih
    | frag6 => exact front_same (owed_frag6 (h := step)) ih
    | completeReasm6 => exact front_same (owed_completeReasm6 (h := step)) ih
    | completeReasmIcmp6 => exact front_owe (owed_completeReasmIcmp6 (h := step)) (owes_first step) ih
    | completeReasmFrag6 => exact front_same (owed_completeReasmFrag6 (h := step)) ih
    | completeReasmReject6 => exact front_owe (owed_completeReasmReject6 (h := step)) (owes_first step) ih
    | dropReasm6 => exact front_same (owed_dropReasm6 (h := step)) ih
    | releaseHeld => exact front_same (owed_releaseHeld (h := step)) ih
    | expireReasm6 => exact front_owe (owed_expireReasm6 (h := step)) (owes_first step) ih
    | advice => exact front_same (owed_advice (h := step)) ih
    | linkFailure => exact front_same (owed_linkFailure (h := step)) ih
    | raise => exact front_same (owed_raise (h := step)) ih
    | forget => exact front_same (owed_forget (h := step)) ih
    | maxSizes => exact front_same (owed_maxSizes (h := step)) ih
    | setAcquiring4 => exact front_same (owed_setAcquiring4 (h := step)) ih
    | setLoopback => exact front_same (owed_setLoopback (h := step)) ih
    | setReassemblyTimeout => exact front_same (owed_setReassemblyTimeout (h := step)) ih
    | setAnyIp => exact front_same (owed_setAnyIp (h := step)) ih
    | pathTooBig => exact front_same (owed_pathTooBig (h := step)) ih
    | age => exact front_same (owed_age (h := step)) ih
    | refused => exact front_same (owed_refused (h := step)) ih

/-- **What leaves goes to a first hop of its path**, one of now or, if it is the rest of a datagram that has begun to leave, one of
before. -/
theorem out_followed {now : Nat} {f : StackBoundary.Frame} (run : Rfc.Runs (fun q => State.Initial q ∧ H.Start q) (HostStep H ch)
    log q)
    (step : HostStep H ch q (.out now f) q') :
    FirstHop (H.now q) q.paths (frameKey f) f.nextHop ∨ laterFragment f = true ∧ WasFirst H ch log f := by
  have is := owed_out H ch _ _ _ _ step
  simp only [HostStep, Step] at step
  obtain ⟨_, _, -, -, -, goes, -⟩ := step
  cases later : laterFragment f with
  | true => exact .inr ⟨rfl, front_followed run f (by simp [is, later])⟩
  | false => rw [later] at goes; exact .inl goes

end FictionetSpec.Ip.Host.Whole

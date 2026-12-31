import RfcFormLinkCalls.Routers

/-! # A lookup with no address to send its solicitation from

Hosts that the rules refuse: one that counts a solicitation it could not send, one that puts off a solicitation it
could send, one that gives a neighbor up before three `RetransTimer`s while an address is tested, one that gives it up
with an address assigned, one that ends a lookup without a word to IP, one that remembers a failure cooldown when a
lookup ends without a source, and one that leaves a waiting lookup past three `RetransTimer`s. And as a run: one that
tells IP the neighbor is unreachable after one solicitation on the wire before three `RetransTimer`s pass. -/

namespace Link
namespace Calls
namespace ClassWitnesses

open Machines Link.Nd

variable {c : Config} {q q' : State} {t : Nat} {a : Ip6} {act : Host.Action}

/-- **A host that counts the unsent solicitation is refused.** -/
theorem unsent_counted_refused (counts : q'.nd.sent a = q.nd.sent a + 1) : ¬ Step c q (.nsUnsendable t a act) q' := by
  rintro ⟨-, -, -, -, m, -, rfl⟩
  exact absurd counts (Nat.ne_of_lt (Nat.lt_succ_self _))

/-- **A host that puts off a solicitation it has a unicast address to send from is refused.** -/
theorem put_off_with_address_refused {own : Ip6} (held : q.nd.assignedUnicast own = true) : ¬ Step c q (.nsUnsendable t a act) q' :=
  fun ⟨_, _, _, ⟨unassigned, _⟩, _⟩ => unassigned ⟨own, held⟩

/-- **A host that ends the lookup before three `RetransTimer`s pass while an address is tested is refused.** -/
theorem ended_under_test_refused {own : Ip6} (tested : q.nd.tentative own = true)
    (early : t < q.nd.unsendableBase a + Host.maxMulticastSolicit * q.nd.vars.retransTimer) :
    ¬ Step c q (.nsEnds t a) q' :=
  fun ⟨_, _, _, _, untested, _⟩ => untested.elim (fun h => h ⟨own, tested⟩) (Nat.not_le.mpr early)

/-- **A host that ends the lookup early with a unicast address assigned is refused.** -/
theorem ended_with_address_refused {own : Ip6} (held : q.nd.assignedUnicast own = true) : ¬ Step c q (.nsEnds t a) q' :=
  fun ⟨_, _, _, unassigned, _⟩ => unassigned ⟨own, held⟩

/-- **A host that ends the lookup before its next solicitation is due is refused.** -/
theorem ended_early_refused {last : Nat} (sent : (q.nd.nsTimes a).getLast? = some last)
    (early : t < last + q.nd.vars.retransTimer) : ¬ Step c q (.nsEnds t a) q' :=
  fun ⟨_, _, _, _, _, due, _⟩ => absurd (due last sent) (Nat.not_le.mpr early)

/-- **A host that ends the lookup and tells IP nothing is refused.** -/
theorem ended_untold_refused {en : Host.Entry} (looks : q.nd.cache a = some en) (waits : en.reach = .incomplete)
    (untold : q'.nd.owedUp = q.nd.owedUp) : ¬ Step c q (.nsEnds t a) q' := by
  rintro ⟨-, -, -, -, -, -, m, -, en', found, ⟨-, -, rfl⟩ | ⟨other, -⟩⟩
  · simp [NdState.setEntry] at untold
  · exact other (Option.some.inj (found.symm.trans looks) ▸ waits)

/-- **A host that remembers a failure cooldown when a lookup ends without a source is refused.** -/
theorem ended_remembers_failure_refused (clear : q.nd.failedUntil a = none)
    (remembered : q'.nd.failedUntil a ≠ none) : ¬ Step c q (.nsEnds t a) q' := by
  rintro ⟨-, -, -, -, -, -, m, -, en', -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ <;>
    exact remembered (by simpa [NdState.setEntry] using clear)

/-- **A host that leaves an owed solicitation past three `RetransTimer`s while an address is tested is overdue.** -/
theorem never_ends_under_test_overdue (ipv6 : q.nd.ipv6Disabled = false)
    (owed : (a, act) ∈ q.nd.owedNs)
    (late : max (max (q.nd.unsendableBase a + Host.maxMulticastSolicit * q.nd.vars.retransTimer)
        ((q.nd.nsTimes a).getLast?.getD 0 + q.nd.vars.retransTimer)) q.nd.retransChangedAt +
        c.timerSlack < t)
    (unmoved : ¬ q.nd.Moved t (max (max (q.nd.unsendableBase a + Host.maxMulticastSolicit * q.nd.vars.retransTimer)
        ((q.nd.nsTimes a).getLast?.getD 0 + q.nd.vars.retransTimer)) q.nd.retransChangedAt +
        c.timerSlack) (· = true)) :
    q.nd.Overdue c t :=
  ⟨ipv6, .inr (.inr (.inl ⟨a, act, owed, .inr ⟨late, unmoved⟩⟩))⟩

/-- What a host may be read as doing between two frames of its lookup of `a` before three `RetransTimer`s pass: time
passes, `a`'s timer runs out, a solicitation of `a` cannot go, the lookup tries to end early, or an address test goes on
and ends. -/
inductive BetweenFrames (a : Ip6) (last rt : Nat) : Ev → Prop
  | tick (t : Nat) : BetweenFrames a last rt (.tick t)
  | timer (t : Nat) (ev : Host.Event) (router : Option Ip6) : BetweenFrames a last rt (.nud t a ev router)
  | unsendable (t : Nat) (act : Host.Action) : BetweenFrames a last rt (.nsUnsendable t a act)
  | ends (t : Nat) (early : t < last + Host.maxMulticastSolicit * rt) : BetweenFrames a last rt (.nsEnds t a)
  | testSends (t : Nat) (own : Ip6) (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Eth.Request)
      (w : Bytes) : BetweenFrames a last rt (.dadNs t own opts ip icmp r w)
  | testEnds (t : Nat) (own : Ip6) : BetweenFrames a last rt (.dadEnd t own)

/-- One solicitation of `a` went at `last`, `RetransTimer` is `rt`, the lookup goes on, the interface has an address,
assigned or tested, and IP was not told that `a` is unreachable. -/
structure AskedOnce (a : Ip6) (last rt : Nat) (q : State) : Prop where
  ipv6 : q.nd.ipv6Disabled = false
  looks : ∃ en, q.nd.cache a = some en ∧ en.reach = .incomplete
  once : q.nd.sent a = 1
  sentAt : (q.nd.nsTimes a).getLast? = some last
  retrans : q.nd.vars.retransTimer = rt
  address : ∃ o ∈ q.nd.own, o.anycast = false
  untold : ∀ silent, Up.unreachable a.toList silent ∉ q.nd.owedUp

/-- An interface with a unicast address has one assigned or one tested. -/
theorem assigned_or_tested {n : NdState} (address : ∃ o ∈ n.own, o.anycast = false) :
    (∃ own, n.assignedUnicast own = true) ∨ ∃ own, n.tentative own = true := by
  obtain ⟨o, held, unicast⟩ := address
  cases status : o.status with
  | assigned p => exact .inl ⟨o.address, List.any_eq_true.mpr ⟨o, held, by simp [status, unicast]⟩⟩
  | tentative d =>
    exact .inr ⟨o.address, List.findSome?_isSome_iff.mpr ⟨o, held, by simp [status]⟩⟩

theorem AskedOnce.step {last rt : Nat} {e : Ev} (asked : AskedOnce a last rt q)
    (between : BetweenFrames a last rt e) (step : Step c q e q') :
    AskedOnce a last rt q' := by
  obtain ⟨ipv6, ⟨en, found, waits⟩, once, sentAt, retrans, address, untold⟩ := asked
  cases between with
  | tick => obtain ⟨-, m, -, rfl⟩ := step; exact ⟨ipv6, ⟨en, found, waits⟩, once, sentAt, retrans, address, untold⟩
  | unsendable =>
    obtain ⟨-, -, -, -, m, -, rfl⟩ := step
    exact ⟨ipv6, ⟨en, found, waits⟩, once, sentAt, retrans, address, untold⟩
  | ends t early =>
    obtain ⟨-, -, -, unassigned, untested, -⟩ := step
    have hbase : q.nd.unsendableBase a = last := by
      simp [NdState.unsendableBase, once, sentAt]
    rcases untested with noneTested | past
    · exact ((assigned_or_tested address).elim unassigned noneTested).elim
    · rw [hbase, retrans] at past
      exact absurd past (Nat.not_le.mpr early)
  | testSends =>
    obtain ⟨-, -, -, d, -, -, -, -, -, -, -, m, -, rfl⟩ := step
    obtain ⟨o, held, unicast⟩ := address
    refine ⟨ipv6, ⟨en, found, waits⟩, once, sentAt, retrans, ?_, untold⟩
    refine ⟨_, List.mem_map.mpr ⟨o, held, rfl⟩, ?_⟩
    split
    · cases o.status <;> simpa using unicast
    · exact unicast
  | testEnds =>
    obtain ⟨-, d, -, -, n', m, ⟨own', reports, ⟨disabled, -, rfl, rfl⟩, rfl⟩, -, rfl⟩ := step
    refine ⟨by simp [ipv6, Host.DadVerdict.report], ⟨en, by simp [ipv6, Host.DadVerdict.report, found], waits⟩,
      once, sentAt, retrans, by
        obtain ⟨o, held, unicast⟩ := address
        simp only [ipv6, Host.DadVerdict.report, List.any_cons, List.any_nil, Bool.or_false,
          Option.toList_some, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, List.mem_map.mpr ⟨o, held, rfl⟩, ?_⟩
        split <;> exact unicast, ?_⟩
    simp only [pushOwedUp]
    split
    · exact untold
    · simp [untold, Host.DadVerdict.report]
  | timer t ev router =>
    obtain ⟨-, which, -, m, -, -, rfl⟩ := step
    obtain ⟨acts, result, quiet⟩ : ∃ acts, Host.nudStep (q.nd.cache a) ev = (some en, acts) ∧
        .addressUnreachable ∉ acts := by
      rcases which with rfl | rfl | ⟨rfl, -⟩ <;>
        simp [Host.nudStep, found, waits, once, Host.maxMulticastSolicit]
    have stays : q.nd.passesRouter c.resolutionOwedUp a ev = false := by simp [NdState.passesRouter, result, quiet]
    have after : q.nd.afterNud c t a ev router = q.nd.applyNud c.resolutionOwedUp t a ev := by
      simp [NdState.afterNud, NdState.passedNud, stays]
    rw [after]
    simp only [NdState.applyNud, result, quiet, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.contains_eq_mem]
    split <;> exact ⟨ipv6, ⟨en, by simp [NdState.act, NdState.setEntry], waits⟩,
      by simpa [NdState.act, NdState.setEntry, found] using once,
      by simpa [NdState.act, NdState.setEntry] using sentAt,
      by simpa [NdState.act, NdState.setEntry] using retrans, address,
      by simpa [NdState.act, NdState.setEntry, quiet] using untold⟩

/-- **A host that sent one solicitation and then tells IP that the neighbor is unreachable before three
`RetransTimer`s pass is refused**, with an address assigned or tested, whatever it did between the solicitation and the
word to IP. -/
theorem one_solicitation_refused {last rt : Nat} {es : List Ev} {router : Option Ip6} {silent : Bool}
    (asked : AskedOnce a last rt q) (between : ∀ e ∈ es, BetweenFrames a last rt e) :
    ¬ Rfc.Runs (fun start => start = q) (Step c) (es ++ [.up (.unreachable a.toList silent) router]) q' := by
  intro run
  have kept : ∀ {es : List Ev} {q₁ : State}, (∀ e ∈ es, BetweenFrames a last rt e) →
      Rfc.Runs (fun start => start = q) (Step c) es q₁ → AskedOnce a last rt q₁ := by
    intro es q₁ between run
    induction run with
    | nil start => exact start ▸ asked
    | snoc _ step ih =>
      exact (ih fun e held => between e (List.mem_append_left _ held)).step
        (between _ (List.mem_append_right _ (List.mem_singleton_self _))) step
  generalize whole : es ++ [_] = log at run
  cases run with
  | nil => simp at whole
  | snoc run step =>
    obtain ⟨rfl, lastEq⟩ := List.append_inj' whole rfl
    obtain rfl := List.cons.inj lastEq |>.1
    obtain ⟨pre, post, told, -⟩ := step
    exact (kept between run).untold _ (told ▸ List.mem_append_right _ List.mem_cons_self)

end ClassWitnesses
end Calls
end Link

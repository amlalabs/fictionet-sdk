import RfcFormLinkCalls

/-! # Which solicitations a Neighbor Cache step owes

`nudStep` owes a solicitation only when it moves the entry or on a retransmit
timeout, and only with the entry state that sends it: a multicast one for an
INCOMPLETE entry, a unicast one for a PROBE entry. `naUpdate` owes none. -/

open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- A step of the Neighbor Cache owes a solicitation only when it moves the
entry or is a retransmit timeout. -/
theorem nudStep_ns {e : Option Entry} {ev : Event}
    (h : ∃ x ∈ (nudStep e ev).2, (x == .multicastNs || x == .unicastNs) = true) :
    e.map (·.reach) ≠ (nudStep e ev).1.map (·.reach) ∨ ∃ k, ev = .retransTimeout k := by
  obtain ⟨x, hx, hns⟩ := h
  rcases e with _ | ⟨r, l, ir⟩ <;> cases ev <;> (try cases r) <;> simp_all [nudStep]

theorem naUpdate_no_ns (router solicited override : Bool) (tl : Option Mac) (e : Option Entry) :
    ¬ ∃ x ∈ (naUpdate router solicited override tl e).2,
      (x == .multicastNs || x == .unicastNs) = true := by
  rintro ⟨x, hx, hns⟩
  have hx' : x = .removeRouter ∨ x = .sendQueued := by
    rcases e with _ | en
    · simp [naUpdate] at hx
    · simp only [naUpdate] at hx
      repeat' split at hx
      all_goals simp_all
  rcases hx' with rfl | rfl <;> simp at hns


/-- The solicitations a result owes match the entry it leaves. -/
def NudKind (r : Option Entry × List Action) : Prop :=
  ∀ x ∈ r.2, (x == .multicastNs || x == .unicastNs) = true →
    (x = .multicastNs ∧ r.1.any (·.reach == .incomplete) = true) ∨
    (x = .unicastNs ∧ r.1.any (·.reach == .probe) = true)

theorem nudStep_kind (e : Option Entry) (ev : Event) : NudKind (nudStep e ev) := by
  intro x hx hns
  rcases e with _ | ⟨r, l, ir⟩ <;> cases ev <;> (try cases r) <;> simp_all [nudStep] <;>
    (repeat' split at hx) <;> simp_all

theorem naUpdate_kind (router solicited override : Bool) (tl : Option Mac) (e : Option Entry) :
    NudKind (naUpdate router solicited override tl e) :=
  fun x hx hns => absurd ⟨x, hx, hns⟩ (naUpdate_no_ns router solicited override tl e)

/-- A retransmit timeout that leaves an INCOMPLETE or PROBE entry owes its solicitation. -/
theorem nudStep_retrans_owes (e : Option Entry) (k : Nat) (en : Entry)
    (h1 : (nudStep e (.retransTimeout k)).1 = some en)
    (h2 : en.reach = .incomplete ∨ en.reach = .probe) :
    (en.reach = .incomplete ∧ .multicastNs ∈ (nudStep e (.retransTimeout k)).2) ∨
    (en.reach = .probe ∧ .unicastNs ∈ (nudStep e (.retransTimeout k)).2) := by
  rcases e with _ | ⟨r, l, ir⟩
  · simp [nudStep] at h1
  · cases r <;> simp only [nudStep] at h1 ⊢ <;> (try split at h1) <;>
      simp only [Option.some.injEq, reduceCtorEq] at h1 <;> (try subst h1) <;> simp_all

/-- A retransmit timeout that owes a solicitation kept an INCOMPLETE or PROBE entry. -/
theorem nudStep_retrans_ns_entry {e : Option Entry} {k : Nat}
    (h : ∃ x ∈ (nudStep e (.retransTimeout k)).2, (x == .multicastNs || x == .unicastNs) = true) :
    ∃ en, e = some en ∧ (en.reach = .incomplete ∨ en.reach = .probe) ∧
      (nudStep e (.retransTimeout k)).1 = some en := by
  obtain ⟨x, hx, hns⟩ := h
  rcases e with _ | ⟨r, l, ir⟩
  · simp [nudStep] at hx
  · cases r <;> simp only [nudStep] at hx ⊢ <;> (try split at hx) <;> simp_all

end LinkLayerProgress

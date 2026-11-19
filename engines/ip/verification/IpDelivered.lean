import IpEngineSpec

/-! # How the outstanding deliveries change

The spec keeps every delivery it hands up (`Machine.delivered`) until the
transport releases it or reports a missing listener (RFC 1122 3.4, RFC 4443
3.1). This file proves that this is the only way one leaves: every admitted
step either keeps the list and appends to it, or forgets exactly one entry,
and then the message is a `releaseDelivery` of that entry or the Port
Unreachable for it (`admitted_delivered`). It imports only the spec. -/

namespace IpSpec

/-- A step that keeps every outstanding delivery, in order, and may add more
after them. -/
def Appends (s s' : Machine) : Prop := s.delivered <+: s'.delivered

theorem appends_same {s s' : Machine} (h : s'.delivered = s.delivered) : Appends s s' :=
  ⟨[], by rw [h, List.append_nil]⟩

theorem appends_trans {s s1 s2 : Machine} (a : Appends s s1) (b : Appends s1 s2) : Appends s s2 :=
  List.IsPrefix.trans a b

@[simp] theorem report_delivered (s : Machine) (a : Bool) (r : Report) :
    (s.report a r).delivered = s.delivered := by
  unfold Machine.report
  split <;> rfl

@[simp] theorem drop_delivered (s : Machine) (r : Reason) (p : List UInt8) :
    (s.drop r p).delivered = s.delivered := rfl

@[simp] theorem emit_delivered (s : Machine) (o : Output) : (s.emit o).delivered = s.delivered := rfl

@[simp] theorem put_delivered (s : Machine) (k : Key) (r : Option Reassembly) :
    (s.put k r).delivered = s.delivered := by
  unfold Machine.put
  rfl

@[simp] theorem apply_delivered (e : IcmpEffect) (s : Machine) :
    (e.apply s).delivered = s.delivered := rfl

@[simp] theorem deliver_delivered (s : Machine) (d : Delivery) :
    (s.deliver d).delivered = s.delivered ++ [d] := rfl

/-- Keeps the deliveries, or appends the one a dispatch hands up. -/
macro "appends" : tactic => `(tactic| first
  | (apply appends_same; simp; done)
  | exact ⟨[_], rfl⟩)

theorem dispatch4_appends {cfg h payload fr rp inv} {s s' : Machine}
    (d : Dispatch4 cfg h payload fr rp inv s s') : Appends s s' := by
  cases d <;> appends

theorem dispatch6_appends {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : Dispatch6 cfg p limit protocol position fragmented linkGroup s s') : Appends s s' := by
  cases d <;> appends

theorem receive4_appends {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') : Appends s s' := by
  cases h with
  | whole s1 _ _ _ _ _ _ _ flush dispatch =>
    rcases flush with e | ⟨_, e⟩ <;> subst e
    · exact dispatch4_appends dispatch
    · exact appends_trans (appends_same (by simp)) (dispatch4_appends dispatch)
  | finish =>
    rename_i dispatch
    exact appends_trans (appends_same (by simp)) (dispatch4_appends dispatch)
  | _ => appends

theorem receive6_appends {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fragmented s') : Appends s s' := by
  induction h with
  | upper => rename_i dispatch; exact dispatch6_appends dispatch
  | atomic => rename_i ih; exact ih
  | finish => rename_i ih; exact appends_trans (appends_same (by simp)) ih
  | _ => appends

/-- An ICMP drain keeps the deliveries as they are. -/
theorem icmpDrain_delivered {cfg : Config} {s s' : Machine} (h : IcmpDrain cfg s s') :
    s'.delivered = s.delivered := by
  induction h with
  | done => rfl
  | control _ _ _ _ _ _ _ _ ih => rw [ih]; rfl
  | error _ _ _ _ _ _ _ _ ih => rw [ih]; rfl

/-- A step forgets the outstanding delivery `x` at position `j`, and nothing
else: the message is the transport's release of `x`, or its Port Unreachable
report for the packet `x` was delivered from (the report goes out through the
ICMP drain, which keeps the deliveries). -/
def ForgetsDelivery (cfg : Config) (s : Machine) (message : Message) (s' : Machine) (j : Nat)
    (x : Delivery) : Prop :=
  s.delivered[j]? = some x ∧ s'.delivered = s.delivered.eraseIdx j ∧
    ((message = .releaseDelivery x ∧ s' = s.forgetDelivery j) ∨
     (∃ p b, message = .portUnreachable4 p b ∧ (WellFormed4 p ∧ Addressed4 cfg p b) ∧
        x.ipv6 = false ∧ x.invoking = datagram4 p ∧
        IcmpDrain cfg ((s.forgetDelivery j).report x.reportable ⟨false, 3, 3, 0, x.invoking⟩) s') ∨
     (∃ p lm, message = .portUnreachable6 p lm ∧ (WellFormed6 p ∧ Addressed6 cfg p) ∧
        x.ipv6 = true ∧ x.invoking = p.take (40 + payloadLength6 p) ∧
        IcmpDrain cfg ((s.forgetDelivery j).report x.reportable ⟨true, 1, 4, 0, x.invoking⟩) s'))

/-- Every transition keeps the outstanding deliveries and may append, or
forgets exactly one of them on a release or a Port Unreachable. -/
theorem transition_delivered {cfg : Config} {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') :
    Appends s s' ∨ ∃ j x, ForgetsDelivery cfg s m s' j x := by
  cases h with
  | packet4 _ _ _ _ receive handled =>
    exact .inl (appends_trans (receive4_appends receive) (appends_same (icmpDrain_delivered handled)))
  | packet6 _ _ _ _ _ _ receive handled =>
    exact .inl (appends_trans (receive6_appends receive) (appends_same (icmpDrain_delivered handled)))
  | tick _ _ _ handled =>
    exact .inl (appends_same (by rw [icmpDrain_delivered handled]; rfl))
  | portUnreachable4 _ p b d i valid context handled =>
    refine .inr ⟨i, d, context.1, ?_, .inr (.inl ⟨p, b, rfl, valid, context.2.1, context.2.2, handled⟩)⟩
    rw [icmpDrain_delivered handled]
    simp [Machine.forgetDelivery]
  | portUnreachable6 _ p lm d i valid context handled =>
    refine .inr ⟨i, d, context.1, ?_, .inr (.inr ⟨p, lm, rfl, valid, context.2.1, context.2.2, handled⟩)⟩
    rw [icmpDrain_delivered handled]
    simp [Machine.forgetDelivery]
  | releaseDelivery d i context =>
    exact .inr ⟨i, d, context, rfl, .inl ⟨rfl, rfl⟩⟩
  | _ => exact .inl (appends_same rfl)

/-- `transition_delivered` for an admitted step: a congestion drop keeps the
state. -/
theorem admitted_delivered {cfg : Config} {s s' : Machine} {m : Message}
    (h : Admitted cfg s m s') :
    Appends s s' ∨ ∃ j x, ForgetsDelivery cfg s m s' j x := by
  cases h with
  | accept action _ => exact transition_delivered action
  | congested => exact .inl (appends_same rfl)

/-- Erasing two positions of a list gives the same list only when the two
entries are equal. -/
theorem eraseIdx_same {α : Type} : ∀ (l : List α) (j k : Nat), j < l.length → k < l.length →
    l.eraseIdx j = l.eraseIdx k → l[j]? = l[k]?
  | [], _, _, hj, _, _ => absurd hj (by simp)
  | _ :: _, 0, 0, _, _, _ => rfl
  | a :: b :: t, 0, k + 1, _, hk, e => by
    simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ] at e
    have hb : b = a := (List.cons.inj e).1
    have rest := (List.cons.inj e).2
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    cases k with
    | zero => simp [hb]
    | succ k =>
      have := eraseIdx_same (b :: t) 0 (k + 1) (by simp) (by simp at hk ⊢; omega)
        (by simpa using rest)
      simpa [hb] using this
  | [_], 0, k + 1, _, hk, _ => absurd hk (by simp)
  | a :: b :: t, j + 1, 0, hj, _, e => by
    have := eraseIdx_same (a :: b :: t) 0 (j + 1) (by simp) hj e.symm
    exact this.symm
  | [_], j + 1, 0, hj, _, _ => absurd hj (by simp)
  | a :: t, j + 1, k + 1, hj, hk, e => by
    simp only [List.eraseIdx_cons_succ] at e
    simp only [List.getElem?_cons_succ]
    exact eraseIdx_same t j k (by simp at hj; omega) (by simp at hk; omega) (List.cons.inj e).2

/-- An admitted step after which the outstanding deliveries are the old ones
with position `k` erased forgets an entry equal to the one at `k`: the
message is the release of that delivery or its Port Unreachable. -/
theorem admitted_erases {cfg : Config} {s s' : Machine} {m : Message} {k : Nat}
    (h : Admitted cfg s m s') (hk : k < s.delivered.length)
    (erased : s'.delivered = s.delivered.eraseIdx k) :
    ∃ j x, s.delivered[k]? = some x ∧ ForgetsDelivery cfg s m s' j x := by
  rcases admitted_delivered h with ⟨ys, e⟩ | ⟨j, x, f⟩
  · have := congrArg List.length e
    rw [erased, List.length_append, List.length_eraseIdx_of_lt hk] at this
    omega
  · refine ⟨j, x, ?_, f⟩
    have hj : j < s.delivered.length := by
      have := f.1
      rw [List.getElem?_eq_some_iff] at this
      exact this.1
    rw [← f.1]
    exact (eraseIdx_same _ j k hj hk (f.2.1.symm.trans erased)).symm

end IpSpec

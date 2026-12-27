import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.Id4.SentAligned

/-! # The Identifications drawn are those of the datagrams sent

A host whose owed IPv4 messages are all atomic draws an Identification from a
counter only for a datagram it sends as it draws: in every state of a run the
non-atomic datagrams of its record of draws (`Draws4.drawn`) are those it sent
(`State.sent4`), in the same order (`DrawnSent`, `drawnSent_step`). -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- Every IPv4 message `q` owes is atomic, so it draws from no counter. -/
def OwedAtomic (ch : Choices) (q : State) : Prop :=
  ∀ f ∈ q.owed, ∀ d, owedDatagram4 ch f = some d → Ipv4Atomic d

/-- `d` draws its Identification from a counter: it is not atomic. -/
def drawsId (d : Ipv4Datagram) : Bool :=
  !(d.header.df && !d.header.mf && d.header.fragmentOffset.toNat == 0)

theorem drawsId_atomic {d : Ipv4Datagram} (h : Ipv4Atomic d) : drawsId d = false := by
  obtain ⟨df, mf, off⟩ := h
  simp [drawsId, df, mf, off]

/-- The non-atomic datagrams drawn are those sent, in the same order. -/
def DrawnSent (drawn : List Ipv4Datagram) (sent : List (Nat × Nat × Ipv4Datagram)) : Prop :=
  drawn.filter drawsId = (sent.map (·.2.2)).filter drawsId

theorem filter_drawsId_atomic {xs new : List Ipv4Datagram} (h : ∀ d ∈ new, Ipv4Atomic d) :
    (xs ++ new).filter drawsId = xs.filter drawsId := by
  have none : new.filter drawsId = [] :=
    List.filter_eq_nil_iff.2 fun d m => by simp [drawsId_atomic (h d m)]
  rw [List.filter_append, none, List.append_nil]

/-- The last draw of a counter is the same in the draws and in the datagrams sent. -/
theorem DrawnSent.lastDraw {counter : BitVec 32 → BitVec 32 → Nat → Nat} {b : Nat}
    {drawn : List Ipv4Datagram} {sent : List (Nat × Nat × Ipv4Datagram)} (h : DrawnSent drawn sent) :
    lastDraw4 counter b drawn = lastDraw4 counter b (sent.map (·.2.2)) := by
  have split : ∀ ds : List Ipv4Datagram, lastDraw4 counter b ds =
      ((ds.filter drawsId).filter fun d => ipv4IdCounterOf counter d == b).getLast? := by
    intro ds
    rw [List.filter_filter]
    simp only [lastDraw4, drawsId, Bool.and_comm]
  rw [split, split, h]

theorem owe_waiting_prefix (ch : Choices) :
    ∀ (fs : List StackBoundary.Frame) (a : Draws4), a.waiting <+: (a.owe ch fs).waiting
  | [], a => List.prefix_refl _
  | f :: fs, a => by
      have one : a.waiting <+: (a.oweOne ch f).waiting := by
        unfold Draws4.oweOne
        split <;> exact List.prefix_append _ _
      exact one.trans (owe_waiting_prefix ch fs (a.oweOne ch f))

/-- A message that becomes owed and draws waits at the place of its draw. -/
theorem owe_waits (ch : Choices) :
    ∀ (fs : List StackBoundary.Frame) (a : Draws4) (p : Nat), a.drawn.length ≤ p →
      p < (a.owe ch fs).drawn.length → some p ∈ (a.owe ch fs).waiting
  | [], a, p, lo, hi => absurd hi (Nat.not_lt.2 lo)
  | f :: fs, a, p, lo, hi => by
      by_cases later : (a.oweOne ch f).drawn.length ≤ p
      · exact owe_waits ch fs (a.oweOne ch f) p later hi
      · refine (owe_waiting_prefix ch fs (a.oweOne ch f)).subset ?_
        unfold Draws4.oweOne at later ⊢
        split at later
        · simp only [List.length_append, List.length_singleton] at later
          obtain rfl : p = a.drawn.length := by omega
          simp
        · exact absurd lo later

/-- What a place waiting in the record is the draw of: an owed message. -/
theorem places4_waiting {ch : Choices} {drawn : List Ipv4Datagram} {o : List StackBoundary.Frame}
    {w : List (Option Nat)} (inv : List.Forall₂ (Placed4 ch drawn) o w) {p : Nat} (m : some p ∈ w) :
    ∃ f ∈ o, ∃ d, owedDatagram4 ch f = some d ∧ drawn[p]? = some d := by
  induction inv with
  | nil => simp at m
  | @cons f x fs ws r _ ih =>
      rcases List.mem_cons.1 m with rfl | m
      · unfold Placed4 at r
        cases hd : owedDatagram4 ch f with
        | none => simp [hd] at r
        | some d =>
            simp only [hd, Option.some.injEq, exists_eq_left'] at r
            exact ⟨f, List.mem_cons_self, d, hd, r⟩
      · obtain ⟨g, mg, d, hd, hp⟩ := ih m
        exact ⟨g, List.mem_cons_of_mem _ mg, d, hd, hp⟩

/-- Messages that became owed, all atomic, draw from no counter. -/
theorem owe_filter {ch : Choices} {a : Draws4} {q' : State} {fs : List StackBoundary.Frame}
    (places : List.Forall₂ (Placed4 ch (a.owe ch fs).drawn) q'.owed (a.owe ch fs).waiting)
    (owed : OwedAtomic ch q') : (a.owe ch fs).drawn.filter drawsId = a.drawn.filter drawsId := by
  obtain ⟨new, eq⟩ := (draws4_owe_prefix ch a fs).1
  rw [← eq]
  refine filter_drawsId_atomic fun d m => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
  have il := (List.getElem?_eq_some_iff.1 hi).1
  have at' : (a.owe ch fs).drawn[a.drawn.length + i]? = some d := by
    rw [← eq, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hi
  obtain ⟨f, mf, d', hd, hp⟩ := places4_waiting places
    (owe_waits ch fs a (a.drawn.length + i) (Nat.le_add_right _ _) (List.getElem?_eq_some_iff.1 at').1)
  rw [at', Option.some.injEq] at hp
  subst hp
  exact owed f mf d hd

theorem draws4_send_drawn : ∀ (added : List (Nat × Nat × Ipv4Datagram)) (a : Draws4),
    (a.send added).drawn = a.drawn ++ added.map (·.2.2)
  | [], a => by simp [Draws4.send]
  | x :: added, a => by
      have ih := draws4_send_drawn added
        { a with drawn := a.drawn ++ [x.2.2], sent := a.sent ++ [(x.1, x.2.1, a.drawn.length)] }
      unfold Draws4.send at ih ⊢
      rw [List.foldl_cons, ih]
      simp

theorem draws4_out_drawn (added : List (Nat × Nat × Ipv4Datagram)) (a : Draws4) :
    (a.out added).drawn = a.drawn := by
  unfold Draws4.out
  split <;> rfl

/-- What a step does to the record: it draws for the datagrams sent, lets an
owed message leave, draws for the messages that became owed, or draws nothing. -/
theorem draws4_next_kinds (H : Hosts) (ch : Choices) (q : State) (e : Ev) (q' : State) (a : Draws4) :
    a.next H ch q e q' = a.send (q'.sent4.drop q.sent4.length) ∨
      (∃ now f, e = .out now f ∧ a.next H ch q e q' = a.out (q'.sent4.drop q.sent4.length)) ∨
      (∃ fs, a.next H ch q e q' = a.owe ch fs) ∨
      ((a.next H ch q e q').drawn = a.drawn ∧ (a.next H ch q e q').sent = a.sent) := by
  unfold Draws4.next
  split
  · exact .inl rfl
  · exact .inr (.inl ⟨_, _, rfl, rfl⟩)
  all_goals first
    | exact .inr (.inr (.inr ⟨rfl, rfl⟩))
    | exact .inr (.inr (.inl ⟨_, rfl⟩))
    | (split <;> exact .inr (.inr (.inr ⟨rfl, rfl⟩)))

/-- A step keeps the non-atomic datagrams drawn those sent, when every IPv4
message owed before and after it is atomic. -/
theorem drawnSent_step {H : Hosts} {ch : Choices} {q q' : State} {e : Ev} {a : Draws4}
    (step : HostStepAnyIds4 H ch q e q') (h : DrawnSent a.drawn q.sent4)
    (al : SentAligned a.drawn a.sent q.sent4) (places : Places4 ch q a)
    (al' : SentAligned (a.next H ch q e q').drawn (a.next H ch q e q').sent q'.sent4)
    (places' : Places4 ch q' (a.next H ch q e q'))
    (owed : OwedAtomic ch q) (owed' : OwedAtomic ch q') :
    DrawnSent (a.next H ch q e q').drawn q'.sent4 := by
  obtain ⟨q₁, s, rfl⟩ := step
  have keep : (a.next H ch q e { q₁ with sent4 := q.sent4 ++ q₁.sent4 }).sent = a.sent →
      q₁.sent4 = [] := by
    intro same
    have l := al'.length
    rw [same, al.length] at l
    simpa using l
  have added : (q.sent4 ++ q₁.sent4).drop q.sent4.length = q₁.sent4 := List.drop_left
  unfold DrawnSent at h ⊢
  unfold Places4 at places'
  rcases draws4_next_kinds H ch q e { q₁ with sent4 := q.sent4 ++ q₁.sent4 } a with
    eq | ⟨now, f, rfl, eq⟩ | ⟨fs, eq⟩ | ⟨drawn, sent⟩
  · rw [eq, draws4_send_drawn, added, List.filter_append, List.map_append, List.filter_append, h]
  · rw [eq, draws4_out_drawn, h, List.map_append]
    by_cases left : q₁.sent4 = []
    · simp [left]
    · obtain ⟨p, d, -, -, hf, hs⟩ := out_placed places s left
      refine (filter_drawsId_atomic fun x m => ?_).symm
      rw [hs] at m
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at m
      subst m
      have mem : f ∈ q.owed := by
        have r := s
        simp only [HostStep, Step] at r
        obtain ⟨rest, _, ho, -⟩ := r
        have ho' : q.owed = f :: rest := ho
        rw [ho']
        exact List.mem_cons_self
      exact owed f mem x hf
  · rw [eq] at places' keep ⊢
    rw [keep (draws4_owe_sent ch _ a), List.append_nil, ← h]
    exact owe_filter places' owed'
  · rw [drawn, keep sent, List.append_nil, h]

/-- An event after which each IPv4 message owed before it is still owed, with
the same octets (`outTooBig` drops an IPv6 one). The others let one leave, or
drop or reroute some. -/
def Ev.KeepsOwed4 : Ev → Prop
  | .out _ _ | .outUnsent _ _ | .linkUnreachable _ _ | .linkMtu _ | .linkAddress _
  | .setGateway4 _ _ => False
  | _ => True

/-- An event that takes nothing from below or above and gives nothing below
keeps every IPv4 message owed. -/
theorem keepsOwed4_of_silent {H : Hosts} {ch : Choices} {e : Ev} (below : (wholeAnyIds4 H ch).below e = [])
    (above : (wholeAnyIds4 H ch).above e = []) (down : (wholeAnyIds4 H ch).down e = []) : e.KeepsOwed4 := by
  cases e with
  | out now f => exact absurd down (List.cons_ne_nil _ _)
  | outUnsent f why => exact absurd down (List.cons_ne_nil _ _)
  | linkUnreachable nextHop silent => exact absurd below (List.cons_ne_nil _ _)
  | linkMtu l => exact absurd below (List.cons_ne_nil _ _)
  | linkAddress r => exact absurd below (List.cons_ne_nil _ _)
  | setGateway4 g learned => exact absurd above (List.cons_ne_nil _ _)
  | _ => trivial

theorem draws4_next_waiting {H : Hosts} {ch : Choices} {q q' : State} {e : Ev} (a : Draws4)
    (keeps : e.KeepsOwed4) (big : ∀ now f, e ≠ .outTooBig now f) : a.waiting <+: (a.next H ch q e q').waiting := by
  unfold Draws4.next
  split
  case h_1 => rw [draws4_send_waiting]
  all_goals first
    | exact False.elim keeps
    | exact absurd rfl (big _ _)
    | exact owe_waiting_prefix ch _ a

/-- When every IPv4 message owed after such an event is atomic, so was every
one owed before it. -/
theorem owedAtomic_before {H : Hosts} {ch : Choices} {q q' : State} {e : Ev}
    (step : HostStepAnyIds4 H ch q e q') (keeps : e.KeepsOwed4) (owed : OwedAtomic ch q') :
    OwedAtomic ch q := by
  by_cases big : ∃ now f, e = .outTooBig now f
  · obtain ⟨now, f, rfl⟩ := big
    obtain ⟨q₁, s, rfl⟩ := step
    simp only [HostStep, Step] at s
    obtain ⟨rest, ho, six, -, rfl⟩ := s
    have ho' : q.owed = f :: rest := ho
    intro g mg d hd
    rw [ho'] at mg
    rcases List.mem_cons.1 mg with rfl | mg
    · simp only [owedDatagram4, six, ↓reduceIte] at hd
      cases hd
    · exact owed g mg d hd
  have places : Places4 ch q (({} : Draws4).owe ch q.owed) := by
    have h := places4_owe_list ch q.owed [] {} List.Forall₂.nil
    rwa [List.nil_append] at h
  generalize ({} : Draws4).owe ch q.owed = a at places
  have places' := places4_step (keeps := fun _ _ => True) places ⟨step, rfl, fun _ => trivial⟩
  intro f mf d hd
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 mf
  obtain ⟨hl, hr⟩ := List.forall₂_iff_get.1 places
  have il := (List.getElem?_eq_some_iff.1 hi).1
  have r := hr i il (hl ▸ il)
  simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.1 hi).2] at r
  unfold Placed4 at r
  simp only [hd] at r
  obtain ⟨p, hw, hp⟩ := r
  have mw : some p ∈ a.waiting := hw ▸ List.getElem_mem _
  obtain ⟨g, mg, d', hd', hp'⟩ := places4_waiting places' ((draws4_next_waiting a keeps fun now f h => big ⟨now, f, h⟩).subset mw)
  obtain ⟨t, eq⟩ := (draws4_next_prefix H ch q e q' a).1
  rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1, hp, Option.some.injEq] at hp'
  subst hp'
  exact owed g mg d hd'

end FictionetSpec.Ip.Host.Whole

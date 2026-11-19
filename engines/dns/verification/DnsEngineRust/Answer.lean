import DnsEngineRust.Send
import DnsProgress

/-! # The held questions: answers

The engine holds no zone (no Rust input installs one before brief step 5),
so a held question, which has one question (`Rel.askedOne`), is answered
REFUSED with no data and no additional addresses: `primaryAuthorityPlan` of
no zone (`plan_no_zone`, `answerQuestion_no_zone`).

* `answer_row_spec`: `server::Dns::answer_row` queues that reply on the
  question's route and touches it, as `answerQuestion` then `touch` do.
* `answer_all_spec`: `server::Dns::answer_all` answers every held question,
  oldest first. It is a run of the spec's `AnswerAll` whenever every held
  question is live and on a connected route, which a tick gives it.
* `answer_step`: `Input::Answer { handle }` is the spec's `answer` when a
  live question has `handle`, and `staleAnswer`, with no change, when none
  has. Its route is connected in every reachable state
  (`reachable_askedConnected`), and handles are distinct (`Rel`), so taking
  out the first live question with `handle` (`take_where`) is the spec's
  filter by handle. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- With no zone, every plan is REFUSED with no data (RFC 1035 section
4.1.1: the server is authoritative for nothing). -/
theorem plan_no_zone (fuel : Nat) (hf : 0 < fuel) (q : Dns.Question) :
    DnsEngine.primaryAuthorityPlan [] fuel q = ⟨false, 5, [], []⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  unfold DnsEngine.primaryAuthorityPlan
  split
  · simp [DnsEngine.distinct]
  · simp [DnsEngine.primaryAnswerIn, DnsEngine.answerIn, DnsEngine.bestZone]

/-- `answerQuestion` of a held question with one question and no zone. -/
theorem answerQuestion_no_zone (s : DnsEngine.State) (a : DnsEngine.Asked)
    (h1 : a.query.question.length = 1) (hz : a.zones = []) :
    DnsEngine.answerQuestion cfg s a =
      DnsEngine.enqueue { s with asked := s.asked.filter fun x => x.handle != a.handle }
        (DnsEngine.serverOutput cfg a.route a.query ⟨false, 5, [], []⟩ []) := by
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp h1
  unfold DnsEngine.answerQuestion
  simp only [hq, hz, plan_no_zone cfg.workLimit cfg.workPositive q]

/-- The engine with a new held-question table whose rows are a sublist of
the old ones, against the spec state with those rows held. -/
theorem rel_asked {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (q1 : fictionet_core.queue.Queue (Asked B) Q) (zs : List (Asked B))
    (hq1 : QueueProofs.Holds q1 zs) (asked : List DnsEngine.Asked)
    (he : asked = zs.map askedView) (hsub : asked.Sublist s.asked) :
    Rel cfg { st with asked := q1 } { s with asked := asked } :=
  { h with
    asked := ⟨zs, hq1, he⟩
    askedOne := fun a ha => h.askedOne a (hsub.subset ha)
    askedHandles := h.askedHandles.sublist (hsub.map _)
    askedBelow := fun a ha => h.askedBelow a (hsub.subset ha) }

/-- `server::Dns::answer_row`: the reply to a held question with no data,
REFUSED, queued on its route, then a touch of the route. -/
theorem answer_row_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (row : Asked B) (room : ∀ xs, QueueProofs.Holds st.output xs → xs.length < Q.val) :
    ∃ st', server.Dns.answer_row st row = ok st' ∧
      Rel cfg st' (DnsEngine.touch (DnsEngine.enqueue s
        (DnsEngine.serverOutput cfg (askedView row).route (askedView row).query
          ⟨false, 5, [], []⟩ [])) (askedView row).route) := by
  obtain ⟨q', run, h1⟩ := enqueue_spec h (.Respond row.route (.Query row.query REFUSED)) trivial room
  have hout : outView cfg st.lookups.rows (.Respond row.route (.Query row.query REFUSED)) =
      DnsEngine.serverOutput cfg (askedView row).route (askedView row).query ⟨false, 5, [], []⟩ [] := by
    simp [outView, respondView, askedView, refused_val]
  rw [hout] at h1
  obtain ⟨cs, runt, h2⟩ := touch_spec h1 row.route
  exact ⟨_, by simp [server.Dns.answer_row, run, runt], h2⟩

theorem connected_with (s : DnsEngine.State) (xs : List DnsEngine.Asked) (o : DnsEngine.Output)
    (r : DnsEngine.Route) :
    DnsEngine.connected (DnsEngine.enqueue { s with asked := xs } o) r = DnsEngine.connected s r := by
  cases r <;> rfl

theorem retained_touch (x : DnsEngine.State) (r : DnsEngine.Route) :
    DnsEngine.retainedCredits (DnsEngine.touch x r) = DnsEngine.retainedCredits x := by
  cases r with
  | udp => rfl
  | tcp k => simp [DnsEngine.touch, DnsEngine.retainedCredits]

/-- The output queue has room for one more output while a question is held:
each held question is counted in the retained credit. -/
theorem room_of_held {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) (held : 0 < s.asked.length) :
    ∀ xs, QueueProofs.Holds st.output xs → xs.length < Q.val := by
  intro xs hx
  have hr := retained_eq h xs hx
  have := h.capQ
  omega

/-- The handle filter of a held-question list whose head has its own
handle. -/
theorem filter_head (a : DnsEngine.Asked) (rest : List DnsEngine.Asked)
    (hnd : ((a :: rest).map (·.handle)).Nodup) :
    (a :: rest).filter (fun x => x.handle != a.handle) = rest := by
  simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
  simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply List.filter_eq_self.mpr
  intro x hx
  have : x.handle ≠ a.handle := fun e => hnd.1 ⟨x, hx, e⟩
  simpa using this

/-- `answer_all`'s loop: every held question answered, oldest first. -/
theorem answer_all_loop_spec : ∀ (n : Nat) (st : Dns B L S A C Q P X) (s : DnsEngine.State)
    (left : Usize), s.asked.length = n → left.val = n → Rel cfg st s →
    DnsEngine.retainedCredits s ≤ cfg.maxRetained →
    (∀ a ∈ s.asked, DnsEngine.connected s a.route = true ∧ s.now < a.deadline) →
    ∃ st' s', server.Dns.answer_all_loop st left = ok st' ∧ DnsEngine.AnswerAll cfg s s' ∧
      Rel cfg st' s' ∧ DnsEngine.retainedCredits s' ≤ cfg.maxRetained := by
  intro n
  induction n with
  | zero =>
    intro st s left hn hl h bound _
    have zero : left = 0#usize := by scalar_tac
    subst zero
    refine ⟨st, s, ?_, .done s (List.eq_nil_of_length_eq_zero hn), h, bound⟩
    rw [server.Dns.answer_all_loop]
    simp
  | succ n ih =>
    intro st s left hn hl h bound hlive
    have positive : left > 0#usize := by scalar_tac
    obtain ⟨ys, hy, hask⟩ := h.asked
    obtain ⟨row, rows, rfl⟩ : ∃ row rows, ys = row :: rows := by
      cases ys with
      | nil => simp [hask] at hn
      | cons row rows => exact ⟨row, rows, rfl⟩
    obtain ⟨q1, pop, q1holds⟩ := QueueProofs.pop_spec st.asked (row :: rows) hy
    change fictionet_core.queue.Queue.pop st.asked = ok (some row, q1) at pop
    change QueueProofs.Holds q1 rows at q1holds
    obtain ⟨left1, sub, subValue⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have leftValue : left1.val = n := by
      have one : (1#usize).val = 1 := rfl
      rw [one] at subValue
      omega
    let a := askedView row
    have ha : a ∈ s.asked := by rw [hask]; exact List.mem_cons_self
    have hfilter : s.asked.filter (fun x => x.handle != a.handle) = rows.map askedView := by
      have hnd := h.askedHandles
      rw [hask, List.map_cons] at hnd ⊢
      exact filter_head a _ hnd
    have h0 : Rel cfg { st with asked := q1 }
        { s with asked := s.asked.filter fun x => x.handle != a.handle } :=
      rel_asked h q1 rows q1holds _ hfilter List.filter_sublist
    have room := room_of_held h bound (by rw [hask]; simp)
    obtain ⟨st2, run2, h2⟩ := answer_row_spec h0 row room
    rw [← answerQuestion_no_zone s a (h.askedOne a ha) rfl] at h2
    let s2 := DnsEngine.touch (DnsEngine.answerQuestion cfg s a) a.route
    have hs2 : s2.asked = rows.map askedView := by
      show (DnsEngine.touch _ _).asked = _
      rw [DnsEngine.Interface.touch_asked]
      exact hfilter
    have hbound2 : DnsEngine.retainedCredits s2 ≤ cfg.maxRetained := by
      show DnsEngine.retainedCredits (DnsEngine.touch _ _) ≤ _
      rw [retained_touch, answerQuestion_no_zone s a (h.askedOne a ha) rfl]
      unfold DnsEngine.retainedCredits at bound ⊢
      simp only [DnsEngine.enqueue, List.length_append, List.length_singleton]
      rw [hfilter]
      rw [hask] at bound
      simp only [List.length_map, List.length_cons] at bound ⊢
      omega
    have hlive2 : ∀ b ∈ s2.asked, DnsEngine.connected s2 b.route = true ∧ s2.now < b.deadline := by
      intro b hb
      rw [hs2] at hb
      have hb' : b ∈ s.asked := by rw [hask]; exact List.mem_cons_of_mem _ hb
      obtain ⟨hc, hd⟩ := hlive b hb'
      refine ⟨?_, ?_⟩
      · show DnsEngine.connected (DnsEngine.touch _ _) _ = true
        rw [DnsEngine.Interface.connected_touch, answerQuestion_no_zone s a (h.askedOne a ha) rfl,
          connected_with]
        exact hc
      · show (DnsEngine.touch _ _).now < _
        rw [DnsEngine.Interface.touch_now, answerQuestion_no_zone s a (h.askedOne a ha) rfl]
        exact hd
    obtain ⟨st', s', run', hall, h', hb'⟩ := ih st2 s2 left1 (by rw [hs2, List.length_map]; simp [hask] at hn; omega)
      leftValue h2 hbound2 hlive2
    refine ⟨st', s', ?_, .answer s s' a ha (hlive a ha).1 (hlive a ha).2 hall, h', hb'⟩
    rw [server.Dns.answer_all_loop]
    simp [positive, pop, run2, sub, run']

/-- `server::Dns::answer_all` is a run of the spec's `AnswerAll` when every
held question is live and on a connected route. -/
theorem answer_all_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (hlive : ∀ a ∈ s.asked, DnsEngine.connected s a.route = true ∧ s.now < a.deadline) :
    ∃ st' s', server.Dns.answer_all st = ok st' ∧ DnsEngine.AnswerAll cfg s s' ∧
      Rel cfg st' s' ∧ DnsEngine.retainedCredits s' ≤ cfg.maxRetained := by
  obtain ⟨ys, hy, -⟩ := h.asked
  obtain ⟨n, hlen, hn⟩ := QueueProofs.len_spec st.asked ys hy
  obtain ⟨st', s', run, hall, h', hb⟩ := answer_all_loop_spec n.val st s n
    (by rw [h.asked_length ys hy, hn]) rfl h bound hlive
  refine ⟨st', s', ?_, hall, h', hb⟩
  simp only [server.Dns.answer_all]
  rw [show fictionet_core.queue.Queue.impl.len st.asked = ok n from hlen]
  simpa using run

/-- Taking out the first item a test picks is the filter by key when keys
are distinct and the test picks only the key of the item it finds. -/
theorem eraseP_eq_filter {α : Type} (p : α → Bool) (k : α → Nat) :
    ∀ (ys : List α) (row : α), (ys.map k).Nodup → ys.find? p = some row →
      (∀ x, p x = true → k x = k row) → ys.eraseP p = ys.filter (fun x => k x != k row) := by
  intro ys
  induction ys with
  | nil => intro row _ hf; simp at hf
  | cons y ys ih =>
    intro row hnd hf hpk
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    cases hp : p y with
    | true =>
      simp only [List.find?_cons, hp] at hf
      cases hf
      simp only [List.eraseP_cons, hp, ↓reduceIte, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true]
      symm
      apply List.filter_eq_self.mpr
      intro x hx
      have : k x ≠ k y := fun e => hnd.1 ⟨x, hx, e⟩
      simpa using this
    | false =>
      simp only [List.find?_cons, hp] at hf
      have hmem : row ∈ ys := List.mem_of_find?_eq_some hf
      have hne : k y ≠ k row := fun e => hnd.1 ⟨row, hmem, e.symm⟩
      simp only [List.eraseP_cons, hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte]
      rw [ih row hnd.2 hf hpk]

/-- `Input::Answer { handle }`: the spec's `answer` of the live question
with `handle`, or `staleAnswer` with no change when there is none. -/
theorem answer_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (hr : DnsEngine.Interface.Reachable cfg s) (handle : U64) :
    ∃ st' s', Dns.step ob st (.Answer handle) = ok (none, st') ∧
      DnsEngine.Transition cfg s (.answer handle.val) none s' ∧ Rel cfg st' s' := by
  have bound := (DnsEngine.Interface.reachable_memory hr).retained
  have hconn := DnsEngine.Interface.reachable_askedConnected hr
  obtain ⟨ys, hy, hask⟩ := h.asked
  let p : Asked B → Bool := fun row => decide (row.handle = handle) && decide (st.now < row.deadline)
  obtain ⟨q', run, hq'⟩ := take_where_spec (table.LiveHandle.Insts.Fictionet_engine_dnsTableTestAsked B)
    { handle, now := st.now } st.asked p (fun _ => rfl) ys hy
  have hnow := h.now
  cases hf : ys.find? p with
  | none =>
    have hno : ∀ row ∈ ys, p row = false := by
      intro row hm
      have := List.find?_eq_none.mp hf row hm
      simpa using this
    have hsame : ys.eraseP p = ys := List.eraseP_of_forall_not (fun row hm e => by
      rw [hno row hm] at e; cases e)
    rw [hsame] at hq'
    refine ⟨{ st with asked := q' }, s, ?_, .staleAnswer s _ ?_,
      { h with asked := ⟨ys, hq', hask⟩ }⟩
    · simp [Dns.step, server.Dns.answer, run, hf]
    · rintro ⟨a, ha, hh, -, hd⟩
      rw [hask] at ha
      obtain ⟨row, hm, rfl⟩ := List.mem_map.mp ha
      have := hno row hm
      simp only [p, Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
      rcases this with e | e
      · exact e (UScalar.eq_of_val_eq hh)
      · apply e
        have : s.now < row.deadline.val := hd
        rw [hnow] at this
        scalar_tac
  | some row =>
    have hm : row ∈ ys := List.mem_of_find?_eq_some hf
    have hp' : p row = true := List.find?_some hf
    simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hp'
    let a := askedView row
    have ha : a ∈ s.asked := by rw [hask]; exact List.mem_map_of_mem hm
    have hhandle : a.handle = handle.val := by simp [a, askedView, hp'.1]
    have hdead : s.now < a.deadline := by
      simp only [a, askedView, hnow]; scalar_tac
    have hfilter : s.asked.filter (fun x => x.handle != a.handle) = (ys.eraseP p).map askedView := by
      have hnd := h.askedHandles
      rw [hask, List.map_map] at hnd
      rw [eraseP_eq_filter p (fun x => (askedView x).handle) ys row hnd hf (by
        intro x hx
        simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hx
        simp [askedView, hx.1, hp'.1]), hask, List.filter_map]
      rfl
    have h0 : Rel cfg { st with asked := q' }
        { s with asked := s.asked.filter fun x => x.handle != a.handle } :=
      rel_asked h q' _ hq' _ hfilter List.filter_sublist
    have room := room_of_held h bound (List.length_pos_of_mem ha)
    obtain ⟨st2, run2, h2⟩ := answer_row_spec h0 row room
    rw [← answerQuestion_no_zone s a (h.askedOne a ha) rfl] at h2
    refine ⟨st2, _, ?_, ?_, h2⟩
    · simp [Dns.step, server.Dns.answer, run, hf, run2]
    · rw [← hhandle]
      exact .answer s a ha (hconn a ha) hdead

end DnsEngineRust

#print axioms DnsEngineRust.plan_no_zone
#print axioms DnsEngineRust.answerQuestion_no_zone
#print axioms DnsEngineRust.answer_row_spec
#print axioms DnsEngineRust.answer_all_loop_spec
#print axioms DnsEngineRust.answer_all_spec
#print axioms DnsEngineRust.answer_step

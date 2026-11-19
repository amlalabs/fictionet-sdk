import DnsEngineRust.Refines

/-! # The held questions: expiry

`expire_asked_spec`: `server::Dns::expire_asked` is the spec's
`expireAsked` on any related state. The table goes round once: a question
still live goes back, in order; one past its deadline leaves, and gets
SERVFAIL (`serverOutput` with RCODE 2, no data, no zone) when its route is
still connected. The outputs it queues fit the queue, because every held
question is counted in `retainedCredits` and becomes at most one output.

`connected_spec` is the spec's `connected`; it reads only the connection
table. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

set_option linter.unusedSectionVars false

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

theorem connected_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (r : Route) :
    server.Dns.connected st r = ok (DnsEngine.connected s (routeView r)) := by
  cases r with
  | Udp l rm => rfl
  | Tcp key =>
    simp only [server.Dns.connected, Dns.has_connection, routeView, DnsEngine.connected]
    rw [any_spec table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection key
      (fun row => decide (row.key = key)) (keyIs_test key) st.connections st.connection_count
      h.connectionCount]
    rw [h.connections, List.any_map]
    congr 1
    congr 1
    funext c
    simp only [Function.comp, connView]
    by_cases e : c.key = key
    · simp [e]
    · have hv : c.key.val ≠ key.val := fun v => e (UScalar.eq_of_val_eq v)
      simp [e, hv]

theorem servfail_val : SERVFAIL.val = 2 := by unfold SERVFAIL; rfl

theorem refused_val : REFUSED.val = 5 := by unfold REFUSED; rfl

/-- What `expire_row` queues for a held question: SERVFAIL when it has
expired on a connected route, nothing otherwise. -/
def expiredOut (now : U64) (conn : Route → Bool) (a : Asked B) : Option (Queued B) :=
  if now.val < a.deadline.val then none
  else if conn a.route then some (.Respond a.route (.Query a.query SERVFAIL)) else none

theorem filter_split_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem expiredOut_length (now : U64) (conn : Route → Bool) (ys : List (Asked B)) :
    (ys.filterMap (expiredOut now conn)).length ≤
      (ys.filter fun a => !decide (now.val < a.deadline.val)).length := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    by_cases e : now.val < a.deadline.val
    · have h1 : expiredOut now conn a = none := by simp [expiredOut, e]
      simp only [List.filterMap_cons, h1, List.filter_cons, e, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [List.filter_cons, e, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
      cases h1 : expiredOut now conn a with
      | none => simp only [List.filterMap_cons, h1]; omega
      | some o => simp only [List.filterMap_cons, h1, List.length_cons]; omega

/-- `expire_asked`'s loop over the rows still to visit (`rest`), with the
rows already kept (`kept`) and the outputs queued so far (`outs`). Only the
held-question table and the output queue change; `connected` reads
neither. -/
theorem expire_asked_loop_spec (st0 : Dns B L S A C Q P X) (conn : Route → Bool)
    (hconn : ∀ (qa : fictionet_core.queue.Queue (Asked B) Q)
      (qo : fictionet_core.queue.Queue (Queued B) Q) (r : Route),
      server.Dns.connected { st0 with asked := qa, output := qo } r = ok (conn r)) :
    ∀ (rest kept : List (Asked B)) (outs : List (Queued B))
      (qa : fictionet_core.queue.Queue (Asked B) Q) (qo : fictionet_core.queue.Queue (Queued B) Q)
      (left : Usize),
      QueueProofs.Holds qa (rest ++ kept) → QueueProofs.Holds qo outs →
      left.val = rest.length → outs.length + rest.length ≤ Q.val →
      ∃ qa' qo', server.Dns.expire_asked_loop { st0 with asked := qa, output := qo } left =
          ok { st0 with asked := qa', output := qo' } ∧
        QueueProofs.Holds qa' (kept ++ rest.filter fun a => decide (st0.now.val < a.deadline.val)) ∧
        QueueProofs.Holds qo' (outs ++ rest.filterMap (expiredOut st0.now conn)) := by
  intro rest
  induction rest with
  | nil =>
    intro kept outs qa qo left hqa hqo value _
    have zero : left = 0#usize := by scalar_tac
    subst zero
    refine ⟨qa, qo, ?_, by simpa using hqa, by simpa using hqo⟩
    rw [server.Dns.expire_asked_loop]
    simp
  | cons item rest ih =>
    intro kept outs qa qo left hqa hqo value room
    have positive : left > 0#usize := by scalar_tac
    obtain ⟨q1, pop, q1holds⟩ := QueueProofs.pop_spec qa (item :: rest ++ kept) hqa
    change fictionet_core.queue.Queue.pop qa = ok (some item, q1) at pop
    change QueueProofs.Holds q1 (rest ++ kept) at q1holds
    obtain ⟨left1, sub, subValue⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have leftValue : left1.val = rest.length := by
      have one : (1#usize).val = 1 := rfl
      rw [one] at subValue
      simp at value
      omega
    have bound := hqa.2.1
    simp only [List.length_cons, List.length_append] at bound room
    rw [server.Dns.expire_asked_loop]
    by_cases live : st0.now.val < item.deadline.val
    · have hlt : st0.now < item.deadline := (UScalar.lt_equiv _ _).mpr live
      obtain ⟨result, q2, push, pushed⟩ := QueueProofs.push_spec q1 (rest ++ kept) q1holds item
      rcases pushed with success | full
      · obtain ⟨_, _, q2holds⟩ := success
        have arranged : rest ++ (kept ++ [item]) = (rest ++ kept) ++ [item] := by simp
        rw [← arranged] at q2holds
        obtain ⟨qa', qo', run, ha, ho⟩ := ih (kept ++ [item]) outs q2 qo left1 q2holds hqo
          leftValue (by omega)
        refine ⟨qa', qo', ?_, by simpa [live] using ha, by simpa [expiredOut, live] using ho⟩
        simp [positive, pop, server.Dns.expire_row, live, push, sub, run]
      · simp only [List.length_append] at full
        omega
    · cases hc : conn item.route with
      | false =>
        obtain ⟨qa', qo', run, ha, ho⟩ := ih kept outs q1 qo left1 q1holds hqo leftValue (by omega)
        refine ⟨qa', qo', ?_, by simpa [live] using ha, by simpa [expiredOut, live, hc] using ho⟩
        simp [positive, pop, server.Dns.expire_row, live, hconn, hc,
          sub, run]
      | true =>
        obtain ⟨result, q2, push, pushed⟩ := QueueProofs.push_spec qo outs hqo
          (.Respond item.route (.Query item.query SERVFAIL))
        rcases pushed with success | full
        · obtain ⟨_, _, q2holds⟩ := success
          obtain ⟨qa', qo', run, ha, ho⟩ := ih kept _ q1 q2 left1 q1holds q2holds leftValue
            (by simp only [List.length_append, List.length_singleton]; omega)
          refine ⟨qa', qo', ?_, by simpa [live] using ha, by simpa [expiredOut, live, hc] using ho⟩
          simp [positive, pop, server.Dns.expire_row, live, hconn, hc,
            Dns.enqueue, push, sub, run]
        · omega

/-- The spec's expired outputs, read through `askedView` and `outView`. -/
theorem expired_view (rows : Array (Pending S A) L) (s : DnsEngine.State) (now : U64)
    (hnow : s.now = now.val) (conn : Route → Bool)
    (hconn : ∀ r, conn r = DnsEngine.connected s (routeView r)) (ys : List (Asked B)) :
    ((ys.map askedView).filter fun a => decide (a.deadline ≤ s.now)).filterMap
        (fun a => if DnsEngine.connected s a.route then
          some (DnsEngine.serverOutput cfg a.route a.query ⟨false, 2, [], []⟩ []) else none) =
      (ys.filterMap (expiredOut now conn)).map (outView cfg rows) := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    simp only [List.map_cons, List.filter_cons, List.filterMap_cons]
    by_cases e : now.val < a.deadline.val
    · have hn : ¬ (askedView a).deadline ≤ s.now := by
        simp only [askedView, hnow]; omega
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, expiredOut, e]
      exact ih
    · have hn : (askedView a).deadline ≤ s.now := by
        simp only [askedView, hnow]; omega
      have hc' : DnsEngine.connected s (askedView a).route = conn a.route := (hconn a.route).symm
      simp only [hn, decide_true, ↓reduceIte, List.filterMap_cons, expiredOut, e, hc']
      cases hc : conn a.route with
      | false => simpa using ih
      | true =>
        simp only [↓reduceIte, List.map_cons, ih, outView, respondView, askedView, servfail_val]

/-- The spec's live held questions, read through `askedView`. -/
theorem live_view (s : DnsEngine.State) (now : U64) (hnow : s.now = now.val)
    (ys : List (Asked B)) :
    (ys.map askedView).filter (fun a => decide (s.now < a.deadline)) =
      (ys.filter fun a => decide (now.val < a.deadline.val)).map askedView := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro a _
  simp only [Function.comp, askedView, hnow]

/-- `server::Dns::expire_asked` is the spec's `expireAsked`, and it keeps
the retained credit within the budget. -/
theorem expire_asked_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) :
    ∃ st', server.Dns.expire_asked st = ok st' ∧ Rel cfg st' (DnsEngine.expireAsked cfg s) ∧
      DnsEngine.retainedCredits (DnsEngine.expireAsked cfg s) ≤ cfg.maxRetained := by
  obtain ⟨xs, hx, hs, hlive⟩ := h.output
  obtain ⟨ys, hy, hask⟩ := h.asked
  have hr := retained_eq h xs hx
  have hys := h.asked_length ys hy
  have capQ := h.capQ
  obtain ⟨n, hlen, hn⟩ := QueueProofs.len_spec st.asked ys hy
  let conn : Route → Bool := fun r => DnsEngine.connected s (routeView r)
  have hconn : ∀ (qa : fictionet_core.queue.Queue (Asked B) Q)
      (qo : fictionet_core.queue.Queue (Queued B) Q) (r : Route),
      server.Dns.connected { st with asked := qa, output := qo } r = ok (conn r) :=
    fun _ _ r => connected_spec h r
  obtain ⟨qa', qo', run, ha, ho⟩ := expire_asked_loop_spec st conn hconn ys [] xs st.asked
    st.output n (by simpa using hy) hx hn (by omega)
  have hnow : s.now = st.now.val := h.now
  have hout : (DnsEngine.expireAsked cfg s).output =
      (xs ++ ys.filterMap (expiredOut st.now conn)).map (outView cfg st.lookups.rows) := by
    show s.output ++ _ = _
    rw [hs, hask, List.map_append, expired_view st.lookups.rows s st.now hnow conn (fun _ => rfl)]
  have hasked : (DnsEngine.expireAsked cfg s).asked =
      (ys.filter fun a => decide (st.now.val < a.deadline.val)).map askedView := by
    show s.asked.filter _ = _
    rw [hask, live_view s st.now hnow]
  refine ⟨{ st with asked := qa', output := qo' }, ?_, ?_, ?_⟩
  · simp only [server.Dns.expire_asked]
    rw [show fictionet_core.queue.Queue.impl.len st.asked = ok n from hlen]
    simpa using run
  · refine { h with
      asked := ⟨_, by simpa using ha, hasked⟩
      askedOne := askedOne_filter h.askedOne _
      askedHandles := askedHandles_filter h.askedHandles _
      askedBelow := askedBelow_filter h.askedBelow _
      output := ⟨_, ho, hout, ?_⟩ }
    intro o ho'
    rcases List.mem_append.mp ho' with hm | hm
    · exact hlive o hm
    · obtain ⟨a, -, ha'⟩ := List.mem_filterMap.mp hm
      unfold expiredOut at ha'
      split at ha'
      · cases ha'
      · split at ha'
        · cases ha'; trivial
        · cases ha'
  · have hle := expiredOut_length st.now conn ys
    have hsplit := filter_split_length (fun a : Asked B => decide (st.now.val < a.deadline.val)) ys
    have hconn' : s.connections.length = st.connection_count.val := by
      rw [h.connections, List.length_map, take_length_le _ _ h.connectionCount]
    have hopen : s.opening.length = st.opening_count.val := by
      rw [h.opening, List.length_map, take_length_le _ _ h.openingCount]
    have heq : DnsEngine.retainedCredits (DnsEngine.expireAsked cfg s) =
        (xs.length + (ys.filterMap (expiredOut st.now conn)).length) +
          (ys.filter fun a => decide (st.now.val < a.deadline.val)).length +
          st.connection_count.val + st.opening_count.val + st.client_credits.val := by
      unfold DnsEngine.retainedCredits
      rw [hasked, hout]
      simp only [List.length_map, List.length_append]
      show _ + _ + s.connections.length + s.opening.length + DnsEngine.clientCredits s.lookups = _
      rw [hconn', hopen, ← h.credits]
    rw [heq]
    rw [hr, hys] at bound
    omega

end DnsEngineRust

#print axioms DnsEngineRust.connected_spec
#print axioms DnsEngineRust.expire_asked_loop_spec
#print axioms DnsEngineRust.expire_asked_spec

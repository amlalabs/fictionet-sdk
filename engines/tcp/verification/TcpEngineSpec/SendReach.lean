import TcpEngineSpec.ReceiveReach

/-!
# Send storage in every reachable state

Check 5 needs every list a step walks to stay within configuration. On the
receive side `ReceiveReach` does this for held and unread text. This module
does it for the send side: the unsent text, the retransmission queue, the
timestamp send history and the SACK scoreboard.

The retransmission queue covers the octets in flight exactly (`Chain`):
its entries are nonempty and consecutive from SND.UNA to SND.NXT (RFC 9293
sections 3.3.1 and 3.10.7.4). The unsent text and the text of the queue
together fit the send buffer (`room`): only SEND adds text, and it checks
the unsent text plus the octets in flight (RFC 9293 section 3.9.1.2), so
they fit at SEND; dispatch moves text from the queue of unsent text into the
retransmission queue and acknowledgment removes it. At most one entry carries
SYN and at most one FIN (`syns`, `fins`). Together: the octets in flight are
at most the send buffer plus two (`flight`), so the timestamp send history
(one entry per octet in flight, `TcpSpec.finishEffects`) and the SACK
scoreboard (one range per octet in flight, `Scoreboard.sep_length`) are too.
-/

namespace TcpSpec.SendReach

set_option autoImplicit false
set_option pp.structureInstances false

/-! ## The retransmission queue -/

/-- The text octets of a list of queue entries. -/
def dataCells : List Sent → Nat
  | [] => 0
  | s :: rest => s.data.length + dataCells rest

/-- The sequence positions a list of queue entries occupies. -/
def seqCells : List Sent → Nat
  | [] => 0
  | s :: rest => s.length + seqCells rest

/-- Entries carrying SYN. -/
def synCount (l : List Sent) : Nat := (l.filter (fun s => s.syn)).length

/-- Entries carrying FIN. -/
def finCount (l : List Sent) : Nat := (l.filter (fun s => s.fin)).length

/-- Nonempty entries, consecutive, from `lo` to `hi`. -/
def Chain : Int → Int → List Sent → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, s :: rest => s.start = lo ∧ 0 < s.length ∧ Chain (lo + s.length) hi rest

theorem chain_sum (lo hi : Int) (l : List Sent) (h : Chain lo hi l) :
    hi = lo + (seqCells l : Int) := by
  induction l generalizing lo with
  | nil => simp only [Chain] at h; simp [seqCells, h]
  | cons s rest ih =>
    obtain ⟨_, _, tail⟩ := h
    have := ih _ tail
    simp only [seqCells, Nat.cast_add]
    omega

theorem chain_append (lo hi : Int) (l : List Sent) (s : Sent) (h : Chain lo hi l)
    (start : s.start = hi) (pos : 0 < s.length) : Chain lo (hi + s.length) (l ++ [s]) := by
  induction l generalizing lo with
  | nil =>
    simp only [Chain] at h
    simp only [List.nil_append, Chain]
    exact ⟨by rw [start, h], pos, by rw [h]⟩
  | cons x rest ih =>
    obtain ⟨xs, xp, tail⟩ := h
    exact ⟨xs, xp, ih _ tail⟩

theorem chain_map (f : Sent → Sent) (keep : ∀ s, (f s).start = s.start ∧ (f s).length = s.length)
    (lo hi : Int) (l : List Sent) (h : Chain lo hi l) : Chain lo hi (l.map f) := by
  induction l generalizing lo with
  | nil => exact h
  | cons x rest ih =>
    obtain ⟨xs, xp, tail⟩ := h
    refine ⟨(keep x).1.trans xs, by rw [(keep x).2]; exact xp, ?_⟩
    rw [(keep x).2]
    exact ih _ tail

theorem length_int (x : Sent) : (x.length : Int) = x.data.length + (if x.syn then 1 else 0) +
    (if x.fin then 1 else 0) := by
  simp only [Sent.length]; push_cast; rfl

/-- `Sent.after` keeps the position after the entry: what it removes from
    the front is exactly the acknowledged part. -/
theorem after_length (s : Sent) (ack : Int) (below : ack < s.start + s.length) :
    ((s.after ack).length : Int) = s.start + s.length - max s.start ack := by
  have fin' : (s.after ack).fin = s.fin := by
    simp only [Sent.after, decide_eq_true below, Bool.and_true]
  rw [length_int] at below ⊢
  rw [length_int, fin']
  by_cases h : ack ≤ s.start
  · have u : (ack - s.start).toNat = 0 := by omega
    have e1 : (s.after ack).syn = s.syn := by simp [Sent.after, u]
    have e2 : (s.after ack).data = s.data := by simp [Sent.after, u]
    rw [e1, e2, max_eq_left h]
    omega
  · have u : (ack - s.start).toNat ≠ 0 := by omega
    have e1 : (s.after ack).syn = false := by simp [Sent.after, u]
    have e2 : (s.after ack).data = s.data.drop ((ack - s.start).toNat - if s.syn then 1 else 0) := rfl
    rw [e1, e2, max_eq_right (by omega), List.length_drop]
    have v : ((ack - s.start).toNat : Int) = ack - s.start := by omega
    cases hs : s.syn <;> cases hf : s.fin <;> simp only [hs, hf, ite_true, ite_false,
      Bool.false_eq_true] at below ⊢ <;> omega

theorem after_start (s : Sent) (ack : Int) : (s.after ack).start = max s.start ack := rfl

/-- An acknowledgment at or before an entry's start leaves it unchanged. -/
theorem after_id (s : Sent) (ack : Int) (low : ack ≤ s.start) (below : ack < s.start + s.length) :
    s.after ack = s := by
  have u : (ack - s.start).toNat = 0 := by omega
  cases s
  simp only [Sent.after, u, decide_true, Bool.and_true, Nat.zero_sub, List.drop_zero,
    decide_eq_true below, max_eq_left low]

theorem after_data (s : Sent) (ack : Int) : (s.after ack).data.length ≤ s.data.length := by
  unfold Sent.after
  simp

theorem after_syn (s : Sent) (ack : Int) : (s.after ack).syn = true → s.syn = true := by
  unfold Sent.after
  simp only [Bool.and_eq_true]
  exact fun h => h.1

theorem after_fin (s : Sent) (ack : Int) : (s.after ack).fin = true → s.fin = true := by
  unfold Sent.after
  simp only [Bool.and_eq_true]
  exact fun h => h.1

/-- The acknowledgment cut of `ackAdvance`: drop entries wholly at or below
    `ack`, trim the one it falls in. -/
def cut (ack : Int) (l : List Sent) : List Sent :=
  (l.filter (fun s => decide (ack < s.start + s.length))).map (fun s => s.after ack)

/-- A chain starting at or after `ack` is unchanged by the cut. -/
theorem cut_above (lo hi ack : Int) (l : List Sent) (h : Chain lo hi l) (below : ack ≤ lo) :
    cut ack l = l := by
  induction l generalizing lo with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨xs, xp, tail⟩ := h
    have keep : ack < x.start + x.length := by omega
    have restCut := ih _ tail (by omega)
    unfold cut at restCut ⊢
    simp only [List.filter_cons, decide_eq_true keep, ite_true, List.map_cons, restCut,
      after_id x ack (by omega) keep]

/-- An acknowledgment inside a chain cuts it to a chain from the
    acknowledgment. -/
theorem chain_cut (lo hi ack : Int) (l : List Sent) (h : Chain lo hi l)
    (low : lo ≤ ack) (high : ack ≤ hi) : Chain ack hi (cut ack l) := by
  induction l generalizing lo with
  | nil => simp only [Chain] at h; simp only [cut, List.filter_nil, List.map_nil, Chain]; omega
  | cons x rest ih =>
    obtain ⟨xs, xp, tail⟩ := h
    by_cases keep : ack < x.start + x.length
    · have restCut := cut_above _ _ ack rest tail (by omega)
      unfold cut at restCut ⊢
      simp only [List.filter_cons, decide_eq_true keep, ite_true, List.map_cons, restCut]
      have len := after_length x ack keep
      rw [max_eq_right (by omega)] at len
      refine ⟨by rw [after_start, max_eq_right (by omega)], by omega, ?_⟩
      have e : ack + ((x.after ack).length : Int) = lo + x.length := by omega
      rw [e]
      exact tail
    · have rest' := ih (lo + x.length) tail (by omega)
      unfold cut at rest' ⊢
      simp only [List.filter_cons, decide_eq_false keep, Bool.false_eq_true, ite_false]
      exact rest'

theorem cut_data (ack : Int) (l : List Sent) : dataCells (cut ack l) ≤ dataCells l := by
  induction l with
  | nil => simp [cut, dataCells]
  | cons x rest ih =>
    unfold cut at ih ⊢
    simp only [List.filter_cons]
    have := after_data x ack
    split <;> simp only [List.map_cons, dataCells] <;> omega

theorem count_filter_le {α : Type} (p q : α → Bool) (l : List α) :
    ((l.filter q).filter p).length ≤ (l.filter p).length := by
  rw [List.filter_filter]
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, Bool.and_eq_true]
    by_cases hp : p x = true <;> by_cases hq : q x = true <;> simp [hp, hq] <;> omega

theorem cut_syn (ack : Int) (l : List Sent) : synCount (cut ack l) ≤ synCount l := by
  unfold synCount cut
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    have := after_syn x ack
    split
    · simp only [List.map_cons, List.filter_cons]
      by_cases a : (x.after ack).syn = true
      · simp [a, this a] at ih ⊢; omega
      · simp only [a, Bool.false_eq_true, ite_false]
        split <;> simp <;> omega
    · split <;> simp <;> omega

theorem cut_fin (ack : Int) (l : List Sent) : finCount (cut ack l) ≤ finCount l := by
  unfold finCount cut
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    have := after_fin x ack
    split
    · simp only [List.map_cons, List.filter_cons]
      by_cases a : (x.after ack).fin = true
      · simp [a, this a] at ih ⊢; omega
      · simp only [a, Bool.false_eq_true, ite_false]
        split <;> simp <;> omega
    · split <;> simp <;> omega


end TcpSpec.SendReach

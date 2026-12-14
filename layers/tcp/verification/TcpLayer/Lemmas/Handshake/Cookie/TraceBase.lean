import RfcFormTcp

import RfcFormTcp.Theorems
/-!
# A cookie open: the record's log in LISTEN and the three entries after it

The log of a record that opens from a SYN cookie (RFC 4987 §3.6) is its log
in LISTEN, `tr`, then the rebuilt <SYN>, the rebuilt <SYN,ACK> and the <ACK>
(`tr ++ [R, S, Y]`). This file holds what the proof of `cookie_open_trace`
reads about such a log, without the segments' contents:

* `ListenEntry`: an entry a record logs in LISTEN.
* `get3`, `split3`: the entry at an index is one of `tr`, or `R`, `S`, `Y`.
* `take3_*`, `prefixes_append3`: the log before each index.
* `proj_listen`, `lossEpisode_fst_none`, `inRecovery_false`,
  `congestionNow_none`: what a log of listener entries and segments gives.
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

variable {Message : Type}

/-- An entry a record logs while in LISTEN: its passive OPEN, a RECEIVE that
returned no data, STATUS, a successful SET call, or a refused call other than
an active OPEN. -/
def ListenEntry : Entry Message → Prop
  | .user _ (.openPassive _) => True
  | .user _ (.receive d) => d = []
  | .user _ .status => True
  | .user _ c => c.isSetting = true
  | .refused _ (.openActive ..) _ => False
  | .refused _ _ _ => True
  | _ => False

/-- A listener entry is not a protocol event. -/
theorem ListenEntry.event {e : Entry Message} (h : ListenEntry e) : e.event? = none := by
  cases e with
  | user t c => cases c <;> simp_all [ListenEntry, Entry.event?, UserCall.isSetting]
  | _ => simp_all [ListenEntry, Entry.event?]

/-- A log of listener entries has no protocol log. -/
theorem proj_listen {tr : List (Entry Message)} (clean : ∀ e ∈ tr, ListenEntry e) : proj tr = [] := by
  unfold proj
  rw [List.filterMap_eq_nil_iff]
  intro e he
  exact (clean e he).event

theorem proj_append' (l m : List (Entry Message)) : proj (l ++ m) = proj l ++ proj m := by
  simp [proj, List.filterMap_append]

/-- After a log of listener entries the protocol log is that of what follows. -/
theorem proj_listen_append {tr : List (Entry Message)} (clean : ∀ e ∈ tr, ListenEntry e)
    (m : List (Entry Message)) : proj (tr ++ m) = proj m := by
  rw [proj_append', proj_listen clean, List.nil_append]

theorem listen_take {tr : List (Entry Message)} (clean : ∀ e ∈ tr, ListenEntry e) (i : Nat) :
    ∀ e ∈ tr.take i, ListenEntry e :=
  fun e he => clean e (List.mem_of_mem_take he)

/-! ## Indices of `tr ++ [a, b, c]` -/

section Index

variable {α : Type}

theorem get3 {tr : List α} {a b c e : α} {i : Nat} (h : (tr ++ [a, b, c])[i]? = some e) :
    (i < tr.length ∧ tr[i]? = some e) ∨ (i = tr.length ∧ e = a) ∨
      (i = tr.length + 1 ∧ e = b) ∨ (i = tr.length + 2 ∧ e = c) := by
  by_cases hi : i < tr.length
  · left
    rw [List.getElem?_append_left hi] at h
    exact ⟨hi, h⟩
  · right
    rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h
    have hlt : i - tr.length < 3 := by
      have := (List.getElem?_eq_some_iff.mp h).1
      simpa using this
    rcases (show i - tr.length = 0 ∨ i - tr.length = 1 ∨ i - tr.length = 2 by omega) with h0 | h0 | h0 <;>
      rw [h0] at h <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at h
    · exact Or.inl ⟨by omega, h.symm⟩
    · exact Or.inr (Or.inl ⟨by omega, h.symm⟩)
    · exact Or.inr (Or.inr ⟨by omega, h.symm⟩)

theorem mem3 {tr : List α} {a b c e : α} :
    e ∈ tr ++ [a, b, c] ↔ e ∈ tr ∨ e = a ∨ e = b ∨ e = c := by
  simp

theorem length3 (tr : List α) (a b c : α) : (tr ++ [a, b, c]).length = tr.length + 3 := by
  simp

theorem get3_a (tr : List α) (a b c : α) : (tr ++ [a, b, c])[tr.length]? = some a := by
  simp

theorem get3_b (tr : List α) (a b c : α) : (tr ++ [a, b, c])[tr.length + 1]? = some b := by
  simp

theorem get3_c (tr : List α) (a b c : α) : (tr ++ [a, b, c])[tr.length + 2]? = some c := by
  simp

theorem get3_none (tr : List α) (a b c : α) {i : Nat} (h : tr.length + 3 ≤ i) :
    (tr ++ [a, b, c])[i]? = none := by
  apply List.getElem?_eq_none
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem take3_le {tr : List α} (l : List α) {i : Nat} (hi : i ≤ tr.length) :
    (tr ++ l).take i = tr.take i :=
  List.take_append_of_le_length hi

theorem take3_a (tr : List α) (a b c : α) : (tr ++ [a, b, c]).take tr.length = tr := by
  simp

theorem take3_b (tr : List α) (a b c : α) : (tr ++ [a, b, c]).take (tr.length + 1) = tr ++ [a] := by
  rw [List.take_length_add_append]; rfl

theorem take3_c (tr : List α) (a b c : α) :
    (tr ++ [a, b, c]).take (tr.length + 2) = tr ++ [a, b] := by
  rw [List.take_length_add_append]; rfl

theorem take3_all (tr : List α) (a b c : α) {i : Nat} (h : tr.length + 3 ≤ i) :
    (tr ++ [a, b, c]).take i = tr ++ [a, b, c] := by
  apply List.take_of_length_le
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem prefixesAux_snoc' (acc l : List α) (e : α) :
    prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x r ih => simp [prefixesAux, ih]

theorem prefixes_snoc' (l : List α) (e : α) : prefixes (l ++ [e]) = prefixes l ++ [(l, e)] := by
  simp [prefixes, prefixesAux_snoc']

theorem prefixes_append3 (tr : List α) (a b c : α) :
    prefixes (tr ++ [a, b, c]) = prefixes tr ++ [(tr, a), (tr ++ [a], b), (tr ++ [a, b], c)] := by
  rw [show tr ++ [a, b, c] = ((tr ++ [a]) ++ [b]) ++ [c] by simp, prefixes_snoc', prefixes_snoc',
    prefixes_snoc']
  simp

theorem prefixesAux_mem {acc l : List α} {pe : List α × α} (h : pe ∈ prefixesAux acc l) :
    pe.2 ∈ l := by
  induction l generalizing acc with
  | nil => simp [prefixesAux] at h
  | cons x r ih =>
    simp only [prefixesAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem prefixes_mem {l : List α} {pe : List α × α} (h : pe ∈ prefixes l) : pe.2 ∈ l :=
  prefixesAux_mem h

/-- A rule checked at each entry after the ones before it holds on
`tr ++ [a, b, c]` when it held on `tr` and holds at `a`, `b`, `c`. -/
theorem prefixRule {P : List α × α → Prop} {tr : List α} {a b c : α}
    (old : ∀ pe ∈ prefixes tr, P pe) (pa : P (tr, a)) (pb : P (tr ++ [a], b))
    (pc : P (tr ++ [a, b], c)) : ∀ pe ∈ prefixes (tr ++ [a, b, c]), P pe := by
  intro pe hpe
  rw [prefixes_append3] at hpe
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with h | rfl | rfl | rfl
  exacts [old pe h, pa, pb, pc]

/-- A fold keeps a property its step keeps at every element. -/
theorem foldl_inv {β γ : Type} (P : β → Prop) (f : β → γ → β) (b : β) (l : List γ) (hb : P b)
    (h : ∀ x ∈ l, ∀ acc, P acc → P (f acc x)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons x r ih =>
    simp only [List.foldl_cons]
    exact ih _ (h x List.mem_cons_self b hb) (fun z hz => h z (List.mem_cons_of_mem _ hz))

end Index

/-- A listener entry at an index of `tr`. -/
theorem listen_get {tr : List (Entry Message)} (clean : ∀ e ∈ tr, ListenEntry e) {i : Nat}
    {e : Entry Message} (h : tr[i]? = some e) : ListenEntry e :=
  clean e (List.mem_of_getElem? h)

/-- Split `h : (tr ++ [a, b, c])[i]? = some e` into `e` in `tr` (`hp : tr[i]? = some e`) or
`e` one of `a`, `b`, `c` (`hp : e = a` ...), and close the places where `e` cannot be: an
entry no listener logs in `tr`, a constructor other than the new entry's. -/
macro "split3" h:ident "using" c:term : tactic => `(tactic| (
  rcases get3 $h with ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
  first
  | (have hle := listen_get $c hp; simp [ListenEntry, UserCall.isSetting] at hle; done)
  | (cases hp; done)
  | skip))

/-! ## What a log with no loss, congestion or timer entry gives -/

/-- With no loss detected, no loss episode is open. -/
theorem lossEpisode_fst_none (a : Agreed) (l : List (Entry Message))
    (h : ∀ t y, Entry.lossDetected t y ∉ l) : (lossEpisode a l).1 = none := by
  unfold lossEpisode
  refine foldl_inv (fun acc : Option LossEpisode × Option PrevLossWindow => acc.1 = none) _ _ _ rfl ?_
  rintro ⟨q, e⟩ he ⟨e1, e2⟩ hacc
  have hel : e ∈ l := prefixes_mem he
  simp only at hacc
  subst hacc
  cases e with
  | lossDetected t y => exact absurd hel (h t y)
  | sent x m =>
    cases e2 with
    | none => rfl
    | some w => simp only []; split <;> (try split) <;> rfl
  | received x m =>
    cases e2 with
    | none => rfl
    | some w => simp only []; split <;> rfl
  | timerExpired t => rfl
  | _ => rfl

theorem repairs_false (a : Agreed) (l : List (Entry Message)) (x : Rx)
    (h : ∀ t y, Entry.lossDetected t y ∉ l) : repairs a l x = false := by
  unfold repairs
  rw [lossEpisode_fst_none a l h]

/-- With no congestion record, the log is not in recovery. -/
theorem inRecovery_false (a : Agreed) (l : List (Entry Message))
    (h : ∀ t c, Entry.congestion t c ∉ l) : inRecovery a l = false := by
  unfold inRecovery
  refine foldl_inv (fun acc : Bool => acc = false) _ _ _ rfl ?_
  rintro ⟨q, e⟩ he acc hacc
  have hel : e ∈ l := prefixes_mem he
  subst hacc
  cases e with
  | congestion t c => exact absurd hel (h t c)
  | received x m => simp only []; split <;> rfl
  | timerExpired t => rfl
  | _ => rfl

/-- With no congestion or restart record, there are no congestion variables. -/
theorem congestionNow_none (l : List (Entry Message))
    (hc : ∀ t c, Entry.congestion t c ∉ l) (hi : ∀ t c, Entry.idleRestart t c ∉ l) :
    congestionNow l = none := by
  unfold congestionNow
  rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]
  intro e he
  rw [List.mem_reverse] at he
  cases e with
  | congestion t c => exact absurd he (hc t c)
  | idleRestart t c => exact absurd he (hi t c)
  | _ => rfl

end TcpLayerCookieTrace

import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Log.ProbeTimedOut

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfc

variable {Message : Type}

/-! # Frozen RFC trace and host-log snoc preservation lemmas

Invariant-independent lemmas on `TcpProtoSpec` (`rfc/tcp`), `RfcFormTcp`, and
`RfcFormTcpHost`:
* `endpointTraceUntimed_snoc_send`, `endpointTraceUntimed_snoc_receive`,
  `endpointTraceUntimed_snoc_refused`: appending an accepted `SEND`, accepted
  `RECEIVE`, or refused `SEND`/`RECEIVE` entry preserves both
  `EndpointTraceUntimed` and `NoPendingEndpointObligations`.
* `recReads_snoc_last_nonWire`: appending a non-OPEN, non-addressed `.entry` to
  a record's last incarnation preserves `RecReads`.
* `hostReads_snoc_conn_nonWire`: appending `.conn nm ⟨none, none, .entry e⟩`
  for an existing record preserves `HostReads` (including `EvOk`,
  `IncHostOpenOk`, 4-tuple uniqueness, active-OPEN collision checks, and
  host-wide timestamp monotonicity).
-/

/-! ## Pure list, `proj`, `reactionEnd`, and `inResponse` snoc lemmas -/

theorem takeWhile_append_of_false {α : Type} (p : α → Bool) (l : List α) (x : α)
    (hx : p x = false) :
    (l ++ [x]).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp [List.takeWhile, hx]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile]
    cases hpa : p a
    · rfl
    · simp only [ih]

theorem proj_append (xs ys : List (Entry Message)) :
    proj (xs ++ ys) = proj xs ++ proj ys := by
  unfold proj
  exact List.filterMap_append

theorem proj_snoc_none (tr : List (Entry Message)) (e : Entry Message)
    (he : e.event? = none) :
    proj (tr ++ [e]) = proj tr := by
  rw [proj_append]
  simp [proj, he]

theorem entries_append (xs ys : List (Ev Message)) :
    entries (xs ++ ys) = entries xs ++ entries ys := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp [entries, ih]

theorem entries_snoc_entry (xs : List (Ev Message)) (e : Entry Message) :
    entries (xs ++ [.entry e]) = entries xs ++ [e] := by
  rw [entries_append]; rfl

private theorem length_takeWhile_le {α : Type} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp [List.takeWhile]
  | cons a t ih =>
    simp only [List.takeWhile, List.length_cons]
    cases p a
    · simp
    · simp only [List.length_cons]; omega

theorem reactionEnd_gt (tr : List (Entry Message)) (j : Nat) :
    j < reactionEnd tr j := by
  unfold reactionEnd; dsimp only; omega

theorem reactionEnd_le_length (tr : List (Entry Message)) (j : Nat) (hj : j < tr.length) :
    reactionEnd tr j ≤ tr.length := by
  unfold reactionEnd
  dsimp only
  have htw := length_takeWhile_le Entry.isReaction (tr.drop (j + 1))
  rw [List.length_drop] at htw
  omega

theorem reactionEnd_snoc_nonReaction (tr : List (Entry Message)) (e : Entry Message)
    (j : Nat) (hj : j < tr.length) (hnr : e.isReaction = false) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  have hdrop : (tr ++ [e]).drop (j + 1) = tr.drop (j + 1) ++ [e] := by
    rw [List.drop_append_of_le_length (by omega)]
  rw [hdrop, takeWhile_append_of_false Entry.isReaction _ e hnr]

theorem inResponse_snoc_of_le (tr : List (Entry Message)) (e : Entry Message)
    (i k : Nat) (hk : k ≤ tr.length) :
    inResponse (tr ++ [e]) i k = inResponse tr i k := by
  unfold inResponse
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h j hj
    have h0 := h j hj
    rw [List.getElem?_append_left (by omega)] at h0
    exact h0
  · intro h j hj
    rw [List.getElem?_append_left (by omega)]
    exact h j hj

theorem range_filter_snoc_lt (n : Nat) (p : Nat → Bool) (hi : Nat)
    (hhi : hi < n) (hp : ∀ k, p k = true → k ≤ hi) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]
  have hfalse : p n = false := by
    cases hpn : p n with
    | false => rfl
    | true =>
      have := hp n hpn
      omega
  simp [hfalse]

theorem maxSmssInRange_snoc_of_lt (tr : List (Entry Message)) (e : Entry Message)
    (lo hi : Nat) (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e]) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  rw [List.length_append, List.length_singleton]
  have hflt : (List.range (tr.length + 1)).filter (fun k => decide (lo < k ∧ k ≤ hi)) =
      (List.range tr.length).filter (fun k => decide (lo < k ∧ k ≤ hi)) :=
    range_filter_snoc_lt tr.length _ hi hhi (fun k hk => (of_decide_eq_true hk).2)
  rw [hflt]
  congr 1
  apply List.filterMap_congr
  intro k hk
  rw [List.mem_filter] at hk
  have hle : k ≤ hi := (of_decide_eq_true hk.2).2
  rw [List.getElem?_append_left (by omega)]

theorem getElem?_snoc_lt {α : Type} {l : List α} {x : α} {k : Nat} (hk : k < l.length) :
    (l ++ [x])[k]? = l[k]? :=
  List.getElem?_append_left hk

theorem take_snoc_of_le {α : Type} {l : List α} {x : α} {k : Nat} (hk : k ≤ l.length) :
    (l ++ [x]).take k = l.take k :=
  List.take_append_of_le_length hk

theorem lt_length_of_getElem?_snoc_ne {α : Type} {l : List α} {x y : α} {k : Nat}
    (h : (l ++ [x])[k]? = some y) (hne : x ≠ y) :
    k < l.length ∧ l[k]? = some y := by
  by_cases hk : k < l.length
  · rw [List.getElem?_append_left hk] at h
    exact ⟨hk, h⟩
  · by_cases heq : k = l.length
    · subst heq
      simp at h
      exact absurd h hne
    · have hgt : (l ++ [x]).length ≤ k := by simp; omega
      rw [List.getElem?_eq_none hgt] at h
      cases h

/-! ## Master snoc theorem for `SEND` / `RECEIVE` / refused `SEND`/`RECEIVE` -/

/-- Predicate characterizing an accepted `SEND`, accepted `RECEIVE`, or refused
`SEND`/`RECEIVE` entry (non-wire, non-reaction, non-OPEN, non-CLOSE, non-ABORT). -/
def IsDataUserEntry (e : Entry Message) : Prop :=
  (∃ t d u p, e = .user t (.send d u p)) ∨
  (∃ t d, e = .user t (.receive d)) ∨
  (∃ t d u p err, e = .refused t (.send d u p) err) ∨
  (∃ t d err, e = .refused t (.receive d) err)

theorem isDataUserEntry_event?_none {e : Entry Message} (h : IsDataUserEntry e) :
    e.event? = none := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

theorem isDataUserEntry_isReaction_false {e : Entry Message} (h : IsDataUserEntry e) :
    e.isReaction = false := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

theorem isDataUserEntry_not_sent {e : Entry Message} (h : IsDataUserEntry e)
    (x : Tx) (m : SendMore) : e ≠ .sent x m := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

theorem isDataUserEntry_not_received {e : Entry Message} (h : IsDataUserEntry e)
    (x : Rx) (m : RecvMore) : e ≠ .received x m := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

theorem isDataUserEntry_not_wire {e : Entry Message} (h : IsDataUserEntry e)
    (ev : Event) : e ≠ .wire ev := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

theorem isDataUserEntry_not_report {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) (r : Report) : e ≠ .report t r := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

theorem isDataUserEntry_not_rtt {e : Entry Message} (h : IsDataUserEntry e)
    (t r : Nat) : e ≠ .rtt t r := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

theorem isDataUserEntry_not_timer {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) : e ≠ .timerExpired t := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

theorem isDataUserEntry_not_probeExpired {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) : e ≠ .probeExpired t := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

theorem isDataUserEntry_not_icmp {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) (ic : IcmpError Message) : e ≠ .icmp t ic := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

theorem isDataUserEntry_not_loss {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) (y : UInt32) : e ≠ .lossDetected t y := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

theorem isDataUserEntry_not_congestion {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) (c : CongestionVars) : e ≠ .congestion t c := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

theorem isDataUserEntry_not_close {e : Entry Message} (h : IsDataUserEntry e)
    (t : Nat) : e ≠ .user t .close := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro h0 <;> cases h0

/-- Appending any `IsDataUserEntry` entry preserves `NoPendingEndpointObligations`. -/
theorem noPending_snoc_dataUser {cookie : Bool}{cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    (he : IsDataUserEntry e)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
    NoPendingEndpointObligations cfg a (tr ++ [e]) reopened (cookie := cookie) := by
  have hnr := isDataUserEntry_isReaction_false he
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, hpe, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x m hi hact
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_received he x m)
    have := h1 i x m hi' hact
    simp; omega
  · intro i t c hi hc
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_wire he _)
    have := h2 i t c hi' hc
    simp; omega
  · intro i x m hi hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_received he x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t, n, hik, hkre, hk, hn⟩ := h3 i x m hi' hact hest hfin uOff hu hu_lt hup
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t, n, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlt hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  · intro i t ic hi hsoft hfl hrep
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_icmp he t ic)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hfl hrep
    have := h4 i t ic hi' hsoft hfl hrep
    simp; omega
  · intro i t hi hlive hph
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_close he t)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t hi' hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · intro i t hi y hy r2 hr2 hreach hpa
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_timer he t)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hy hr2 hreach hpa
    have := h6 i t hi' y hy r2 hr2 hreach hpa
    simp; omega
  · intro i t hi r2 hr2 hreach hpa
    have hlt := hi.expired.elim (fun hi => (lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_timer he t)).1)
      fun hi => (lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_probeExpired he t)).1
    rw [probeTimedOut_append hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hr2 hpa
    rw [take_snoc_of_le (Nat.succ_le_of_lt hlt)] at hreach
    have := hpe i t hi r2 hr2 hreach hpa
    simp; omega
  · intro i t y hi hep
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_loss he t y)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hep ⊢
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := h7 i t y hi' hep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlt hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  · intro i x m hi hrep
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_received he x m)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hrep
    obtain ⟨k, t, c, hik, hkre, hk, hc⟩ := h8 i x m hi' hrep
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t, c, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlt hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  · intro i t y hi
    dsimp only
    intro hcond
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_loss he t y)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := h9 i t y hi' hcond
    have hre_le := reactionEnd_le_length tr i hlt
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr e i hlt hnr]; exact hkre,
      by rw [getElem?_snoc_lt (by omega)]; exact hk, hpc, hcw, hss, hcw2, hss2⟩
  · intro i j s n x m hij hi hj hck hss hso hocc hsampling
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (isDataUserEntry_not_received he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso hocc
    rw [take_snoc_of_le (by omega)] at hocc
    have hsamp := (rttSamplingPossible_append a tr [e] i j hltj).mp hsampling
    obtain ⟨k, hik, hkre, t, r, hk⟩ := h10 i j s n x m hij hi hj' hck hss hso hocc hsamp
    have hre_le := reactionEnd_le_length tr j hltj
    exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr e j hltj hnr]; exact hkre,
      t, r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · intro i t hi hexp
    obtain ⟨hlt, hi'⟩ : i < tr.length ∧
        (tr[i]? = some (.timerExpired t) ∨ tr[i]? = some (.probeExpired t)) := by
      rcases hi with hi | hi
      · obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_timer he t)
        exact ⟨hlt, Or.inl hi'⟩
      · obtain ⟨hlt, hi'⟩ :=
          lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_probeExpired he t)
        exact ⟨hlt, Or.inr hi'⟩
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    have := h11 i t hi' hexp
    simp; omega
  · intro i t hi hexp
    obtain ⟨hlt, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (isDataUserEntry_not_wire he _)
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hexp
    obtain ⟨k, t', hk, hresp⟩ := h12 i t hi' hexp
    have hltk : k < tr.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
      cases hk
    refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
    rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
    · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlt)]; exact hr1,
        by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩

theorem incAt_append_last_snoc (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) (k : Nat) (hk : k < (init.map fun c => c.own).flatten.length + last.own.length) :
    incAt (init ++ [{ last with own := last.own ++ [ev] }]) k =
      (incAt (init ++ [last]) k).map (fun c => if k < (init.map fun d => d.own).flatten.length then c else { last with own := last.own ++ [ev] }) := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hk ⊢
    unfold incAt
    have hlt1 : k < (last.own ++ [ev]).length := by simp; omega
    have hnot0 : ¬ (k < 0) := Nat.not_lt_zero k
    simp only [hk, hlt1, hnot0, ↓reduceIte, Option.map_some]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hk ⊢
    unfold incAt
    by_cases hka : k < a.own.length
    · have hlt : k < a.own.length + (List.map (fun d => d.own) t).flatten.length := by omega
      simp only [hka, hlt, ↓reduceIte, Option.map_some]
    · simp only [hka, ↓reduceIte]
      have hsub := ih (k - a.own.length) (by omega)
      rw [hsub]
      by_cases hlt : k < a.own.length + (List.map (fun d => d.own) t).flatten.length
      · have hlt' : k - a.own.length < (List.map (fun d => d.own) t).flatten.length := by omega
        simp only [hlt, hlt', ↓reduceIte]
      · have hlt' : ¬ (k - a.own.length < (List.map (fun d => d.own) t).flatten.length) := by omega
        simp only [hlt, hlt', ↓reduceIte]

theorem incAt_append_last_tail (init : List (Inc Message)) (last : Inc Message)
    (k : Nat) (hge : ¬ k < (init.map fun c => c.own).flatten.length)
    (hlt : k < (init.map fun c => c.own).flatten.length + last.own.length) :
    incAt (init ++ [last]) k = some last := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hlt ⊢
    unfold incAt
    simp only [hlt, ↓reduceIte]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hge hlt ⊢
    unfold incAt
    have hna : ¬ (k < a.own.length) := by omega
    simp only [hna, ↓reduceIte]
    exact ih (k - a.own.length) (by omega) (by omega)

theorem incAt_append_last_at_end (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) :
    incAt (init ++ [{ last with own := last.own ++ [ev] }])
      ((init.map fun c => c.own).flatten.length + last.own.length) =
    some { last with own := last.own ++ [ev] } := by
  induction init with
  | nil =>
    simp [incAt]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    unfold incAt
    have hge : ¬ (a.own.length + (List.map (fun c => c.own) t).flatten.length + last.own.length < a.own.length) := by omega
    simp only [hge, ↓reduceIte]
    have hsub : a.own.length + (List.map (fun c => c.own) t).flatten.length + last.own.length - a.own.length =
        (List.map (fun c => c.own) t).flatten.length + last.own.length := by omega
    rw [hsub]
    exact ih

theorem current_append_last_snoc_le (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) (k : Nat)
    (hk : k ≤ (init.map fun c => c.own).flatten.length + last.own.length) :
    let cs := init ++ [last]
    let cs' := init ++ [{ last with own := last.own ++ [ev] }]
    (current cs' k).map (fun p => (p.1.pair, p.1.agreed, p.2)) =
    (current cs k).map (fun p => (p.1.pair, p.1.agreed, p.2)) := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hk ⊢
    simp only [current, Option.map_some]
    rw [List.take_append_of_le_length hk]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hk ⊢
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero] at hk ⊢
      unfold current
      by_cases hka : k < a.own.length
      · simp [hka]
      · simp only [hka, ↓reduceIte, current, Option.map_some]
        rw [List.take_append_of_le_length (by omega)]
    | cons b t' =>
      simp only [List.cons_append]
      unfold current
      by_cases hka : k < a.own.length
      · simp [hka]
      · simp only [hka, ↓reduceIte]
        exact ih (k - a.own.length) (by omega)

theorem current_append_last_snoc_end (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) :
    current (init ++ [{ last with own := last.own ++ [ev] }])
      ((init.map fun c => c.own).flatten.length + last.own.length + 1) =
    some ({ last with own := last.own ++ [ev] }, last.carried ++ (last.own ++ [ev])) := by
  induction init with
  | nil =>
    simp [current]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
      unfold current
      have hge : ¬ (a.own.length + last.own.length + 1 < a.own.length) := by omega
      simp only [hge, ↓reduceIte, current]
      have hsub : a.own.length + last.own.length + 1 - a.own.length = (last.own ++ [ev]).length := by simp; omega
      rw [hsub, List.take_length]
    | cons b t' =>
      simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      unfold current
      have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length + 1 < a.own.length) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length + 1 - a.own.length =
          (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length + 1 := by omega
      rw [hsub]
      exact ih

theorem stateOf_append_last_snoc_le (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) (k : Nat) (aw : Option (Lookup.Awaits Address))
    (hk : k ≤ (init.map fun c => c.own).flatten.length + last.own.length) :
    stateOf (init ++ [{ last with own := last.own ++ [ev] }]) k aw =
    stateOf (init ++ [last]) k aw := by
  have hcur := current_append_last_snoc_le init last ev k hk
  dsimp only at hcur
  unfold stateOf
  cases h1 : current (init ++ [{ last with own := last.own ++ [ev] }]) k <;>
    cases h2 : current (init ++ [last]) k
  · rfl
  · rw [h1, h2] at hcur; simp at hcur
  · rw [h1, h2] at hcur; simp at hcur
  · rw [h1, h2] at hcur
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur
    rcases hcur with ⟨hp, ha, hl⟩
    dsimp only
    rw [hp, ha, hl]

private theorem linked_snoc_last {before : Option (Conn Message)} {init : List (Conn Message)}
    {last last' : Conn Message}
    (hlk : Linked before (init ++ [last]))
    (hst : last'.start = last.start)
    (hcar : last'.carried = last.carried) :
    Linked before (init ++ [last']) := by
  induction init generalizing before with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hlk ⊢
      rcases hlk with ⟨⟨hend, hns, hmat⟩, -⟩
      refine ⟨⟨hend, hns.imp (fun h => hst.trans h) (fun ⟨h1, h2⟩ => ⟨h1, hst.trans h2⟩), ?_⟩, trivial⟩
      rw [hst]
      cases h : last.start <;> rw [h] at hmat <;> rw [hcar] <;> exact hmat
    | cons b t' =>
      simp only [List.cons_append] at hlk ⊢
      exact ⟨hlk.1, ih hlk.2⟩

private theorem pairsLinked_snoc_last {init : List (Inc Message)} {last : Inc Message}
    {ev : Ev Message} (hpl : PairsLinked (init ++ [last])) :
    PairsLinked (init ++ [{ last with own := last.own ++ [ev] }]) := by
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hpl ⊢
      refine ⟨?_, trivial⟩
      rcases hpl.1 with hp | ⟨hs, -⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hs, by simp⟩
    | cons b t' =>
      simp only [List.cons_append] at hpl ⊢
      exact ⟨hpl.1, ih hpl.2⟩

private theorem incReopens_snoc_last {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsDataUserEntry e)
    (hre : IncReopens cfgOf secret tolPpm (init ++ [last])) :
    IncReopens cfgOf secret tolPpm (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  have hproto : ({ last with own := last.own ++ [.entry e] } : Inc Message).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isDataUserEntry_event?_none he)]
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hre ⊢
      refine ⟨fun hs net hnet => ?_, trivial⟩
      have := hre.1 hs net hnet
      simpa only [hproto] using this
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hre ⊢
        refine ⟨fun hs net hnet => ?_, ?_⟩
        · have := hre.1 hs net hnet
          unfold resumedOwn at this ⊢
          simp only [List.map_cons, List.map_nil] at this ⊢
          by_cases hres : last.start.isResumed = true
          · simp only [hres, ↓reduceIte] at this ⊢
            rw [entries_snoc_entry, proj_snoc_none _ e (isDataUserEntry_event?_none he)]
            exact this
          · simp only [hres, ↓reduceIte] at this ⊢
            exact this
        · exact ih hre.2
      | cons c t'' =>
        simp only [List.cons_append] at hre ⊢
        exact ⟨hre.1, ih hre.2⟩

/-- Appending an `IsDataUserEntry` entry (with `pair = none`, `opens = none`) to
a record's log and to its last incarnation preserves `RecReads`. -/
theorem recReads_snoc_last_dataUser {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (Tagged Message)}
    {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsDataUserEntry e)
    (hrec : RecReads cfgOf secret tolPpm cfg log (init ++ [last]))
    (htime : ∀ x ∈ log, ∀ tx, x.ev.time = some tx → tx ≤ e.time)
    (hlast_ok : ({ last with own := last.own ++ [.entry e] } : Inc Message).Ok cfgOf secret tolPpm cfg) :
    RecReads cfgOf secret tolPpm cfg (log ++ [⟨none, none, .entry e⟩])
      (init ++ [{ last with own := last.own ++ [.entry e] }]) := by
  rcases hrec with ⟨hfirst, hlink, hpl, hre, hlast_end, hmap, hpw, htag, hall_ok⟩
  have hproto : ({ last with own := last.own ++ [.entry e] } : Inc Message).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_none _ e (isDataUserEntry_event?_none he)]
  have hlen_log : log.length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have := congrArg List.length hmap
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. first is fresh with carried = []
  · obtain ⟨c0, rest, hcs, hf, hc⟩ := hfirst
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      exact ⟨{ last with own := last.own ++ [.entry e] }, [], rfl, hf, hc⟩
    | cons a t =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      exact ⟨a, t ++ [{ last with own := last.own ++ [.entry e] }], rfl, hf, hc⟩
  -- 2. Linked
  · rw [List.map_append, List.map_singleton] at hlink ⊢
    exact linked_snoc_last hlink rfl rfl
  -- 3. PairsLinked
  · exact pairsLinked_snoc_last hpl
  -- 4. IncReopens
  · exact incReopens_snoc_last he hre
  -- 5. last ended → nextStart = .fresh
  · intro c hc hend
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hlast_is : (init ++ [last]).getLast? = some last := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have := hlast_end last hlast_is (by rw [← hproto]; exact hend)
    unfold nextStart at this ⊢
    simpa only [hproto] using this
  -- 6. log.map Tagged.ev = flatten own
  · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hmap ⊢
    rw [hmap, List.append_assoc]
  -- 7. Pairwise time
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    simp only [Ev.time, Option.some.injEq] at htb; subst htb
    exact htime x hx ta hta
  -- 8. TagOk at every k
  · intro k x hk
    by_cases hlt : k < log.length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨c, hinc, htok⟩ := htag k x hk
      have hinc' := incAt_append_last_snoc init last (.entry e) k (by omega)
      rw [hinc] at hinc'
      by_cases hlt_init : k < (init.map fun d => d.own).flatten.length
      · simp only [hlt_init, ↓reduceIte, Option.map_some] at hinc'
        exact ⟨c, hinc', htok⟩
      · simp only [hlt_init, ↓reduceIte, Option.map_some] at hinc'
        have hc_eq : c = last := by
          have := incAt_append_last_tail init last k hlt_init (by omega)
          rw [this] at hinc; exact (Option.some.inj hinc).symm
        rw [hc_eq] at htok
        exact ⟨{ last with own := last.own ++ [.entry e] }, hinc', htok⟩
    · by_cases heq : k = log.length
      · subst heq
        simp at hk; subst hk
        refine ⟨{ last with own := last.own ++ [.entry e] }, ?_, ?_⟩
        · rw [hlen_log]; exact incAt_append_last_at_end init last (.entry e)
        · refine ⟨fun _ h => (by cases h), fun h => ?_, ?_⟩
          · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
          · unfold Fits
            refine ⟨?_, ?_⟩
            · intro _ _ _ h
              rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
            · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
      · have : (log ++ [(⟨none, none, .entry e⟩ : Tagged Message)]).length ≤ k := by
          simp; omega
        rw [List.getElem?_eq_none this] at hk; cases hk
  -- 9. ∀ c ∈ cs', c.Ok
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hall_ok c (List.mem_append_left _ hc)
    · simp only [List.mem_singleton] at hc; subst hc
      exact hlast_ok

/-! ## `HostReads` snoc preservation for `.conn nm ⟨none, none, .entry e⟩` -/

theorem names_append (xs ys : List (HostEv Message)) :
    names (xs ++ ys) = names xs ++ names ys := by
  induction xs with
  | nil => rfl
  | cons a t ih => cases a <;> simp [names, ih]

theorem subLog_append (nm : Nat) (xs ys : List (HostEv Message)) :
    subLog nm (xs ++ ys) = subLog nm xs ++ subLog nm ys := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | conn n x =>
      simp only [List.cons_append, subLog]
      split <;> simp [ih]
    | _ => simp [subLog, ih]

theorem mem_of_mem_subLog {n : Nat} {x : Tagged Message} {l : List (HostEv Message)}
    (hx : x ∈ subLog n l) : HostEv.conn n x ∈ l := by
  induction l with
  | nil => simp [subLog] at hx
  | cons a t ih =>
    cases a with
    | conn m y =>
      simp only [subLog] at hx
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hx)
      · simp only [hmn, ↓reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih hx)
    | _ =>
      simp only [subLog] at hx
      exact List.mem_cons_of_mem _ (ih hx)

theorem awaitsAt_snoc_nonOpen (nm nm0 : Nat) (pre : List (HostEv Message))
    (x : Tagged Message) (hno : x.ev.isOpen = false) :
    awaitsAt nm (pre ++ [.conn nm0 x]) = awaitsAt nm pre := by
  unfold awaitsAt
  rw [subLog_append]
  by_cases heq : nm0 = nm
  · subst heq
    simp [subLog, hno]
  · simp [subLog, heq]

#print axioms noPending_snoc_dataUser
#print axioms recReads_snoc_last_dataUser
end TcpLayerTopDataRfc

import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts
import TcpProtoSpec.Progress

/-!
# A seated cookie connection: the record's log in LISTEN and the two entries after it

A record seated from a SYN cookie (RFC 4987 §3.6) logs, after its log in
LISTEN `tr`, the rebuilt <SYN> and the rebuilt <SYN,ACK> (`tr ++ [R, S]`),
before it takes the <ACK> that confirmed the cookie. This file holds the
index lemmas over `tr ++ [a, b]`, and that the RFC 9293 event rules of a
protocol log hold on each of its prefixes (`validTraceUntimed_take`).
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

variable {Message : Type}

/-! ## Indices of `tr ++ [a, b]` -/

section Index

variable {α : Type}

theorem get2 {tr : List α} {a b e : α} {i : Nat} (h : (tr ++ [a, b])[i]? = some e) :
    (i < tr.length ∧ tr[i]? = some e) ∨ (i = tr.length ∧ e = a) ∨ (i = tr.length + 1 ∧ e = b) := by
  by_cases hi : i < tr.length
  · left
    rw [List.getElem?_append_left hi] at h
    exact ⟨hi, h⟩
  · right
    rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h
    have hlt : i - tr.length < 2 := by
      have := (List.getElem?_eq_some_iff.mp h).1
      simpa using this
    rcases (show i - tr.length = 0 ∨ i - tr.length = 1 by omega) with h0 | h0 <;>
      rw [h0] at h <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at h
    · exact Or.inl ⟨by omega, h.symm⟩
    · exact Or.inr ⟨by omega, h.symm⟩

theorem mem2 {tr : List α} {a b e : α} : e ∈ tr ++ [a, b] ↔ e ∈ tr ∨ e = a ∨ e = b := by
  simp

theorem take2_b (tr : List α) (a b : α) : (tr ++ [a, b]).take (tr.length + 1) = tr ++ [a] := by
  rw [List.take_length_add_append]; rfl

theorem take2_a (tr : List α) (a b : α) : (tr ++ [a, b]).take tr.length = tr := by
  simp

theorem prefixes_append2' (tr : List α) (a b : α) :
    prefixes (tr ++ [a, b]) = prefixes tr ++ [(tr, a), (tr ++ [a], b)] := by
  rw [show tr ++ [a, b] = (tr ++ [a]) ++ [b] by simp, prefixes_snoc', prefixes_snoc']
  simp

/-- A rule checked at each entry after the ones before it holds on
`tr ++ [a, b]` when it held on `tr` and holds at `a` and `b`. -/
theorem prefixRule2 {P : List α × α → Prop} {tr : List α} {a b : α}
    (old : ∀ pe ∈ prefixes tr, P pe) (pa : P (tr, a)) (pb : P (tr ++ [a], b)) :
    ∀ pe ∈ prefixes (tr ++ [a, b]), P pe := by
  intro pe hpe
  rw [prefixes_append2'] at hpe
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with h | rfl | rfl
  exacts [old pe h, pa, pb]

end Index

/-- Split `h : (tr ++ [a, b])[i]? = some e` into `e` in `tr` or `e` one of `a`, `b`, and
close the places where `e` cannot be. -/
macro "split2" h:ident "using" c:term : tactic => `(tactic| (
  rcases get2 $h with ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
  first
  | (have hle := listen_get $c hp; simp [ListenEntry, UserCall.isSetting] at hle; done)
  | (cases hp; done)
  | skip))

/-! ## The two entries -/

section Two

variable {tr : List (Entry Message)} (clean : ∀ e ∈ tr, ListenEntry e)
  (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore)

include clean

theorem noCongestion_take2 (i : Nat) :
    ∀ t c, Entry.congestion t c ∉ (tr ++ [Entry.received r rm, .sent s sm]).take i := by
  intro t c h
  rcases mem2.mp (List.mem_of_mem_take h) with h | h | h
  · exact absurd (clean _ h) (by simp [ListenEntry])
  all_goals cases h

theorem noLoss_take2 (i : Nat) :
    ∀ t z, Entry.lossDetected t z ∉ (tr ++ [Entry.received r rm, .sent s sm]).take i := by
  intro t z h
  rcases mem2.mp (List.mem_of_mem_take h) with h | h | h
  · exact absurd (clean _ h) (by simp [ListenEntry])
  all_goals cases h

end Two

/-! ## The RFC 9293 event rules on a prefix -/

/-- A prefix of a protocol log that meets the untimed event rules meets
them: the rules of `ValidTraceUntimed` are those of `ValidTrace` without the
ACK deadline, and each is kept by cutting the log short as in
`TcpProtoSpec.Progress.validTrace_take`. -/
theorem validTraceUntimed_take {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event} (n : Nat)
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a tr) :
    ValidTraceUntimed cfgOf secret net tolPpm a (tr.take n) := by
  obtain ⟨hports, h1, h2, hcap, h3, h4, htimes, hts, hisn, hcount, hevs⟩ := hv
  have hsub : List.Sublist (tr.take n) tr := List.take_sublist n tr
  have hsplit : tr.take n ++ tr.drop n = tr := List.take_append_drop n tr
  refine ⟨?_, h1, h2, ?_, h3, h4, TcpProtoSpec.Progress.timesOk_take tr n htimes, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact hports x ((hsub.filterMap _).subset hx) y ((hsub.filterMap _).subset hy)
  · intro cap hc
    obtain ⟨hle, hcapb⟩ := hcap cap hc
    have := TcpProtoSpec.Progress.maxWnd_prefix a (tr.drop n) (tr.take n)
    rw [hsplit] at this
    exact ⟨Nat.le_trans this hle, hcapb⟩
  · intro hag h
    have hs : (txs (tr.take n)).Sublist (txs tr) := hsub.filterMap _
    rw [List.any_eq_true] at h
    obtain ⟨t, ht, hq⟩ := h
    have hfull := hts hag (List.any_eq_true.2 ⟨t, hs.subset ht, hq⟩)
    rw [← hsplit] at hfull
    exact TcpProtoSpec.Progress.tsClockOk_prefix _ _ hfull
  · intro h
    apply hisn
    have hs : (ourSyns (tr.take n)).Sublist (ourSyns tr) := ((hsub.filterMap _).map _).filter _
    cases hos : ourSyns tr with
    | nil => rw [hos] at hs; simp_all
    | cons _ _ => rfl
  · constructor
    · intro m
      rw [List.take_take]
      exact hcount.1 (min m n)
    · exact fun _ member => hcount.2 _ (TcpProtoSpec.Progress.withPrefix_take_subset tr n member)
  · exact fun _ member => hevs _ (TcpProtoSpec.Progress.withPrefix_take_subset tr n member)

end TcpLayerCookieTrace

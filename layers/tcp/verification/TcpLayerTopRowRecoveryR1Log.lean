import TcpLayerTopRowRecovery
import TcpLayerTopRowRecoveryR1

/-!
# The log side of the R1 row facts

What the R1 row facts (`TcpLayerTopRowRecoveryR1`) read off the log, and how each reading
carries across appended entries:

* `retransmissionTimeouts` never grows across an entry that is no timer expiry.
* `AdviceSince`: negative advice after the last stream send of a position (the conclusion of
  `R1Advice`). It carries across entries that are no sends and across a send that does not
  occupy the position; a burst that logs negative advice and sends nothing gives it.
* `ReportInStall`: the excessive-retransmission report of the stall (the conclusion of
  `R1Report`). It carries across entries that are no timer expiry and keep the stall
  (`sameR1Stall`), and quiet entries keep the stall.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-! ## The timeout count -/

/-- An entry that is no timer expiry adds no counted timeout. -/
theorem retransmissionTimeouts_snoc_le (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (y : UInt32) (nt : ∀ t, e ≠ .timerExpired t) :
    retransmissionTimeouts a (tr ++ [e]) y ≤ retransmissionTimeouts a tr y := by
  by_cases hr : ∃ r m, e = .received r m
  · obtain ⟨r, m, rfl⟩ := hr
    rw [retransmissionTimeouts_snoc_received]
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
  · rw [retransmissionTimeouts_snoc_other a tr y e nt (fun r m h => hr ⟨r, m, h⟩)]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

/-- Entries that are no timer expiries add no counted timeout. -/
theorem retransmissionTimeouts_append_le (a : Agreed) (tr es : List (Entry Msg)) (y : UInt32)
    (nt : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t) :
    retransmissionTimeouts a (tr ++ es) y ≤ retransmissionTimeouts a tr y := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    exact Nat.le_trans (ih (tr ++ [e]) (fun x hx => nt x (List.mem_cons_of_mem e hx)))
      (retransmissionTimeouts_snoc_le a tr e y (nt e List.mem_cons_self))

/-! ## Negative advice since the last send of a position -/

/-- After the last stream send of `y` in the log there is a negative-advice entry. -/
def AdviceSince (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) : Prop :=
  ∀ i s n, tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true → occupies s.seg y = true →
    (∀ k, i < k → k < tr.length → ∀ w o, tr[k]? = some (.sent w o) →
      streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false) →
    ∃ k t, i < k ∧ k < tr.length ∧ tr[k]? = some (.negativeAdvice t)

private theorem adviceSince_old {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32}
    (h : AdviceSince a tr y) {i : Nat} {s : Tx} {n : SendMore} (hlt : i < tr.length)
    (hi : (tr ++ es)[i]? = some (.sent s n))
    (hss : streamSend a (proj ((tr ++ es).take i)) s.seg = true) (hocc : occupies s.seg y = true)
    (hmid : ∀ k, i < k → k < (tr ++ es).length → ∀ w o, (tr ++ es)[k]? = some (.sent w o) →
      streamSend a (proj ((tr ++ es).take k)) w.seg = true → occupies w.seg y = false) :
    ∃ k t, i < k ∧ k < (tr ++ es).length ∧ (tr ++ es)[k]? = some (.negativeAdvice t) := by
  rw [List.getElem?_append_left hlt] at hi
  rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hss
  obtain ⟨k, t, hik, hk, hadv⟩ := h i s n hi hss hocc (fun k hik hk w o hw hsw =>
    hmid k hik (by rw [List.length_append]; omega) w o
      (by rw [List.getElem?_append_left hk]; exact hw)
      (by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hsw))
  exact ⟨k, t, hik, by rw [List.length_append]; omega,
    by rw [List.getElem?_append_left hk]; exact hadv⟩

/-- Entries that are no sends keep it. -/
theorem AdviceSince.append_nosend {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32}
    (h : AdviceSince a tr y) (ns : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) :
    AdviceSince a (tr ++ es) y := by
  intro i s n hi hss hocc hmid
  have hlt : i < tr.length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
    exact ns _ (List.mem_of_getElem? hi) s n rfl
  exact adviceSince_old h hlt hi hss hocc hmid

/-- A send that is no stream send of `y` keeps it. -/
theorem AdviceSince.snoc_sent {a : Agreed} {tr : List (Entry Msg)} {y : UInt32} {x : Tx}
    {m : SendMore} (h : AdviceSince a tr y)
    (no : streamSend a (proj tr) x.seg = true → occupies x.seg y = false) :
    AdviceSince a (tr ++ [.sent x m]) y := by
  intro i s n hi hss hocc hmid
  have hle : i < tr.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp hi).1; simpa using this
  by_cases hlt : i < tr.length
  · exact adviceSince_old h hlt hi hss hocc hmid
  · have he : i = tr.length := by omega
    subst he
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
    simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss
    rw [no hss] at hocc
    cases hocc

/-- Entries that send nothing and log negative advice give it. -/
theorem AdviceSince.of_advice {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32} {t : Nat}
    (ns : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) (adv : Entry.negativeAdvice t ∈ es) :
    AdviceSince a (tr ++ es) y := by
  intro i s n hi _ _ _
  have hlt : i < tr.length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
    exact ns _ (List.mem_of_getElem? hi) s n rfl
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp adv
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨tr.length + k, t, by omega, by rw [List.length_append]; omega, ?_⟩
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact hk

/-- No stream send of `y` in the log: nothing to follow. -/
theorem AdviceSince.of_unsent {a : Agreed} {tr : List (Entry Msg)} {y : UInt32}
    (h : ∀ i s n, tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true → occupies s.seg y = false) :
    AdviceSince a tr y :=
  fun i s n hi hss hocc _ => by rw [h i s n hi hss] at hocc; cases hocc

/-! ## The stall -/

theorem sameR1Stall_lt {a : Agreed} {tr : List (Entry Msg)} {y : UInt32} {k j : Nat}
    (h : sameR1Stall a tr y k j) : k < j := h.elim (·.1) (·.1)

/-- A stall running to `j` runs to every earlier index past its start. -/
theorem sameR1Stall_shrink {a : Agreed} {tr : List (Entry Msg)} {y : UInt32} {k j j' : Nat}
    (hk : k < j') (hj : j' ≤ j) (h : sameR1Stall a tr y k j) : sameR1Stall a tr y k j' := by
  rcases h with ⟨_, st, win⟩ | ⟨_, ⟨o, ho, hseq, act⟩, win⟩
  · refine Or.inl ⟨hk, fun l hkl hlj => ?_, fun l r m hkl hlj => win l r m hkl (by omega)⟩
    obtain ⟨h1, h2⟩ := st l hkl (by omega)
    obtain ⟨_, h3⟩ := st j' (by omega) hj
    exact ⟨h1, h2.trans h3.symm⟩
  · exact Or.inr ⟨hk, ⟨o, ho, hseq, fun l hkl hlj => act l hkl (by omega)⟩,
      fun l r m hkl hlj => win l r m hkl (by omega)⟩

private theorem quiet_not_received {e : Entry Msg} (q : Quiet e) : ∀ x m, e ≠ .received x m := by
  intro x m h
  subst h
  rcases q.1 with h | ⟨t, h⟩
  · simp [Entry.event?] at h
  · cases h

/-- Quiet entries keep a stall that runs to the end of the log. -/
theorem sameR1Stall_append_quiet (a : Agreed) (tr es : List (Entry Msg)) (y : UInt32) (k : Nat)
    (q : ∀ e ∈ es, Quiet e) (h : sameR1Stall a tr y k tr.length) :
    sameR1Stall a (tr ++ es) y k (tr ++ es).length := by
  have hlen : (tr ++ es).length = tr.length + es.length := List.length_append
  have takeLate : ∀ l, tr.length ≤ l → (tr ++ es).take l = tr ++ es.take (l - tr.length) := by
    intro l hl
    rw [List.take_append, List.take_of_length_le hl]
  have quietTake : ∀ n, ∀ e ∈ es.take n, Quiet e := fun n e he => q e (List.mem_of_mem_take he)
  have noRx : ∀ l r m, tr.length ≤ l → (tr ++ es)[l]? = some (.received r m) → False := by
    intro l r m hl hget
    rw [List.getElem?_append_right hl] at hget
    exact quiet_not_received (q _ (List.mem_of_getElem? hget)) r m rfl
  rcases h with ⟨hkj, st, win⟩ | ⟨hkj, ⟨o, ho, hseq, act⟩, win⟩
  · refine Or.inl ⟨by omega, fun l hkl hlj => ?_, fun l r m hkl hlj hget => ?_⟩
    · have full : sndState a (proj ((tr ++ es).take (tr ++ es).length)) = sndState a (proj tr) := by
        rw [List.take_length, sndState_append_quiet a tr es q]
      have old := st tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)
      rw [List.take_length] at old
      rw [full]
      by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        obtain ⟨h1, h2⟩ := st l hkl hle
        rw [List.take_length] at h2
        exact ⟨h1, h2⟩
      · rw [takeLate l (by omega), sndState_append_quiet a tr _ (quietTake _)]
        exact ⟨old.1, rfl⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact win l r m hkl hlt hget
      · exact (noRx l r m (by omega) hget).elim
  · have pos : earliestRtoPosition a tr = some y := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).1
      rwa [List.take_length] at this
    have clock : ordinaryRtoStallSince a tr y = some o.time := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).2
      rwa [List.take_length] at this
    refine Or.inr ⟨by omega, ⟨o, ?_, hseq, fun l hkl hlj => ?_⟩, fun l r m hkl hlj hget => ?_⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hkj)]
      exact ho
    · by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        exact act l hkl hle
      · rw [takeLate l (by omega)]
        obtain ⟨p1, p2, _⟩ := rto_append_quiet a tr _ (quietTake (l - tr.length)) y pos
        exact ⟨p1, p2.trans clock⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact win l r m hkl hlt hget
      · exact (noRx l r m (by omega) hget).elim

/-! ## The report of the stall -/

/-- An expiry of the stall of `y` that reached R1 with reports on has the
excessive-retransmission report in the stall. -/
def ReportInStall (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) : Prop :=
  ∀ k₀ t₀, sameR1Stall a tr y k₀ tr.length → tr[k₀]? = some (.timerExpired t₀) →
    reached a (tr.take (k₀ + 1)) y t₀ (thresholds tcpEndpointConfig a (tr.take (k₀ + 1)) y).1 =
      true →
    reportsOn tcpEndpointConfig (tr.take k₀) = true →
    ∃ k t, sameR1Stall a tr y k tr.length ∧
      reached a (tr.take k) y t (thresholds tcpEndpointConfig a (tr.take k) y).1 = true ∧
      tr[k]? = some (.report t .excessiveRetransmission)

/-- Entries that are no timer expiry and keep the stall keep its report. -/
theorem ReportInStall.append {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32}
    (h : ReportInStall a tr y) (nt : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (ext : ∀ k, sameR1Stall a tr y k tr.length →
      sameR1Stall a (tr ++ es) y k (tr ++ es).length) :
    ReportInStall a (tr ++ es) y := by
  intro k₀ t₀ stall timer hit on
  have hlt : k₀ < tr.length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at timer
    exact nt _ (List.mem_of_getElem? timer) t₀ rfl
  have same : (tr ++ es).take tr.length = tr.take tr.length := by simp
  have st0 : sameR1Stall a tr y k₀ tr.length :=
    sameR1Stall_of_take_eq a (tr ++ es) tr y k₀ tr.length same
      (sameR1Stall_shrink hlt (by simp) stall)
  rw [List.getElem?_append_left hlt] at timer
  rw [List.take_append_of_le_length (Nat.succ_le_of_lt hlt)] at hit
  rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at on
  obtain ⟨k, t, st, hr, rep⟩ := h k₀ t₀ st0 timer hit on
  have hk := sameR1Stall_lt st
  exact ⟨k, t, ext k st, by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hr,
    by rw [List.getElem?_append_left hk]; exact rep⟩

/-- Quiet entries keep the stall's report. -/
theorem ReportInStall.append_quiet {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32}
    (h : ReportInStall a tr y) (q : ∀ e ∈ es, Quiet e) : ReportInStall a (tr ++ es) y :=
  h.append (fun e he => (q e he).2.1) (fun k => sameR1Stall_append_quiet a tr es y k q)

/-- No expiry of the log is in the stall: nothing to report. -/
theorem ReportInStall.of_fresh {a : Agreed} {tr : List (Entry Msg)} {y : UInt32}
    (h : ∀ k₀ t₀, tr[k₀]? = some (.timerExpired t₀) → ¬ sameR1Stall a tr y k₀ tr.length) :
    ReportInStall a tr y := fun k₀ t₀ st tm _ _ => absurd st (h k₀ t₀ tm)

#print axioms retransmissionTimeouts_append_le
#print axioms AdviceSince.append_nosend
#print axioms AdviceSince.snoc_sent
#print axioms sameR1Stall_append_quiet
#print axioms ReportInStall.append

end TcpLayerTopRowRecovery

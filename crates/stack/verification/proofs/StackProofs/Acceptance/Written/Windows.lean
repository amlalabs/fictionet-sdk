import StackProofs.Acceptance.Written.Timers

/-! # The rules for the congestion window and for ECN -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses

set_option autoImplicit false

namespace StackAccept.Written

open HeldBack (Msg host key agreed)

variable {steps : List Move} {l : Log} {i : Nat}

theorem SetBeforeNext.at {P : CongestionVars → Prop} (set : SetBeforeNext l i P) {j : Nat} {x : Tx} {m : SendMore} (later : i < j)
    (sent : l[j]? = some (.sent x m)) : ∃ k t c, i < k ∧ k < j ∧ l[k]? = some (.congestion t c) ∧ P c := by
  obtain ⟨k, early, after, c, found, is⟩ := set j (inside sent) later (by rw [sent_at sent]; rfl)
  obtain ⟨t, found⟩ := at_window found
  exact ⟨k, t, c, after, early, found, is⟩

theorem ReducesBeforeNext.at (set : ReducesBeforeNext l i) {j : Nat} {x : Tx} {m : SendMore} (later : i < j)
    (sent : l[j]? = some (.sent x m)) : ∃ k t, i < k ∧ k < j ∧ l[k]? = some (.wire (.cwndReduced t)) := by
  obtain ⟨k, early, after, found⟩ := set j (inside sent) later (by rw [sent_at sent]; rfl)
  simp only [reducedAt, Option.any_eq_true] at found
  obtain ⟨e, at_, is⟩ := found
  split at is <;> first | exact ⟨k, _, after, early, at_⟩ | cases is

theorem Kept.congestion (k : Kept (logOf steps)) :
    CongestionRecordsOk (host key) tcpEndpointConfig.rto exNet agreed (logOf steps) := by
  refine ⟨fun pe mem => ?_, fun i t out up some_ first j x m later sent _ _ => ?_, fun i x m came acks inside_ => ?_,
    fun i t n found => by by_move found⟩
  · obtain ⟨i, found, before⟩ := prefix_at mem
    obtain ⟨_, e⟩ := pe
    cases before
    have at_ := found
    by_move found <;> try trivial
    obtain ⟨step, most, less⟩ := k.steps i (inside at_) _ (window_at at_)
    exact ⟨step, most, fun pc was => .inl (less pc was).1⟩
  · obtain ⟨n, t', c, after, early, found, one, half⟩ :=
      (k.slows i (inside out) ⟨by rw [expired_at out]; rfl, up, some_, first⟩).at later sent
    exact ⟨n, t', c, after, early, found, one, half⟩
  · rw [((k.noRecovery i (inside came)).2.2 x (came_at came)).2 acks] at inside_; cases inside_

theorem Kept.caPerRtt (k : Kept l) : CaPerRttOk agreed l := by
  intro i j s n x m _ _ _ _ _
  refine (Nat.le_of_eq (List.sum_eq_zero fun n mem => ?_)).trans (Nat.zero_le _)
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp mem
  split
  · rename_i t c pc found was
    split
    · exact Nat.sub_eq_zero_of_le (((k.steps n (inside found) c (window_at found)).2.2 pc was).2)
    · rfl
  · rfl

/-- After an ECN-Echo at a window of one segment nothing went, and no timer ran out. -/
theorem Kept.stopped (k : Kept l) {x : Rx} {m : RecvMore} {c : CongestionVars} (came : l[i]? = some (.received x m))
    (ece : x.seg.header.flags.ece = true) (may : ecnMayMark (proj (l.take i)) = true)
    (new : reducedThisWindow agreed (l.take i) = false) (was : congestionNow (l.take i) = some c) (small : c.cwnd ≤ c.smss)
    {j : Nat} (later : i < j) :
    sentAt l j = none ∧ expiredAt l j = none := by
  by_cases short : j < l.length
  swap; · simp [sentAt, expiredAt, List.getElem?_eq_none (Nat.not_lt.mp short)]
  rcases k.echo i (inside came) x (came_at came) ⟨ece, may, new⟩ c was with none_ | ⟨big, -⟩
  · simpa using none_ j short later
  · exact absurd small (Nat.not_le.mpr big)

/-- Only the retransmission timer ends the wait of a host here. -/

theorem hold_ends {t : Nat} (found : ((logOf steps)[i]?.bind Entry.ecnHoldExpiry?) = some t) :
    expiredAt (logOf steps) i = some t := by
  obtain ⟨e, at_, is⟩ := Option.bind_eq_some_iff.mp found
  have here := at_
  by_move at_ <;> cases is
  exact expired_at here

theorem Kept.eceTimer (k : Kept (logOf steps)) : EceTimerOk tcpEndpointConfig.rto agreed (logOf steps) := by
  refine ⟨fun i x m came _ ece may new c was small j s n later sent => ?_,
    fun i x m came _ ece may new c was small j t later hold => ?_⟩
  · have := (k.stopped came ece may new was small later).1
    rw [sent_at sent] at this; cases this
  · have := (k.stopped came ece may new was small later).2
    rw [hold_ends hold] at this; cases this

theorem Kept.ecnResponse (k : Kept l) : EcnResponseOk agreed l := by
  intro i x m pc came _ ece _ may was new j s n later sent _ _
  rcases k.echo i (inside came) x (came_at came) ⟨ece, may, new⟩ pc was with none_ | ⟨-, half⟩
  · have := (none_ j (inside sent) later).1
    rw [sent_at sent] at this; cases this
  · exact half.at later sent

theorem Kept.cwndReduced (k : Kept l) : CwndReducedOk agreed l := by
  refine ⟨fun i t c pc found was less _ marks j x m later sent _ _ _ => ?_, fun i t out _ marks => ?_,
    fun i x m pc came _ ece _ may _ was small new j s n later sent => ?_, fun i t found => ?_⟩
  · exact ((k.reduces i (inside found) marks).2 c (window_at found) pc was less.1).at later sent
  · have := (k.reduces i (inside out) marks).1
    rw [expired_at out] at this; cases this
  · have := (k.stopped came ece may new was small later).1
    rw [sent_at sent] at this; cases this
  · obtain ⟨some_, real, c, set, pc, was, less⟩ := k.reduced i (inside found) (by simp [reducedAt, found])
    obtain ⟨t', set⟩ := at_window set
    exact ⟨i - 1, by omega, fun n after before => by omega, .inl ⟨t', c, pc, set, was, less, real⟩⟩

theorem Kept.windowUpdate (k : Kept l) : WindowUpdateBackedOk agreed l := by
  intro i x m sent p bare update none_
  exact absurd none_ (k.updates i (inside sent) x (sent_at sent) bare update)

theorem Kept.lossRecovery (k : Kept (logOf steps)) : LossRecoveryOk agreed (logOf steps) tcpEndpointConfig.rto := by
  have no {i : Nat} {x : Rx} {m : RecvMore} (came : (logOf steps)[i]? = some (.received x m))
      (lost : repairs agreed ((logOf steps).take i) x = true) : False := by
    rw [((k.noRecovery i (inside came)).2.2 x (came_at came)).1] at lost; cases lost
  refine ⟨fun i t y found => by by_move found, ?_, fun _ _ _ came lost => (no came lost).elim,
    fun _ _ _ came lost => (no came lost).elim, fun _ _ _ _ _ _ came lost => (no came lost).elim,
    fun i t y found => by by_move found, fun i s n e r sent _ lost => ?_⟩
  · exact List.all_eq_true.mpr fun i mem => (k.noRecovery i (List.mem_range.mp mem)).2.1
  · rw [(k.noRecovery i (inside sent)).1] at lost; cases lost

end StackAccept.Written

import DhcpClientSteps

/-! # Room, held outputs and the due timer

The translated client's room (`output_room`, `room`), its count of held
outputs (`queued`) and its choice of the due timer (`timer`), each against
the spec: `ClientOutputRoom`, `ClientRoom`, the output queue, and
`timerKind`, for every state `Related` to a spec state. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- The spec's timer kinds. -/
def timerKind : Timer → DhcpEngineSpec.TimerKind
  | .Expire => .expire
  | .CandidateExpire => .candidateExpire
  | .Rebind => .rebind
  | .Renew => .renew
  | .Choose => .choose
  | .Start => .start
  | .Retry => .retry
  | .GiveUp => .giveUp

theorem reached_spec (now : U64) (t : Option U64) :
    reached now t = ok (DhcpEngineSpec.reached now.val (t.map (·.val))) := by
  cases t with
  | none => rfl
  | some x =>
    simp only [reached, DhcpEngineSpec.reached, Option.map_some, Option.any_some]
    congr 1

/-- The first `n` rows of a list whose first `n` entries are all present
give `n` items. -/
theorem take_filterMap_length {α : Type} :
    ∀ (l : List (Option α)) (n : Nat) (hn : n ≤ l.length),
      (∀ i (h : i < n), (l[i]'(Nat.lt_of_lt_of_le h hn)).isSome) →
        ((l.take n).filterMap id).length = n := by
  intro l
  induction l with
  | nil => intro n hn _; simp at hn; subst hn; rfl
  | cons x l ih =>
    intro n hn hs
    cases n with
    | zero => rfl
    | succ n =>
      have hx : x.isSome := hs 0 (by omega)
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp hx
      simp only [List.take_succ_cons, List.filterMap_cons, id, List.length_cons]
      congr 1
      exact ih n (by simp at hn; omega) (fun i h => hs (i + 1) (by omega))

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig}

theorem offers_length {s : Client B OFFERS OUT} (rows : OfferRows s) :
    (offers s).length = s.offer_count.val := by
  unfold offers
  have hn : s.offer_count.val ≤ s.offers.val.length := by rw [s.offers.property]; exact rows.1
  exact take_filterMap_length _ _ hn (fun i h => (rows.2 i (by have := rows.1; omega)).1 h)

/-- `ClientOutputRoom`. -/
theorem output_room_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) :
    Client.output_room inst cl s = ok (decide (DhcpEngineSpec.ClientOutputRoom c a)) := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec s.outputs xs hq
  by_cases h6 : 6 ≤ OUT.val
  · have hge : OUT ≥ 6#usize := by scalar_tac
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.sub_spec (x := OUT) (y := 6#usize) (by scalar_tac))
    simp only [Client.output_room, hge, ↓reduceIte, hn, hm, bind_ok,
      DhcpEngineSpec.ClientOutputRoom, view, List.length_map, h.fixed.config.outputCapacity,
      ok.injEq]
    apply decide_eq_decide.mpr
    have h6' : (6#usize).val = 6 := by scalar_tac
    rw [UScalar.le_equiv, hmv.1, ← hnv, h6']
    omega
  · have hlt : ¬ OUT ≥ 6#usize := by scalar_tac
    simp only [Client.output_room, hlt, ↓reduceIte, DhcpEngineSpec.ClientOutputRoom, view,
      List.length_map, h.fixed.config.outputCapacity, ok.injEq]
    symm
    simp only [decide_eq_false_iff_not]
    omega

/-- `ClientRoom`. -/
theorem room_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) :
    Client.room inst cl s = ok (decide (DhcpEngineSpec.ClientRoom c a)) := by
  have ho := output_room_spec (inst := inst) (cl := cl) h
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen := offers_length h.rows
  unfold Client.room
  rw [ho]
  simp only [bind_ok, DhcpEngineSpec.ClientRoom]
  by_cases hr : DhcpEngineSpec.ClientOutputRoom c (view msg s xs)
  · simp only [hr, decide_true, ↓reduceIte, true_and]
    cases hp : s.phase <;>
      simp [view, phase, hp, h.fixed.config.offerCapacity, hlen, UScalar.lt_equiv]
  · simp [hr]

/-- The count of held outputs is the spec queue's length, so the client
holds an output exactly when the spec does. -/
theorem queued_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) :
    ∃ n, Client.queued inst cl s = ok n ∧ n.val = a.outputs.length := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec s.outputs xs hq
  exact ⟨n, hn, by simp [view, hnv]⟩

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- `timerKind`: the due timer, with expiry first. -/
theorem timer_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hstart : s.started_at.val ≤ limit) :
    ∃ t, Client.timer inst cl s = ok t ∧ t.map timerKind = DhcpEngineSpec.timerKind c a := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen := offers_length h.rows
  have hatt := h.fixed.config.requestAttempts
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.started_at) (y := 60000#u64)
    (by unfold limit at hstart; scalar_tac))
  have hempty : ((offers s).map fun o => msg o.message).isEmpty =
      decide (s.offer_count.val = 0) := by
    rw [List.isEmpty_map, ← hlen]
    cases offers s <;> simp
  unfold Client.timer Client.timer_after_expiry Client.retry_timer Client.retry_or_give_up
  simp only [reached_spec, bind_ok]
  cases hl : s.lease with
  | none =>
    cases hc : s.candidate with
    | none =>
      cases hp : s.phase <;>
        simp [DhcpEngineSpec.timerKind, view, phase, hl, hc, hp, hi, hiv, hempty, hatt,
          UScalar.le_equiv, UScalar.lt_equiv, timerKind] <;>
        split_ifs <;> simp_all [timerKind] <;> omega
    | some k =>
      cases hp : s.phase <;>
        simp [DhcpEngineSpec.timerKind, view, phase, hl, hc, hp, hi, hiv, hempty, hatt,
          UScalar.le_equiv, UScalar.lt_equiv, timerKind, lease] <;>
        split_ifs <;> simp_all [timerKind] <;> omega
  | some l =>
    cases hc : s.candidate with
    | none =>
      cases hp : s.phase <;>
        simp [DhcpEngineSpec.timerKind, view, phase, hl, hc, hp, hi, hiv, hempty, hatt,
          UScalar.le_equiv, UScalar.lt_equiv, timerKind, lease] <;>
        split_ifs <;> simp_all [timerKind] <;> omega
    | some k =>
      cases hp : s.phase <;>
        simp [DhcpEngineSpec.timerKind, view, phase, hl, hc, hp, hi, hiv, hempty, hatt,
          UScalar.le_equiv, UScalar.lt_equiv, timerKind, lease] <;>
        split_ifs <;> simp_all [timerKind] <;> omega

end Client

end DhcpClient

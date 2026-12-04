import RfcFormTcpReading
import TcpProtoSpec.ResetProgress
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common

/-! # Times of a log's protocol events

The protocol log of an endpoint log (`proj`) holds no event later than the
entries it comes from. The return to TIME-WAIT reads two of these bounds for
the TIME-WAIT log: its arrivals (`rxs`) and its last keep-alive
(`lastKeepAliveTime`) are no later than any bound on the log's entries.

* `entry_event_time`: an entry and the protocol event it projects to share a time.
* `proj_time_le`: a bound on a log's entries bounds its protocol events.
* `rxs_dropLast_time_le`, `lastKeepAliveTime_dropLast_le`: the two bounds the
  restore step takes, for the protocol log without its last event.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvArmListenTimes

theorem entry_event_time {M : Type} (e : Entry M) (ev : Event) (h : e.event? = some ev) :
    e.time = ev.time := by
  cases e with
  | user t c =>
    cases c <;> simp [Entry.event?] at h
    subst h; rfl
  | wire w => simp [Entry.event?] at h; subst h; rfl
  | sent x _ => simp [Entry.event?] at h; subst h; rfl
  | received r _ => simp [Entry.event?] at h; subst h; rfl
  | _ => simp [Entry.event?] at h

theorem proj_time_le {M : Type} {es : List (Entry M)} {B : Nat}
    (hB : ∀ e ∈ es, e.time ≤ B) : ∀ ev ∈ proj es, ev.time ≤ B := by
  intro ev hev
  obtain ⟨e, he, hev'⟩ := List.mem_filterMap.mp hev
  rw [← entry_event_time e ev hev']
  exact hB e he

theorem rxs_dropLast_time_le {p : List Event} {B : Nat} (hB : ∀ ev ∈ p, ev.time ≤ B) :
    ∀ r ∈ rxs p.dropLast, r.t ≤ B := by
  intro r hr
  obtain ⟨ev, hev, hrx⟩ := List.mem_filterMap.mp hr
  cases ev <;> simp [Event.rx?] at hrx
  subst hrx
  exact hB _ ((List.dropLast_sublist p).subset hev)

/-- The keep-alive time `lastKeepAliveTime` names is a segment's in the log. -/
theorem lastKeepAliveTime_sent {a : Agreed} {p : List Event} {t0 : Nat}
    (h : lastKeepAliveTime a p = some t0) : ∃ x : Tx, Event.sent x ∈ p ∧ x.t = t0 := by
  have hgen : ∀ (xs : List (List Event × Event)) (acc : Option Nat),
      (xs.foldl (fun t pe => match pe.2 with
        | .sent x => if keepAliveForm (sndState a pe.1) x.seg then some x.t else t
        | .received r => if r.d.action == .process then none else t
        | _ => t) acc) = some t0 →
      acc = some t0 ∨ ∃ pe ∈ xs, ∃ x : Tx, pe.2 = Event.sent x ∧ x.t = t0 := by
    intro xs
    induction xs with
    | nil => intro acc hf; exact Or.inl hf
    | cons hd tl ih =>
      intro acc hf
      simp only [List.foldl_cons] at hf
      rcases ih _ hf with hacc | ⟨pe, hpe, x, hx, hxt⟩
      · cases hhd : hd.2 with
        | sent x =>
          rw [hhd] at hacc
          dsimp only at hacc
          split at hacc
          · exact Or.inr ⟨hd, List.mem_cons_self, x, hhd, Option.some.inj hacc⟩
          · exact Or.inl hacc
        | received r =>
          rw [hhd] at hacc
          dsimp only at hacc
          split at hacc
          · cases hacc
          · exact Or.inl hacc
        | _ => rw [hhd] at hacc; exact Or.inl hacc
      · exact Or.inr ⟨pe, List.mem_cons_of_mem _ hpe, x, hx, hxt⟩
  unfold lastKeepAliveTime at h
  rcases hgen _ none h with h0 | ⟨pe, hpe, x, hx, hxt⟩
  · cases h0
  · obtain ⟨rest, hsplit⟩ := TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split hpe
    refine ⟨x, ?_, hxt⟩
    rw [hsplit, hx]
    simp

theorem lastKeepAliveTime_dropLast_le {a : Agreed} {p : List Event} {B : Nat}
    (hB : ∀ ev ∈ p, ev.time ≤ B) :
    ∀ t0, lastKeepAliveTime a p.dropLast = some t0 → t0 ≤ B := by
  intro t0 h
  obtain ⟨x, hx, rfl⟩ := lastKeepAliveTime_sent h
  exact hB _ ((List.dropLast_sublist p).subset hx)

end TcpLayerTopHandshakeSynRecvArmListenTimes

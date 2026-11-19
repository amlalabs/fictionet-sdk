import TcpEngineRefines.Rel

/-! # The send side after new sequence space is sent

`send_fin` and `dispatch` append one entry to the retransmission queue at
SND.NXT and move SND.NXT past it. Two facts of `Body` follow for the new
TCB, with no change to the engine's scoreboard or ranges:

- `boardView_extend`: the scoreboard still holds the spec's ranges in
  flight. The new positions carry no SACK bit (every bit set is a position
  of the old flight, which the new flight's span keeps apart modulo the
  board's size) and no current range covers them (every range ends at or
  before the old SND.NXT, `SendReach.Side.sackRange`).
- `packed_append`: an entry appended where the packed text ends keeps the
  queue packed, when no entry of the old queue carries a FIN.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-- The ranges in flight do not change when SND.NXT moves past every
range's end. -/
theorem currentBoard_extend {t u : TcpSpec.Tcb} (una : u.sndUna = t.sndUna)
    (sacks : u.peerSacks = t.peerSacks) (grows : t.sndNext ≤ u.sndNext)
    (range : ∀ x ∈ t.peerSacks, x.2 ≤ t.sndNext) :
    TcpSpec.currentBoard u = TcpSpec.currentBoard t := by
  unfold TcpSpec.currentBoard
  rw [sacks, una]
  apply List.filter_congr
  intro x hx
  have := range x hx
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨h1, -⟩; exact ⟨h1, this⟩
  · rintro ⟨h1, -⟩; exact ⟨h1, by omega⟩

/-- RFC 6675 section 3: the scoreboard after SND.NXT moves from
`t.sndNext` to `u.sndNext` with SND.UNA and the reported ranges kept. -/
theorem boardView_extend {Wd : Usize} {b : send.Scoreboard Wd} {t u : TcpSpec.Tcb}
    (v : BoardView b t) (una : u.sndUna = t.sndUna) (sacks : u.peerSacks = t.peerSacks)
    (grows : t.sndNext ≤ u.sndNext) (range : ∀ x ∈ t.peerSacks, x.2 ≤ t.sndNext)
    (span : u.sndNext - u.sndUna ≤ 64 * Wd.val) : BoardView b u := by
  have cb := currentBoard_extend una sacks grows range
  refine ⟨v.words, span, una ▸ v.una, ?_, ?_, v.count⟩
  · intro p lo hi
    rw [cb]
    by_cases old : (p : Int) < t.sndNext
    · exact v.marked p (una ▸ lo) old
    · -- A new position: no bit, no range.
      have notCovered : ¬ covered (TcpSpec.currentBoard t) p := by
        rintro ⟨x, hx, -, hp⟩
        have hx' := (List.mem_filter.mp hx).1
        have := range x hx'
        omega
      have noBit : boardBit b.words.val (64 * Wd.val) p = false := by
        cases hb : boardBit b.words.val (64 * Wd.val) p
        · rfl
        · exfalso
          have npos : 0 < 64 * Wd.val := by omega
          obtain ⟨q, ql, qh, qm⟩ := v.clear (p % (64 * Wd.val)) (Nat.mod_lt _ npos) hb
          have qp : q < p := by omega
          have dvd : 64 * Wd.val ∣ p - q :=
            Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq qm.symm)
          have := Nat.le_of_dvd (by omega) dvd
          omega
      rw [noBit]
      simp only [Bool.false_eq_true, false_iff]
      exact notCovered
  · intro i hi hb
    obtain ⟨q, ql, qh, qm⟩ := v.clear i hi hb
    exact ⟨q, una ▸ ql, by omega, qm⟩

/-- No entry of the queue carries a FIN. -/
def NoFin (l : List TcpSpec.Sent) : Prop := ∀ x ∈ l, x.fin = false

theorem noFin_of_count {l : List TcpSpec.Sent} (h : TcpSpec.SendReach.finCount l = 0) :
    NoFin l := by
  intro x hx
  unfold TcpSpec.SendReach.finCount at h
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  simpa using h x hx

/-- An entry appended where the packed text ends keeps the queue packed,
when no earlier entry carries a FIN (RFC 9293 sections 3.3.1 and 3.8.1). -/
theorem packed_append : ∀ (b : Int) (l : List TcpSpec.Sent) (s : TcpSpec.Sent),
    Packed b l → NoFin l →
    s.start + (if s.syn then 1 else 0) = b + ((l.flatMap (·.data)).length : Int) →
    Packed b (l ++ [s])
  | b, [], s, _, _, at_ => by
    simp only [List.flatMap_nil, List.length_nil, Nat.cast_zero, add_zero] at at_
    exact ⟨at_, fun h => absurd rfl h, trivial⟩
  | b, x :: rest, s, ⟨hx, _, hrest⟩, nf, at_ => by
    refine ⟨hx, fun _ => nf x (List.mem_cons_self ..), ?_⟩
    apply packed_append _ rest s hrest (fun y hy => nf y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, Nat.cast_add] at at_
    rw [at_]; ring

#print axioms boardView_extend
#print axioms packed_append

end TcpEngineRefines

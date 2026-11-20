import TcpEngineRefines.Send.SackBlocks

/-! # Recording the reported blocks (RFC 6675 section 3)

`ack_advance` marks each block `sack_blocks` read (`Scoreboard::add`, the
loop `ack_advance_loop`); the spec records them in its ranges
(`recordSacks`, a fold of `addBlock` over `currentBoard`).

- `boardView_current`: the scoreboard's view is the same for the ranges
  `currentBoard` keeps (the filter is idempotent), and those end at or
  below SND.NXT, which `boardView_add` asks of the ranges it extends
  (Astra 23:07 hint 3: normalize at entry).
- `add_loop_spec`, `add_blocks_spec`: the loop marks the blocks in order
  and the view follows the fold, ending at
  `recordSacks (currentBoard t) blocks`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- `currentBoard` keeps what it kept. -/
theorem currentBoard_current (t : TcpSpec.Tcb) :
    TcpSpec.currentBoard { t with peerSacks := TcpSpec.currentBoard t } = TcpSpec.currentBoard t := by
  unfold TcpSpec.currentBoard
  simp only [List.filter_filter, Bool.and_self]

/-- The view over the ranges `currentBoard` keeps, which end at or below
SND.NXT. -/
theorem boardView_current {Wd : Usize} {b : send.Scoreboard Wd} {t : TcpSpec.Tcb}
    (bv : BoardView b t) : BoardView b { t with peerSacks := TcpSpec.currentBoard t } ∧
      ∀ x ∈ TcpSpec.currentBoard t, x.2 ≤ t.sndNext := by
  refine ⟨⟨bv.words, bv.span, bv.una, fun p p1 p2 => ?_, bv.clear, bv.count⟩, fun x hx => ?_⟩
  · rw [currentBoard_current]; exact bv.marked p p1 p2
  · unfold TcpSpec.currentBoard at hx
    have := (List.mem_filter.mp hx).2
    simp only [decide_eq_true_eq] at this
    exact this.2

/-- One step of `recordSacks`.
-/
def addStep (acc : List (Int × Int)) (b : Int × Int) : List (Int × Int) := TcpSpec.addBlock b acc

/-- The loop of `ack_advance` from block `i` on: each block, inside the
flight, is marked, and the view follows `addBlock` over the rest. -/
theorem add_loop_spec {Wd : Usize} (hW : 0 < Wd.val) (blocks : Array (U64 × U64) 4#usize)
    (count : Usize) (hc : count.val ≤ 4) (L : List (Int × Int))
    (hL : (blocks.val.take count.val).map blockVal = L) :
    ∀ (d : Nat) (i : Usize) (sb : send.Scoreboard Wd) (u : TcpSpec.Tcb),
      count.val - i.val = d → i.val ≤ count.val →
      (∀ b ∈ L, u.sndUna ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ u.sndNext) →
      BoardView sb u → (∀ x ∈ u.peerSacks, x.2 ≤ u.sndNext) →
      u.sndNext - u.sndUna < 2 ^ 63 →
      ∃ sb', rules.TcpConnection.ack_advance_loop sb blocks count i = ok sb' ∧
        BoardView sb' { u with peerSacks := (L.drop i.val).foldl addStep u.peerSacks } := by
  have hlen : L.length = count.val := by
    rw [← hL]; simp; omega
  intro d
  induction d with
  | zero =>
    intro i sb u hd hle inside bv ends flight
    have e : i.val = count.val := by omega
    refine ⟨sb, ?_, ?_⟩
    · unfold rules.TcpConnection.ack_advance_loop
      have : ¬ i < count := by intro c; have : i.val < count.val := c; omega
      simp only [this, ↓reduceIte]
    · rw [e, ← hlen, List.drop_length, List.foldl_nil]
      exact bv
  | succ d ih =>
    intro i sb u hd hle inside bv ends flight
    have hi : i.val < count.val := by omega
    have hil : i.val < blocks.val.length := by simp; omega
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec blocks i (by simp; omega))
    have hLi : L[i.val]'(by omega) = blockVal x := by
      subst hL
      simp only [List.getElem_map, List.getElem_take]
      rw [hxv]
    have mem : blockVal x ∈ L := by rw [← hLi]; exact List.getElem_mem _
    obtain ⟨b1, b2, b3⟩ := inside _ mem
    simp only [blockVal] at b1 b2 b3
    obtain ⟨sb1, hsb1, bv1⟩ := boardView_add bv hW ends x.1 x.2 b1 (by omega) b3 flight
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have i1v : i1.val = i.val + 1 := by rw [hi1v]; rfl
    let u1 : TcpSpec.Tcb := { u with peerSacks := TcpSpec.addBlock (x.1.val, x.2.val) u.peerSacks }
    obtain ⟨sb', run, bv'⟩ := ih i1 sb1 u1 (by omega) (by omega) inside bv1
      (addBlock_ends _ u.sndNext b3 u.peerSacks ends) flight
    refine ⟨sb', ?_, ?_⟩
    · unfold rules.TcpConnection.ack_advance_loop
      have go : i < count := hi
      simp only [go, ↓reduceIte, hx, hi1, bind_ok]
      show (do let s1 ← sb.add x.1 x.2; rules.TcpConnection.ack_advance_loop s1 blocks count i1) = ok sb'
      simp only [hsb1, bind_ok]
      exact run
    · have hd : L.drop i.val = blockVal x :: L.drop (i.val + 1) := by
        rw [← hLi]; exact List.drop_eq_getElem_cons (by omega)
      rw [hd, List.foldl_cons]
      rw [i1v] at bv'
      exact bv'

/-- RFC 6675 section 3: marking the blocks `sack_blocks` read gives the
view of the spec's recorded ranges `recordSacks (currentBoard t) blocks`. -/
theorem add_blocks_spec {Wd : Usize} (hW : 0 < Wd.val) {sb : send.Scoreboard Wd}
    {t : TcpSpec.Tcb} (bv : BoardView sb t) (blocks : Array (U64 × U64) 4#usize)
    (count : Usize) (hc : count.val ≤ 4) (L : List (Int × Int))
    (hL : (blocks.val.take count.val).map blockVal = L)
    (inside : ∀ b ∈ L, t.sndUna ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ t.sndNext)
    (flight : t.sndNext - t.sndUna < 2 ^ 63) :
    ∃ sb', rules.TcpConnection.ack_advance_loop sb blocks count 0#usize = ok sb' ∧
      BoardView sb' { t with peerSacks := TcpSpec.recordSacks (TcpSpec.currentBoard t) L } := by
  obtain ⟨bv0, ends⟩ := boardView_current bv
  obtain ⟨sb', run, bv'⟩ := add_loop_spec hW blocks count hc L hL _ 0#usize sb
    { t with peerSacks := TcpSpec.currentBoard t } rfl (by simp) inside bv0 ends flight
  exact ⟨sb', run, bv'⟩

/-- The blocks `peerSackBlocks` keeps lie in the flight and are not empty. -/
theorem peerSackBlocks_inside (t : TcpSpec.Tcb) (p : TcpSpec.Segment) :
    ∀ b ∈ TcpSpec.peerSackBlocks t p, t.sndUna ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ t.sndNext := by
  intro b hb
  unfold TcpSpec.peerSackBlocks at hb
  split at hb
  · simp only [List.mem_flatMap] at hb
    obtain ⟨o, -, ho⟩ := hb
    split at ho
    · have := (List.mem_filter.mp ho).2
      simp only [decide_eq_true_eq] at this
      exact this
    · simp at ho
  · simp at hb

#print axioms add_loop_spec
#print axioms add_blocks_spec
#print axioms peerSackBlocks_inside

end TcpEngineRefines

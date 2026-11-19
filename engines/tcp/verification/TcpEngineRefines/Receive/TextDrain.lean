import TcpEngineRefines.Receive.RetainView
import TcpEngineRefines.Receive.AppendText

/-! # The two branches of `receive_text` against `retainText` and `drain`

RFC 9293 section 3.10.7.4, steps six and seven. `TcpSpec.receiveText`
keeps the segment's text with `retainText` and takes the contiguous part
from RCV.NXT with `drain` (`textDrain` below names that pair). The engine
does it in one of two ways:

- `text_fast`: nothing held and the text reaching RCV.NXT: `append_text`
  copies the contiguous run straight to the ready text. The spec side is
  `fresh_drain`: from an empty held list `retainText` keeps one run from
  RCV.NXT, and `drain` takes all of it.
- `text_general`: otherwise `retain_text` sets the octets and bits of
  `[low, high)` (`retain_view`: the held list is then `retainText`'s, up to
  order) and `Window::drain` takes the run from the next position, with the
  fuel `receiveText` gives it (`drain_count`, `drain_perm`).

Both end in `TextAfter`: the window after the text step is the spec's.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `receiveText`'s `drained`: `drain` over `retainText`, with the fuel the
held FIN (or the held list's length) allows. -/
def textDrain (t : TcpSpec.Tcb) (seg : TcpSpec.Segment) :
    List UInt8 × Int × List (Int × UInt8) :=
  TcpSpec.drain (min (TcpSpec.retainText t seg).length
    ((t.heldFin.getD (t.rcvNext + (TcpSpec.retainText t seg).length) - t.rcvNext).toNat))
    t.rcvNext (TcpSpec.retainText t seg)

/-- The window after `receive_text`'s text step is the spec's after
`textDrain`, and the engine's count is the number of octets taken. -/
structure TextAfter {N WORDS : Usize} (w : receive.Window N WORDS) (t : TcpSpec.Tcb)
    (seg : TcpSpec.Segment) (c : U64) : Prop where
  shape : Shape w
  runs : RunsExact w
  ready : readyList w = t.ready ++ (textDrain t seg).1
  next : nextPos w = (textDrain t seg).2.1
  held : (textDrain t seg).2.2.Perm (heldList w)
  count : c.val = (textDrain t seg).1.length

/-- Where admissible positions end: the honored right edge, or a held FIN
before it. -/
def finEdge (t : TcpSpec.Tcb) : Int :=
  match t.heldFin with
  | none => t.rcvNext + TcpSpec.honoredWindow t
  | some f => min (t.rcvNext + TcpSpec.honoredWindow t) f

/-- The run `drain_run` takes is the text from index `k`. -/
theorem run_take (data : List UInt8) (k c : Nat) (h : k + c ≤ data.length ∨ c = 0) :
    (List.range c).map (fun j => data.getD (k + j) 0) = (data.drop k).take c := by
  rcases h with h | rfl
  case inr => simp
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem _ _ (by omega)]

/-- RFC 9293 section 3.10.7.4 with nothing held and the text reaching
RCV.NXT: `receiveText` takes the `c` octets of the text from RCV.NXT, as
many as fit below `finEdge` and in the free capacity, and holds nothing. -/
theorem fresh_drain (t : TcpSpec.Tcb) (seg : TcpSpec.Segment) (h0 : t.held = [])
    (hs : segStart t seg ≤ t.rcvNext) :
    textDrain t seg =
      ((seg.data.drop (t.rcvNext - segStart t seg).toNat).take
          (min (seg.data.length - (t.rcvNext - segStart t seg).toNat)
            (min (finEdge t - t.rcvNext).toNat (t.receiveCapacity - t.ready.length))),
        t.rcvNext + (min (seg.data.length - (t.rcvNext - segStart t seg).toNat)
            (min (finEdge t - t.rcvNext).toNat (t.receiveCapacity - t.ready.length)) : Nat),
        []) := by
  have hE : ∀ q, t.rcvNext ≤ q →
      ((t.heldFin.any (fun f => decide (f ≤ q))) = false ∧ q < t.rcvNext + TcpSpec.honoredWindow t ↔
        q < finEdge t) := by
    intro q _
    unfold finEdge
    cases t.heldFin with
    | none => simp
    | some f => simp only [Option.any_some, decide_eq_false_iff_not]; omega
  have hr : TcpSpec.retainText t seg = runFrom t.rcvNext seg.data (t.rcvNext - segStart t seg).toNat
      (min (seg.data.length - (t.rcvNext - segStart t seg).toNat)
        (min (finEdge t - t.rcvNext).toNat (t.receiveCapacity - t.ready.length))) := by
    rw [retainText_eq_fold, h0]
    exact fold_fresh t _ _ _ hs hE seg.data
  set k := (t.rcvNext - segStart t seg).toNat with hk
  set c := min (seg.data.length - k)
    (min (finEdge t - t.rcvNext).toNat (t.receiveCapacity - t.ready.length)) with hc
  have hlen : (runFrom t.rcvNext seg.data k c).length = c := by simp [runFrom]
  have hfuel : min c ((t.heldFin.getD (t.rcvNext + c) - t.rcvNext).toNat) = c := by
    have : c ≤ (finEdge t - t.rcvNext).toNat := by rw [hc]; omega
    cases hf : t.heldFin with
    | none => simp
    | some f => simp only [finEdge, hf] at this; simp only [Option.getD_some]; omega
  unfold textDrain
  rw [hr, hlen, hfuel, drain_run seg.data c c t.rcvNext k (le_refl c), run_take]
  rw [hc]; omega

/-- The fast path's count, as arithmetic: `min (high - low) budget` when
`low < high`, else zero, is the length of the run `fresh_drain` takes. -/
theorem fast_count (lowv highv cap len : Nat) (rn st R : Int) (fin : Option Int)
    (hlow : (lowv : Int) = rn + 2 ^ 32) (hs : st ≤ rn)
    (hhigh : (highv : Int) =
      (let m := min (st + len) R
       match fin with
       | none => m
       | some f => min m f) + 2 ^ 32) :
    (if lowv < highv then min (highv - lowv) cap else 0) =
      min (len - (rn - st).toNat)
        (min ((match (generalizing := false) fin with | none => R | some f => min R f) - rn).toNat cap) := by
  cases fin with
  | none => simp only at hhigh ⊢; split <;> omega
  | some f => simp only at hhigh ⊢; split <;> omega

/-- RFC 9293 section 3.10.7.4, the engine's fast path: with nothing held
and the text bounds starting at RCV.NXT, `append_text` leaves the window
the spec's after `receiveText`'s retain and drain. -/
theorem text_fast (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (b : Body W s t) (pf : t.peerFin = false) (p : types.Segment B)
    (f1 : Formed W.view p.payload.first) (f2 : Formed W.view p.payload.second)
    (first low high budget : U64)
    (hfv : (first.val : Int) = segStart t (segment W.view p) + 2 ^ 32)
    (hlv : (low.val : Int) = max (segStart t (segment W.view p)) t.rcvNext + 2 ^ 32)
    (hhv : (high.val : Int) = textHigh t (segment W.view p) + 2 ^ 32)
    (hbv : budget.val = t.receiveCapacity - t.ready.length - t.held.length)
    (h0 : s.window.held_count.val = 0) (hl : low.val = s.tcb.rcv_next.val) :
    ∃ (c : U64) (w' : receive.Window RECV RECV_WORDS),
      rules.Tcp.append_text W.asRef W.asMut W.clone W.services s p first low high budget =
        ok (c, { s with window := w' }) ∧ TextAfter w' t (segment W.view p) c := by
  have wv := b.window
  have sh := wv.shape
  have r := b.tcb
  have hrn : (s.tcb.rcv_next.val : Int) = t.rcvNext + 2 ^ 32 := r.rcvNext
  set seg := segment W.view p with hseg
  have hdata : seg.data = payload W.view p.payload := rfl
  have hheld : t.held = [] := by
    have := wv.held
    rw [heldList_nil _ sh h0] at this
    exact List.Perm.eq_nil this
  have hs : segStart t seg ≤ t.rcvNext := by omega
  have hnext : nextPos s.window = t.rcvNext := by
    have := wv.next; simp only [pf, Bool.false_eq_true, ↓reduceIte, Int.add_zero] at this; exact this
  have hready : t.ready.length = s.window.ready.val := by
    rw [← wv.ready]; simp [readyList]
  have hth : textHigh t seg ≤ segStart t seg + seg.data.length := by
    unfold textHigh; cases t.heldFin <;> dsimp only <;> omega
  have hcap := b.recvFits
  have hlow : (low.val : Int) = t.rcvNext + 2 ^ 32 := by rw [hl]; exact hrn
  have hbud : budget.val = t.receiveCapacity - t.ready.length := by rw [hbv, hheld]; simp
  obtain ⟨c, w', happ, hcv, sh', re', -, -, ry', nx', hl'⟩ := append_text_spec W s p f1 f2 sh
    wv.runs h0 first low high budget (by omega) (by rw [← hdata]; omega)
    (by have := sh.ready_le; rw [hbud, hready]; omega)
  have hfd := fresh_drain t seg hheld hs
  -- The engine's count is the spec's run length.
  have hcount : c.val = min (seg.data.length - (t.rcvNext - segStart t seg).toNat)
      (min (finEdge t - t.rcvNext).toNat (t.receiveCapacity - t.ready.length)) := by
    rw [hcv, hbud]
    exact fast_count _ _ _ _ _ _ _ t.heldFin hlow hs hhv
  have hk : low.val - first.val = (t.rcvNext - segStart t seg).toNat := by omega
  refine ⟨c, w', happ, sh', re', ?_, ?_, ?_, ?_⟩
  · rw [ry', wv.ready, hfd, hk, hcount]; rfl
  · rw [nx', hnext, hfd, hcount]
  · rw [hfd, hl']
  · rw [hfd, hcount]; simp

/-- The held list from `k` slots has at most `k` entries. -/
theorem heldFrom_length_le (n : Nat) (l : List U64) (bytes : List U8) :
    ∀ k base, (heldFrom n l bytes base k).length ≤ k := by
  intro k
  induction k with
  | zero => intro base; simp [heldFrom]
  | succ k ih =>
    intro base
    have := ih (base + 1)
    rw [heldFrom.eq_2]
    by_cases hb : bitOf l (base % n) = true
    · simp only [hb, ↓reduceIte, List.length_cons]; omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; omega

/-- `retain` writes only new positions, which are at or above `low`: the
ready text before `low` is kept. -/
theorem ready_keep {N WORDS : Usize} {w w' : receive.Window N WORDS} {data : List UInt8}
    {low high budget first : Nat} (sh : Shape w) (rd : w'.ready = w.ready) (st : w'.start = w.start)
    (bytes : ∀ q, w.start.val ≤ q → q < w.start.val + N.val →
      octet (w'.bytes.val.getD (q % N.val) 0#u8) =
        if NewPos N.val w.held.val low high budget q = true then data.getD (q - first) 0
        else octet (w.bytes.val.getD (q % N.val) 0#u8))
    (hlow : w.start.val + w.ready.val ≤ low) : readyList w' = readyList w := by
  have hrl := sh.ready_le
  unfold readyList
  rw [rd, st]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  have hn : NewPos N.val w.held.val low high budget (w.start.val + i) = false := by
    unfold NewPos
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and, not_lt]
    left; left; intro h; omega
  rw [bytes (w.start.val + i) (by omega) (by omega), hn]
  rfl

/-- `drain_refines`, with the count returned: the number of octets the
spec's `drain` takes. -/
theorem drain_count {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w)
    (re : RunsExact w) (fuel : U64) :
    ∃ (t : U64) (w' : receive.Window N WORDS),
      receive.Window.drain w fuel = ok (t, w') ∧ Shape w' ∧ RunsExact w' ∧
      readyList w' = readyList w ++ (TcpSpec.drain fuel.val (nextPos w) (heldList w)).1 ∧
      nextPos w' = (TcpSpec.drain fuel.val (nextPos w) (heldList w)).2.1 ∧
      heldList w' = (TcpSpec.drain fuel.val (nextPos w) (heldList w)).2.2 ∧
      t.val = (TcpSpec.drain fuel.val (nextPos w) (heldList w)).1.length := by
  obtain ⟨t, w', h, sh', re', a, b, c⟩ := drain_refines w sh re fuel
  refine ⟨t, w', h, sh', re', a, b, c, ?_⟩
  obtain ⟨t1, w1, r, h1, -, tk, -, -, -⟩ := drain_spec w sh re fuel
  rw [h1] at h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have len := congrArg List.length a
  simp only [readyList, List.length_map, List.length_range, List.length_append] at len
  have tr := tk.ready
  have : ({ w1 with runs := r } : receive.Window N WORDS).ready = w1.ready := rfl
  rw [this] at len
  omega

/-- RFC 9293 section 3.10.7.4, the engine's general path: `retain_text`
over the text bounds, then `Window::drain` with the fuel the held FIN (or
the held count) allows, leave the window the spec's after `receiveText`'s
retain and drain. -/
theorem text_general (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (b : Body W s t) (pos : Positions t) (wf : t.WindowWf) (pf : t.peerFin = false)
    (p : types.Segment B)
    (f1 : Formed W.view p.payload.first) (f2 : Formed W.view p.payload.second)
    (first low high budget : U64)
    (hfv : (first.val : Int) = segStart t (segment W.view p) + 2 ^ 32)
    (hlv : (low.val : Int) = max (segStart t (segment W.view p)) t.rcvNext + 2 ^ 32)
    (hhv : (high.val : Int) = textHigh t (segment W.view p) + 2 ^ 32)
    (hbv : budget.val = t.receiveCapacity - t.ready.length - t.held.length) :
    ∃ (c : U64) (w' : receive.Window RECV RECV_WORDS),
      (do
        let self2 ← rules.Tcp.retain_text W.asRef W.asMut W.clone W.services s p first low high budget
        let held ← receive.Window.impl.held self2.window
        let (o, fin_at) ←
          match self2.tcb.held_fin with
          | none =>
            do
            let fin_at1 ← s.tcb.rcv_next + held
            ok (none, fin_at1)
          | some f => ok (self2.tcb.held_fin, f)
        let i2 ← control.sub0 fin_at s.tcb.rcv_next
        let fuel ← control.min64 held i2
        let (drained1, w) ← receive.Window.drain self2.window fuel
        ok ({ self2 with tcb := { self2.tcb with held_fin := o }, window := w }, drained1)) =
        ok ({ s with window := w' }, c) ∧ TextAfter w' t (segment W.view p) c := by
  have wv := b.window
  have sh := wv.shape
  have r := b.tcb
  have hrn : (s.tcb.rcv_next.val : Int) = t.rcvNext + 2 ^ 32 := r.rcvNext
  set seg := segment W.view p with hseg
  have hdata : seg.data = payload W.view p.payload := rfl
  have hnext : nextPos s.window = t.rcvNext := by
    have := wv.next; simp only [pf, Bool.false_eq_true, ↓reduceIte, Int.add_zero] at this; exact this
  have hready : t.ready.length = s.window.ready.val := by
    rw [← wv.ready]; simp [readyList]
  have hheld : t.held.length = s.window.held_count.val := by
    rw [wv.held.length_eq, heldList_length _ sh]
  have hsr : ((s.window.start.val + s.window.ready.val : Nat) : Int) = t.rcvNext + 2 ^ 32 := by
    rw [← hnext]; unfold nextPos; ring
  have hth : textHigh t seg ≤ segStart t seg + seg.data.length ∧
      textHigh t seg ≤ t.rcvNext + TcpSpec.honoredWindow t := by
    unfold textHigh; cases t.heldFin <;> dsimp only <;> constructor <;> omega
  obtain ⟨-, -, fits, heldWf⟩ := wf
  have hfits : t.ready.length + TcpSpec.honoredWindow t ≤ t.receiveCapacity := fits
  have hcap := b.recvFits
  have hrl := sh.ready_le
  have hcapv : t.receiveCapacity = s.tcb.receive_capacity.val := r.receiveCapacity.symm
  -- `retain_text` over the bounds.
  obtain ⟨w2, hret, sh2, re2, st2, rd2, bits2, bytes2⟩ := retain_text_spec W s p f1 f2 sh wv.runs
    first low high budget (by omega) (by omega) (by omega) (by rw [← hdata]; omega)
    (by rw [hbv, hcapv, hready, hheld])
  have perm := retain_view s.window w2 t seg sh wv.held hnext first.val low.val high.val budget.val
    hfv hlv hhv hbv (by omega) st2 rd2 bits2 bytes2
  set H := TcpSpec.retainText t seg with hH
  have hc2 : w2.held_count.val = H.length := by
    rw [← heldList_length _ sh2, perm.length_eq]
  have nd : (H.map Prod.fst).Nodup := TcpSpec.retainText_nodup heldWf.1
  have hnext2 : nextPos w2 = t.rcvNext := by
    rw [← hnext]; unfold nextPos; rw [st2, rd2]
  have hHlen : H.length ≤ RECV.val := by
    rw [perm.length_eq]; unfold heldList
    have := heldFrom_length_le RECV.val w2.held.val w2.bytes.val (RECV.val - w2.ready.val)
      (w2.start.val + w2.ready.val)
    omega
  have hrv : readyList w2 = readyList s.window := ready_keep sh rd2 st2 bytes2 (by omega)
  have hrnb := pos.rcvHigh
  have hbase := pos.base
  -- `Window::drain` with the fuel `receiveText` gives `drain`.
  have finish : ∀ fuel : U64,
      fuel.val = min H.length ((t.heldFin.getD (t.rcvNext + H.length) - t.rcvNext).toNat) →
      ∃ (d : U64) (w' : receive.Window RECV RECV_WORDS),
        receive.Window.drain w2 fuel = ok (d, w') ∧ TextAfter w' t seg d := by
    intro fuel hfuel
    obtain ⟨d, w', hdr, sh', re', ry, nx, hl, hd⟩ := drain_count w2 sh2 re2 fuel
    have dp := drain_perm fuel.val t.rcvNext perm nd
    rw [hnext2] at ry nx hl hd
    refine ⟨d, w', hdr, sh', re', ?_, ?_, ?_, ?_⟩
    · rw [ry, hrv, wv.ready]; unfold textDrain; rw [← hH, ← hfuel, dp.1]
    · rw [nx]; unfold textDrain; rw [← hH, ← hfuel, dp.2.1]
    · rw [hl]; unfold textDrain; rw [← hH, ← hfuel]; exact dp.2.2
    · rw [hd]; unfold textDrain; rw [← hH, ← hfuel, dp.1]
  have hfin := r.heldFin
  cases hhf : s.tcb.held_fin with
  | none =>
    have tf : t.heldFin = none := by
      cases e : t.heldFin with
      | none => rfl
      | some f => obtain ⟨x, hx, -⟩ := (hfin f).mp e; rw [hhf] at hx; cases hx
    obtain ⟨fa, hfa, hfav⟩ := add_ok s.tcb.rcv_next w2.held_count (by
      have : s.window.start.val + 2 * RECV.val < 2 ^ 64 := by have := sh.room; scalar_tac
      omega)
    obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (sub0_spec fa s.tcb.rcv_next)
    obtain ⟨fu, hfu, hfuv⟩ := TableProofs.ok_of_spec (min64_spec w2.held_count i2)
    obtain ⟨d, w', hdr, after⟩ := finish fu (by rw [hfuv, hi2v, hfav, hc2, tf]; simp)
    refine ⟨d, w', ?_, after⟩
    simp only [hret, bind_ok, receive.Window.impl.held, hhf, hfa]
    rw [← hhf]
    simp [hi2, hfu, hdr]
  | some f =>
    have tf : t.heldFin = some ((f.val : Int) - 2 ^ 32) := by
      cases e : t.heldFin with
      | none =>
        have := (hfin ((f.val : Int) - 2 ^ 32)).mpr ⟨f, hhf, by unfold rpos; ring⟩
        rw [e] at this; cases this
      | some g =>
        obtain ⟨x, hx, hxv⟩ := (hfin g).mp e
        rw [hhf] at hx; cases hx
        unfold rpos at hxv
        congr 1; omega
    obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (sub0_spec f s.tcb.rcv_next)
    obtain ⟨fu, hfu, hfuv⟩ := TableProofs.ok_of_spec (min64_spec w2.held_count i2)
    obtain ⟨d, w', hdr, after⟩ := finish fu (by
      rw [hfuv, hi2v, hc2, tf]; simp only [Option.getD_some]; omega)
    refine ⟨d, w', ?_, after⟩
    simp only [hret, bind_ok, receive.Window.impl.held, hhf]
    rw [← hhf]
    simp [hi2, hfu, hdr]

#print axioms fresh_drain
#print axioms text_fast
#print axioms text_general

end TcpEngineRefines

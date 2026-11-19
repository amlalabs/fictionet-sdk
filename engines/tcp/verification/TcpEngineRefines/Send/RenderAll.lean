import TcpEngineRefines.Send.Render
import TcpEngineRefines.Send.Release
import TcpEngineRefines.Contracts

/-! # Reading an entry's text and rendering any entry

The Send fork's `Ranges::span` against `RangesView`, and `Tcp::render`
for every queue entry, with or without text (RFC 9293 sections 3.8 and
3.10.7.4).

- `octets_part_spec`: `Octets::part` cuts a formed range or short copy.
- `locate_spec`, `copied_loop_spec`, `ranges_into_loop_spec`,
  `gather_into_spec`: the ranges as one list of octets (`rangesFlat`, the
  released prefix included), each live range's retained octets starting
  at `rangeStart` (`Ranges::start_of`).
- `span_spec`: `span position count` reads the `count` retained octets
  from `position`, on each of its paths (one range, two ranges, a copy
  across ranges, a copy that ends in the gather ring), as a payload whose
  length fields count its octets, for a count that fits a `usize`. Only
  the world's services move. `span_of_64`: `SpanContract` where `usize`
  has 64 bits.
- `render_mid`, `render_of`: in the middle of an event, rendering an
  entry related to a spec entry gives the spec's `render t sp`, with an
  exact payload and no SACK option, and keeps `Mid`. `render_of` is
  `RenderContract` (`Contracts.lean`) word for word: the entry's text
  fits a `usize` because the retained text fits the send buffer
  (`SendReach.Side`), whose size is the gather ring's (`Body.gather`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-! ## Lists -/

/-- Writing `c` at `i` inside `l`: the first `i + c.length` octets are
`l`'s first `i`, then `c`. -/
theorem take_setSlice {α : Type} (l c : List α) (i : Nat) (h : i + c.length ≤ l.length) :
    (l.setSlice! i c).take (i + c.length) = l.take i ++ c := by
  have hn : min c.length (l.length - i) = c.length := by omega
  have e : l.setSlice! i c = (l.take i ++ c) ++ l.drop (i + c.length) := by
    simp only [List.setSlice!, hn, List.take_length]
  rw [e, List.take_left' (by simp only [List.length_append, List.length_take]; omega)]

/-- One more chunk of a target written at the end of a written prefix. -/
theorem prefix_write (out chunk : List U8) (T : List UInt8) (w : Nat)
    (hw : (out.take w).map octet = T.take w) (hc : chunk.map octet = (T.drop w).take chunk.length)
    (fits : w + chunk.length ≤ out.length) :
    ((out.setSlice! w chunk).take (w + chunk.length)).map octet = T.take (w + chunk.length) := by
  rw [take_setSlice _ _ _ fits, List.map_append, hw, hc, List.take_add]

theorem usize_le_max (x : Usize) : x.val ≤ Usize.max := by scalar_tac

/-- A bind of a pair the computation returns. -/
theorem bind_two_ok {α β γ : Type} {m : Result (α × β)} {a : α} {b : β} (h : m = ok (a, b))
    (f : α → β → Result γ) : (do let (x, y) ← m; f x y) = f a b := by
  rw [h, bind_ok]; rfl

/-- A bind of a triple the computation returns. -/
theorem bind_three_ok {α β γ δ : Type} {m : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    (h : m = ok (a, b, c)) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← m; f x y z) = f a b c := by
  rw [h, bind_ok]; rfl

/-- Taking a pair apart. -/
theorem let_two_ok {α β γ : Type} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

/-- The `n` octets of `l` from `i` on, for `i + n ≤ l.length`, then one more. -/
theorem take_drop_succ {α : Type} (l : List α) (i n : Nat) (h : i < l.length) :
    (l.drop i).take (n + 1) = l[i] :: (l.drop (i + 1)).take n := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons]

/-! ## Cutting octets -/

section Part
variable {B S : Type}

/-- Setting a place to a value, written as `set_opt`. -/
theorem set_opt_some {α : Type} :
    ∀ (l : List α) (i : Nat) (x : α), l.set_opt i (some x) = l.set i x
  | [], _, _ => by simp [List.set_opt]
  | _ :: _, 0, _ => by simp [List.set_opt]
  | _ :: tl, i + 1, x => by simp [List.set_opt, set_opt_some tl i x]

/-- One step of `Short::part`'s loop: octet `fr` of `a` goes to place `dst`. -/
theorem short_part_body_spec (a : Array U8 64#usize) (stop : Usize)
    (out : byte_stream.octets.Short) (fr dst f1 t1 : Usize) (hlt : fr < stop)
    (hfr : fr.val < a.val.length) (hdst : dst.val < out.octets.val.length)
    (hf1 : fr + 1#usize = ok f1) (ht1 : dst + 1#usize = ok t1) :
    ∃ out1 : byte_stream.octets.Short,
      byte_stream.octets.Short.part_loop.body a stop out fr dst = ok (.cont (out1, f1, t1)) ∧
      out1.octets.val = out.octets.val.set dst.val a.val[fr.val] := by
  have hol : out.octets.val.length = 64 := by simp
  refine ⟨⟨out.len, Array.from_slice out.octets
    (Slice.set_opt (Array.to_slice out.octets) dst (some a.val[fr.val]))⟩, ?_, ?_⟩
  · have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8)
        (Array.to_slice a) fr = ok (some a.val[fr.val]) := by
      simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, Array.to_slice, Slice.from_val,
        List.getElem?_eq_getElem hfr]
    have hgetm : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice U8)
        (Array.to_slice out.octets) dst =
        ok (some out.octets.val[dst.val], Slice.set_opt (Array.to_slice out.octets) dst) := by
      simp [core.slice.Slice.get_mut, Slice.getElem?_Usize_eq, Array.to_slice, Slice.from_val,
        List.getElem?_eq_getElem hdst]
    unfold byte_stream.octets.Short.part_loop.body
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt),
      show lift (Array.to_slice a) = ok (Array.to_slice a) from rfl, bind_ok, hget,
      bind_ok]
    simp only []
    rw [bind_ok, bind_two_ok (m := lift (Array.to_slice_mut out.octets)) rfl]
    rw [bind_two_ok hgetm]
    simp only []
    rw [bind_ok, hf1, bind_ok, ht1, bind_ok]
  · have hlen : (Slice.set_opt (Array.to_slice out.octets) dst (some a.val[fr.val])).val.length =
        (64#usize : Usize).val := by
      simp [Slice.set_opt, Array.to_slice, Slice.from_val, set_opt_some]
    rw [Array.from_slice_val _ _ hlen]
    simp [Slice.set_opt, Array.to_slice, Slice.from_val, set_opt_some]

/-- `Short::part`'s loop: it copies `a[fr..stop)` to `out` from `dst`. -/
theorem short_part_loop_spec (a : Array U8 64#usize) (stop : Usize) (hstop : stop.val ≤ 64) :
    ∀ (k : Nat) (out : byte_stream.octets.Short) (fr dst : Usize), stop.val - fr.val = k →
      dst.val + k ≤ 64 →
      ∃ out' dst', byte_stream.octets.Short.part_loop a out stop fr dst = ok (out', dst') ∧
        dst'.val = dst.val + (stop.val - fr.val) ∧
        out'.octets.val.take dst'.val =
          out.octets.val.take dst.val ++ (a.val.drop fr.val).take (stop.val - fr.val) := by
  intro k
  induction k with
  | zero =>
    intro out fr dst hk _
    rw [byte_stream.octets.Short.part_loop, loop]
    have hn : ¬ fr < stop := fun h => by have : fr.val < stop.val := h; omega
    simp only [byte_stream.octets.Short.part_loop.body, hn, ↓reduceIte, bind_ok]
    refine ⟨out, dst, rfl, by omega, ?_⟩
    rw [hk]; simp
  | succ k ih =>
    intro out fr dst hk hdst
    have hlt : fr.val < stop.val := by omega
    have hal : a.val.length = 64 := by simp
    have hol : out.octets.val.length = 64 := by simp
    obtain ⟨f1, hf1, hf1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := fr) (y := 1#usize) (by scalar_tac))
    obtain ⟨t1, ht1, ht1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := dst) (y := 1#usize) (by scalar_tac))
    have hf1' : f1.val = fr.val + 1 := by rw [hf1v]; simp
    have ht1' : t1.val = dst.val + 1 := by rw [ht1v]; simp
    obtain ⟨out1, hb, hob⟩ := short_part_body_spec a stop out fr dst f1 t1 hlt (by omega)
      (by omega) hf1 ht1
    obtain ⟨out', dst', h, h1, h2⟩ := ih out1 f1 t1 (by omega) (by omega)
    refine ⟨out', dst', ?_, by omega, ?_⟩
    · rw [byte_stream.octets.Short.part_loop, loop]
      rw [byte_stream.octets.Short.part_loop] at h
      simp only [hb, bind_ok]
      exact h
    · rw [h2, hob, ht1', take_set_succ _ _ _ (by omega), hf1',
        show stop.val - fr.val = stop.val - (fr.val + 1) + 1 by omega,
        take_drop_succ a.val fr.val (stop.val - (fr.val + 1)) (by omega)]
      simp

theorem usize_eq_of_val {x y : Usize} (h : x.val = y.val) : x = y := UScalar.eq_of_val_eq h

/-- `Short::part start end`, for `start ≤ end ≤ len`: the copy of the
octets in between. -/
theorem short_part_spec (s : byte_stream.octets.Short) (hf : s.len.val ≤ s.octets.val.length)
    (st en : Usize) (h1 : st.val ≤ en.val) (h2 : en.val ≤ s.len.val) :
    ∃ s', byte_stream.octets.Short.part s st en = ok s' ∧ s'.len.val ≤ s'.octets.val.length ∧
      (s'.octets.val.take s'.len.val).map octet =
        (((s.octets.val.take s.len.val).map octet).drop st.val).take (en.val - st.val) := by
  have hl : s.octets.val.length = 64 := by simp
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hstop : (if en < s.len then ok en else ok s.len : Result Usize) = ok en := by
    by_cases h : en < s.len
    · simp only [h, ↓reduceIte]
    · have : en.val = s.len.val := by have : ¬ en.val < s.len.val := h; omega
      rw [usize_eq_of_val this]; simp
  obtain ⟨out', dst', hloop, hto, htake⟩ := short_part_loop_spec s.octets en (by omega)
    (en.val - st.val) ⟨0#usize, Array.repeat 64#usize 0#u8⟩ st 0#usize rfl
    (by simp; omega)
  unfold byte_stream.octets.Short.part
  simp only [byte_stream.octets.Short.new, bind_ok, hstop, hloop]
  refine ⟨_, rfl, ?_, ?_⟩
  · have : out'.octets.val.length = 64 := by simp
    rw [h0] at hto
    show dst'.val ≤ out'.octets.val.length
    omega
  · show (out'.octets.val.take dst'.val).map octet = _
    rw [htake, h0, List.take_zero, List.nil_append, ← List.map_drop, ← List.map_take,
      List.drop_take, List.take_take]
    congr 2
    omega

/-- `saturating_sub` without saturation. -/
theorem sat_sub_val (x y : Usize) (h : y.val ≤ x.val) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  have b := x.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at b h ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- `saturating_add` without saturation. -/
theorem sat_add_val (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (core.num.Usize.saturating_add x y).val = x.val + y.val := by
  rw [core.num.Usize.saturating_add_val_eq]
  simp only [UScalar.max_USize_eq]
  omega

/-- `Octets::part start end` of a formed value, for `start ≤ end ≤` its
length: the octets in between, formed, shared with a range or copied
from a short value. -/
theorem octets_part_spec (W : World B S) (o : byte_stream.octets.Octets B)
    (ho : Formed W.view o) (st en : Usize) (h1 : st.val ≤ en.val)
    (h2 : en.val ≤ (octets W.view o).length) :
    ∃ o', byte_stream.octets.Octets.part W.asRef W.clone o st en = ok o' ∧ Formed W.view o' ∧
      octets W.view o' = ((octets W.view o).drop st.val).take (en.val - st.val) := by
  cases o with
  | Range p =>
    obtain ⟨hp1, hp2⟩ := ho
    have hlen : (octets W.view (.Range p)).length = p.end.val - p.start.val := by
      simp only [octets, List.length_map, List.length_take, List.length_drop]; omega
    rw [hlen] at h2
    obtain ⟨b', hb', hv'⟩ := W.cloned p.bytes
    have hmax := p.end.hBounds
    have e1 : (core.num.Usize.saturating_sub p.end p.start).val = p.end.val - p.start.val :=
      sat_sub_val _ _ hp1
    have e2 : (core.cmp.impls.OrdUsize.min st (core.num.Usize.saturating_sub p.end p.start)).val =
        st.val := by
      rw [core.cmp.impls.OrdUsize.min_val, e1]; omega
    obtain ⟨m, hm⟩ : ∃ m, core.cmp.impls.OrdUsize.min st
        (core.num.Usize.saturating_sub p.end p.start) = m := ⟨_, rfl⟩
    rw [hm] at e2
    have e3 : (core.num.Usize.saturating_add p.start m).val = p.start.val + st.val := by
      rw [sat_add_val _ _ (by rw [e2]; scalar_tac), e2]
    obtain ⟨a, ha⟩ : ∃ a, core.num.Usize.saturating_add p.start m = a := ⟨_, rfl⟩
    rw [ha] at e3
    have hlen2 : ∃ l : Usize, (if st < en then en - st else ok 0#usize : Result Usize) = ok l ∧
        l.val = en.val - st.val := by
      by_cases h : st < en
      · obtain ⟨l, hl, hlv⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := en) (y := st) h1)
        exact ⟨l, by simp only [h, ↓reduceIte, hl], hlv.1⟩
      · have : st.val = en.val := by have : ¬ st.val < en.val := h; omega
        exact ⟨0#usize, by simp only [h, ↓reduceIte], by simp; omega⟩
    obtain ⟨l, hl, hlv⟩ := hlen2
    have e4 : (core.num.Usize.saturating_sub p.end a).val = p.end.val - p.start.val - st.val := by
      rw [sat_sub_val _ _ (by omega), e3]; omega
    unfold byte_stream.octets.Octets.part
    simp only [piece.Piece.Insts.CoreCloneClone.clone, hb', bind_ok, lift,
      core.clone.impls.CloneUsize.clone, piece.Piece.Insts.Fictionet_coreSourceU8.skip,
      OctetsProofs.piece_len_spec, hm, ha, hl, piece.Piece.truncate]
    have key : ∀ e : Usize, e.val = p.start.val + en.val →
        Formed W.view (.Range { bytes := b', start := a, «end» := e }) ∧
        octets W.view (.Range { bytes := b', start := a, «end» := e }) =
          ((octets W.view (.Range p)).drop st.val).take (en.val - st.val) := by
      intro e he
      refine ⟨⟨by show a.val ≤ e.val; omega, by rw [hv']; show e.val ≤ _; omega⟩, ?_⟩
      simp only [octets, hv', ← List.map_drop, ← List.map_take, List.drop_take, List.take_take,
        List.drop_drop, e3, he]
      congr 2
      omega
    by_cases hc : l < core.num.Usize.saturating_sub p.end a
    · have hc' : l.val < (core.num.Usize.saturating_sub p.end a).val := hc
      simp only [hc, ↓reduceIte, bind_ok]
      refine ⟨_, rfl, key _ ?_⟩
      rw [sat_add_val _ _ (by rw [e3, hlv]; scalar_tac), e3, hlv]; omega
    · have hc' : ¬ l.val < (core.num.Usize.saturating_sub p.end a).val := hc
      simp only [hc, ↓reduceIte, bind_ok]
      refine ⟨_, rfl, key _ ?_⟩
      show p.end.val = _
      rw [e4, hlv] at hc'; omega
  | Short s =>
    have hf : s.len.val ≤ s.octets.val.length := ho
    have hlen : (octets W.view (.Short s)).length = s.len.val := by
      simp only [octets, List.length_map, List.length_take]; omega
    rw [hlen] at h2
    obtain ⟨s', hs', hf', hv⟩ := short_part_spec s hf st en h1 h2
    unfold byte_stream.octets.Octets.part
    simp only [hs', bind_ok]
    exact ⟨_, rfl, hf', hv⟩

end Part

/-! ## The live ranges, one list of octets each -/

section Slots
variable {B S : Type} {SLOTS : Usize}

/-- Each live range's octets, oldest first, the released prefix included. -/
def slotTexts (view : B → Slice U8) (r : send.Ranges B SLOTS) : List (List UInt8) :=
  (liveSlots r).map fun o => (o.map (octets view)).getD []

/-- The octets of the ranges before range `j`. -/
def pre (view : B → Slice U8) (r : send.Ranges B SLOTS) (j : Nat) : Nat :=
  ((slotTexts view r).take j).flatten.length

theorem rangesFlat_flatten (view : B → Slice U8) (r : send.Ranges B SLOTS) :
    rangesFlat view r = (slotTexts view r).flatten := by
  simp only [rangesFlat, slotTexts, List.flatMap_def]

theorem slotTexts_length (view : B → Slice U8) (r : send.Ranges B SLOTS) :
    (slotTexts view r).length = r.len.val := by
  simp [slotTexts, liveSlots]

theorem pre_succ (view : B → Slice U8) (r : send.Ranges B SLOTS) (j : Nat)
    (hj : j < (slotTexts view r).length) :
    pre view r (j + 1) = pre view r j + ((slotTexts view r)[j]).length := by
  simp only [pre, List.take_succ_eq_append_getElem hj, List.flatten_append, List.length_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem pre_all (view : B → Slice U8) (r : send.Ranges B SLOTS) :
    pre view r r.len.val = (rangesFlat view r).length := by
  rw [pre, ← slotTexts_length view r, List.take_length, rangesFlat_flatten]

/-- The flat octets from range `j`, offset `o`: the rest of range `j`, then
the ranges after it. -/
theorem flat_drop (view : B → Slice U8) (r : send.Ranges B SLOTS) (j o : Nat)
    (hj : j < (slotTexts view r).length) (ho : o ≤ ((slotTexts view r)[j]).length) :
    (rangesFlat view r).drop (pre view r j + o) =
      ((slotTexts view r)[j]).drop o ++ ((slotTexts view r).drop (j + 1)).flatten := by
  have e : rangesFlat view r = ((slotTexts view r).take j).flatten ++
      ((slotTexts view r)[j] ++ ((slotTexts view r).drop (j + 1)).flatten) := by
    rw [rangesFlat_flatten]
    conv_lhs => rw [← List.take_append_drop j (slotTexts view r), List.drop_eq_getElem_cons hj]
    simp only [List.flatten_append, List.flatten_cons]
  rw [e, pre, ← List.drop_drop, List.drop_left, List.drop_append_of_le_length ho]

/-- The flat octets from range `j` on. -/
theorem flat_drop_pre (view : B → Slice U8) (r : send.Ranges B SLOTS) (j : Nat)
    (hj : j < (slotTexts view r).length) :
    (rangesFlat view r).drop (pre view r j) =
      (slotTexts view r)[j] ++ ((slotTexts view r).drop (j + 1)).flatten := by
  have := flat_drop view r j 0 hj (Nat.zero_le _)
  simpa using this

theorem flat_drop_next (view : B → Slice U8) (r : send.Ranges B SLOTS) (j : Nat)
    (hj : j < (slotTexts view r).length) :
    (rangesFlat view r).drop (pre view r (j + 1)) = ((slotTexts view r).drop (j + 1)).flatten := by
  have := flat_drop view r j _ hj (le_refl _)
  rw [pre_succ view r j hj, this, List.drop_length, List.nil_append]

/-- A live range: its slot, the formed value there, and its octets. -/
theorem live_at (W : World B S) (r : send.Ranges B SLOTS) {base : Int} {text : List UInt8}
    (view : RangesView W r base text) (j : Usize) (hj : j.val < r.len.val) :
    ∃ at_ x, send.Ranges.slot W.asRef W.asMut W.clone r j = ok at_ ∧
      Array.index_usize r.slots at_ = ok (some x) ∧ Formed W.view x ∧
      (slotTexts W.view r)[j.val]? = some (octets W.view x) := by
  have hsl : r.slots.val.length = SLOTS.val := r.slots.property
  obtain ⟨at_, hat, hatv⟩ := ranges_slot_spec W r view.head j (by have := view.len; omega)
  have hlt : at_.val < SLOTS.val := by rw [hatv]; exact Nat.mod_lt _ (by have := view.head; omega)
  have hlive : (liveSlots r)[j.val]? = some (r.slots.val.getD at_.val none) := by
    simp [liveSlots, hj, hatv]
  have hmem : r.slots.val.getD at_.val none ∈ liveSlots r := List.mem_of_getElem? hlive
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (view.present _ hmem)
  refine ⟨at_, x, hat, ?_, view.formed _ hmem x hx, ?_⟩
  · obtain ⟨y, hy, hyv⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec r.slots at_ (by show at_.val < r.slots.val.length; omega))
    rw [hy, hyv]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hx
    rw [← hx]
  · rw [List.getD_eq_getElem?_getD] at hx
    simp [slotTexts, List.getElem?_map, hlive, hx]

/-- `range_len j` of a live range is its length. -/
theorem range_len_live (W : World B S) (r : send.Ranges B SLOTS) {base : Int} {text : List UInt8}
    (view : RangesView W r base text) (j : Usize) (hj : j.val < r.len.val) :
    ∃ n : Usize, send.Ranges.range_len W.asRef W.asMut W.clone r j = ok n ∧
      ∃ h : j.val < (slotTexts W.view r).length, n.val = ((slotTexts W.view r)[j.val]).length := by
  obtain ⟨at_, x, hat, hx, hf, hs⟩ := live_at W r view j hj
  have hl : j.val < (slotTexts W.view r).length := by rw [slotTexts_length]; exact hj
  refine ⟨OctetsProofs.length x, ?_, hl, ?_⟩
  · unfold send.Ranges.range_len
    simp only [hat, hx, bind_ok, OctetsProofs.len_spec]
  · rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hs
    rw [hs]; exact formed_length W.view x hf

/-- `slot j` for `j ≤ SLOTS` lands inside the slots. -/
theorem slot_in (W : World B S) (r : send.Ranges B SLOTS) (hh : r.head.val < SLOTS.val)
    (j : Usize) (hj : j.val ≤ SLOTS.val) :
    ∃ at_, send.Ranges.slot W.asRef W.asMut W.clone r j = ok at_ ∧ at_.val < SLOTS.val := by
  unfold send.Ranges.slot
  obtain ⟨room, hr, hrv⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := SLOTS) (y := r.head) (by omega))
  simp only [hr, bind_ok]
  by_cases hlt : j < room
  · have hlt' : j.val < room.val := hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := r.head) (y := j) (by scalar_tac))
    exact ⟨i, hi, by omega⟩
  · have hge : room.val ≤ j.val := by have : ¬ j.val < room.val := hlt; omega
    simp only [hlt, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := j) (y := room) hge)
    exact ⟨i, hi, by omega⟩

/-- `range_len j` returns for any `j ≤ SLOTS`. -/
theorem range_len_ok (W : World B S) (r : send.Ranges B SLOTS) (hh : r.head.val < SLOTS.val)
    (j : Usize) (hj : j.val ≤ SLOTS.val) :
    ∃ n, send.Ranges.range_len W.asRef W.asMut W.clone r j = ok n := by
  obtain ⟨at_, hat, hlt⟩ := slot_in W r hh j hj
  have hsl : r.slots.val.length = SLOTS.val := r.slots.property
  obtain ⟨y, hy, -⟩ := TableProofs.ok_of_spec
    (Array.index_usize_spec r.slots at_ (by show at_.val < r.slots.val.length; omega))
  unfold send.Ranges.range_len
  simp only [hat, hy, bind_ok]
  cases y with
  | none => exact ⟨_, rfl⟩
  | some x => simp only [OctetsProofs.len_spec]; exact ⟨_, rfl⟩

/-- Where the retained octets of range `j` start in it (`Ranges::start_of`):
after the released prefix for the oldest, at zero for the others. -/
def rangeStart (r : send.Ranges B SLOTS) (j : Nat) : Nat := if j = 0 then r.skip.val else 0

theorem start_of_spec (W : World B S) (r : send.Ranges B SLOTS) (j : Usize) :
    ∃ st : Usize, send.Ranges.start_of W.asRef W.asMut W.clone r j = ok st ∧
      st.val = rangeStart r j.val := by
  unfold send.Ranges.start_of rangeStart
  by_cases h : j = 0#usize
  · subst h; exact ⟨_, rfl, rfl⟩
  · have h' : j.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simp [e]))
    simp only [h, ↓reduceIte, h']
    exact ⟨_, rfl, rfl⟩

/-- A live range's retained octets start inside it. -/
theorem start_le (W : World B S) (r : send.Ranges B SLOTS) {base : Int} {text : List UInt8}
    (view : RangesView W r base text) (j : Nat) (hj : j < (slotTexts W.view r).length) :
    rangeStart r j ≤ ((slotTexts W.view r)[j]).length := by
  unfold rangeStart
  split
  · rename_i h0
    subst h0
    rcases view.skip with h | ⟨o, ho, hlt⟩
    · omega
    · have hl0 : 0 < (liveSlots r).length := by
        rw [slotTexts, List.length_map] at hj; exact hj
      have e : (slotTexts W.view r)[0] = octets W.view o := by
        have hh : (liveSlots r)[0] = some o := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl0, Option.some.injEq] at ho
          exact ho
        simp [slotTexts, hh]
      rw [e]; omega
  · omega

/-- `locate`'s loop from range `j`, `offset` retained octets past where
range `j`'s retained octets start: the range holding flat octet `target`
and the octet's offset in it. -/
theorem locate_loop_spec (W : World B S) (r : send.Ranges B SLOTS) {base : Int}
    {text : List UInt8} (view : RangesView W r base text) (target : Nat)
    (htarget : target < (rangesFlat W.view r).length) :
    ∀ (k : Nat) (offset : U64) (j : Usize), r.len.val - j.val = k → j.val ≤ r.len.val →
      pre W.view r j.val + rangeStart r j.val + offset.val = target →
      ∃ (jj oo : Usize) (h : jj.val < (slotTexts W.view r).length),
        send.Ranges.locate_loop W.asRef W.asMut W.clone r.slots r.head r.len r.skip r.base
          r.bytes r.gather r.gather_head r.gathered offset j = ok (some (jj, oo)) ∧
        jj.val < r.len.val ∧ oo.val < ((slotTexts W.view r)[jj.val]).length ∧
        pre W.view r jj.val + oo.val = target := by
  intro k
  induction k with
  | zero =>
    intro offset j hk hj hpre
    have : j.val = r.len.val := by omega
    rw [this, pre_all] at hpre
    omega
  | succ k ih =>
    intro offset j hk hj hpre
    have hlt : j.val < r.len.val := by omega
    obtain ⟨n, hn, hl, hnv⟩ := range_len_live W r view j hlt
    obtain ⟨st, hst, hstv⟩ := start_of_spec W r j
    have hsle := start_le W r view j.val hl
    obtain ⟨i8, hi8, hi8v⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := n) (y := st) (by omega))
    rw [send.Ranges.locate_loop]
    have hjl : j < r.len := hlt
    simp only [hjl, ↓reduceIte, hst, hn, hi8, bind_ok, lift]
    by_cases ho : offset < UScalar.cast .U64 i8
    · have ho' : offset.val < n.val - st.val := by
        have : offset.val < (UScalar.cast .U64 i8).val := ho
        rwa [wide, hi8v.1] at this
      have hc : (UScalar.cast .Usize offset).val = offset.val := narrow _ (by
        have := usize_le_max n; omega)
      obtain ⟨i10, hi10, hi10v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := st) (y := UScalar.cast .Usize offset) (by
          have := usize_le_max n; rw [hc]; omega))
      simp only [ho, ↓reduceIte, hi10, bind_ok]
      exact ⟨j, i10, hl, rfl, hlt, by rw [hi10v, hc, ← hnv]; omega, by
        rw [hi10v, hc, hstv]; omega⟩
    · have ho' : n.val - st.val ≤ offset.val := by
        have : ¬ offset.val < (UScalar.cast .U64 i8).val := ho
        rw [wide, hi8v.1] at this; omega
      simp only [ho, ↓reduceIte]
      obtain ⟨o1, ho1, ho1v⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := offset) (y := UScalar.cast .U64 i8) (by rw [wide, hi8v.1]; exact ho'))
      obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      have hj1' : j1.val = j.val + 1 := by rw [hj1v]; simp
      simp only [ho1, hj1, bind_ok]
      apply ih o1 j1 (by omega) (by omega)
      have hp := pre_succ W.view r j.val hl
      have hs1 : rangeStart r j1.val = 0 := by unfold rangeStart; rw [hj1']; simp
      rw [hs1, hj1', hp, ho1v.1, wide, hi8v.1]
      omega

/-- `locate position` for a retained position inside the ranges: the range
holding it and the octet's offset in that range. -/
theorem locate_spec (W : World B S) (r : send.Ranges B SLOTS) {base : Int}
    {text : List UInt8} (view : RangesView W r base text) (p : U64) (hp : r.base.val ≤ p.val)
    (hin : p.val - r.base.val < (rangesText W.view r).length) :
    ∃ (jj oo : Usize) (h : jj.val < (slotTexts W.view r).length),
      send.Ranges.locate W.asRef W.asMut W.clone r p = ok (some (jj, oo)) ∧
      jj.val < r.len.val ∧ oo.val < ((slotTexts W.view r)[jj.val]).length ∧
      pre W.view r jj.val + oo.val = p.val - r.base.val + r.skip.val := by
  have hflat : (rangesText W.view r).length = (rangesFlat W.view r).length - r.skip.val := by
    rw [rangesText_flat, List.length_drop]
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := p) (y := r.base) hp)
  have hnot : ¬ p < r.base := fun h => by have : p.val < r.base.val := h; omega
  unfold send.Ranges.locate
  simp only [hnot, ↓reduceIte, hi, bind_ok]
  exact locate_loop_spec W r view _ (by omega) _ i 0#usize rfl (by simp)
    (by simp [pre, rangeStart, hiv.1]; omega)


/-- Before every range, the flat octets are all there. -/
theorem lt_len_of_pre (view : B → Slice U8) (r : send.Ranges B SLOTS) (j : Nat)
    (hj : j ≤ r.len.val) (h : pre view r j < (rangesFlat view r).length) : j < r.len.val := by
  rcases Nat.lt_or_ge j r.len.val with h1 | h1
  · exact h1
  · have : j = r.len.val := by omega
    rw [this, pre_all] at h; omega

/-- One copy from a live range into the written prefix: `copy_into` takes
the next `n` octets of the flat text from range `j` at `o`. -/
theorem copy_step (W : World B S) (r : send.Ranges B SLOTS) (x : byte_stream.octets.Octets B)
    (hf : Formed W.view x) (j o : Nat) (hj : j < (slotTexts W.view r).length)
    (hx : (slotTexts W.view r)[j] = octets W.view x)
    (ho : o ≤ ((slotTexts W.view r)[j]).length) (out : Slice U8) (written lim : Usize)
    (start : Nat) (hpre : pre W.view r j + o = start + written.val)
    (hw : written.val + lim.val ≤ out.val.length)
    (hp : (out.val.take written.val).map octet = ((rangesFlat W.view r).drop start).take written.val)
    (ou : Usize) (hou : ou.val = o) :
    ∃ sl, byte_stream.octets.Octets.bytes W.asRef x = ok sl ∧
      ∃ n out', send.copy_into out written sl ou lim = ok (n, out') ∧
        n.val = min (((slotTexts W.view r)[j]).length - o) lim.val ∧
        out'.val.length = out.val.length ∧
        (out'.val.take (written.val + n.val)).map octet =
          ((rangesFlat W.view r).drop start).take (written.val + n.val) := by
  obtain ⟨sl, hsl, hslm, hsll⟩ := bytes_formed W x hf
  refine ⟨sl, hsl, ?_⟩
  rw [← hx] at hslm hsll
  obtain ⟨n, out', hc, hn, hout⟩ := copy_into_spec out written sl ou lim (by omega) (by omega)
  have hn' : n.val = min (((slotTexts W.view r)[j]).length - o) lim.val := by
    rw [hn, hsll, hou]; omega
  refine ⟨n, out', hc, hn', by rw [hout]; simp, ?_⟩
  have hcl : ((sl.val.drop ou.val).take n.val).length = n.val := by
    simp only [List.length_take, List.length_drop, hsll, hou]; omega
  have key := prefix_write out.val ((sl.val.drop ou.val).take n.val) (rangesFlat W.view r |>.drop start)
    written.val hp ?_ (by rw [hcl]; omega)
  · rw [hcl] at key; rw [hout]; exact key
  · rw [hcl, List.map_take, List.map_drop, hslm, List.drop_drop, hou,
      show start + written.val = pre W.view r j + o by omega, flat_drop W.view r j o hj ho,
      List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

/-- `copied`'s loop: from range `range` at `fr`, it fills the buffer with
the flat octets from `start`, `total` of them. -/
theorem copied_loop_spec (W : World B S) (r : send.Ranges B SLOTS) {base : Int}
    {text : List UInt8} (view : RangesView W r base text) (start : Nat) (total : Usize)
    (htot : start + total.val ≤ (rangesFlat W.view r).length) :
    ∀ (k : Nat) (buffer : B) (written range fr : Usize), r.len.val - range.val = k →
      W.Writable buffer → (W.view buffer).val.length = total.val →
      range.val ≤ r.len.val → written.val ≤ total.val →
      (written.val < total.val → ∃ h : range.val < (slotTexts W.view r).length,
        fr.val ≤ ((slotTexts W.view r)[range.val]).length ∧
        pre W.view r range.val + fr.val = start + written.val) →
      ((W.view buffer).val.take written.val).map octet =
        ((rangesFlat W.view r).drop start).take written.val →
      ∃ b', send.Ranges.copied_loop W.asRef W.asMut W.clone r buffer written range fr total =
          ok b' ∧ W.Writable b' ∧ (W.view b').val.length = total.val ∧
        (W.view b').val.map octet = ((rangesFlat W.view r).drop start).take total.val := by
  intro k
  induction k with
  | zero =>
    intro buffer written range fr hk hwb hbl hr hw inv hp
    have hdone : ¬ written.val < total.val := by
      intro hlt
      obtain ⟨h, -, -⟩ := inv hlt
      rw [slotTexts_length] at h; omega
    rw [send.Ranges.copied_loop]
    have hc : ¬ ((written < total) && (range < r.len)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro h; exact absurd h hdone
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have he : written.val = total.val := by omega
    refine ⟨buffer, rfl, hwb, hbl, ?_⟩
    rw [← he, ← hp, List.take_of_length_le (by omega)]
  | succ k ih =>
    intro buffer written range fr hk hwb hbl hr hw inv hp
    by_cases hdone : written.val < total.val
    · obtain ⟨hl, hfr, hpre⟩ := inv hdone
      have hrl : range.val < r.len.val := by rw [← slotTexts_length W.view r]; exact hl
      obtain ⟨at_, x, hat, hx, hf, hs⟩ := live_at W r view range hrl
      rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hs
      obtain ⟨back, hback, hbv⟩ := W.writeView buffer hwb
      obtain ⟨lim, hlim, hlimv⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := total) (y := written) (by omega))
      obtain ⟨sl, hsl, n, out', hc, hn, hol, hp'⟩ := copy_step W r x hf range.val fr.val hl hs hfr
        (W.view buffer) written lim start hpre (by rw [hlimv.1, hbl]; omega) hp fr rfl
      obtain ⟨w1, hw1, hw1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := written) (y := n) (by rw [hn, hlimv.1]; scalar_tac))
      obtain ⟨r1, hr1, hr1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := range) (y := 1#usize) (by scalar_tac))
      obtain ⟨hvb, hwb'⟩ := hbv out' hol
      rw [send.Ranges.copied_loop]
      have hc' : ((written < total) && (range < r.len)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hdone, hrl⟩
      simp only [hc', ↓reduceIte, hat, hx, bind_ok]
      rw [bind_two_ok hback]
      simp only [hsl, hlim, bind_ok]
      rw [bind_two_ok hc, bind_two_ok (m := (ok (back out', n) : Result (B × Usize))) rfl]
      simp only [hw1, hr1, bind_ok]
      apply ih (back out') w1 r1 0#usize (by simp at hr1v; omega) hwb'
        (by rw [hvb, hol, hbl]) (by simp at hr1v; omega) (by rw [hw1v, hn, hlimv.1]; omega)
      · intro hlt
        have hfull : n.val = ((slotTexts W.view r)[range.val]).length - fr.val := by
          rw [hw1v] at hlt; rw [hn] at hlt ⊢; rw [hlimv.1] at hlt ⊢; omega
        have hp1 := pre_succ W.view r range.val hl
        have hr1' : r1.val = range.val + 1 := by simp at hr1v; omega
        have hlt1 : r1.val < (slotTexts W.view r).length := by
          rw [slotTexts_length]
          apply lt_len_of_pre W.view r r1.val (by omega)
          rw [hr1', hp1]; rw [hw1v] at hlt; omega
        refine ⟨hlt1, by simp, ?_⟩
        rw [hr1', hp1, hw1v]; simp; omega
      · rw [hvb, hw1v]; exact hp'
    · have he : written.val = total.val := by omega
      rw [send.Ranges.copied_loop]
      have hc : ¬ ((written < total) && (range < r.len)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro h; exact absurd h hdone
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨buffer, rfl, hwb, hbl, ?_⟩
      rw [← he, ← hp, List.take_of_length_le (by omega)]

/-- `ranges_into`'s loop: from range `j`, `offset` retained octets before
the next octet to copy, it writes the flat octets from `target` into
`out`, `count` of them. -/
theorem ranges_into_loop_spec (W : World B S) (r : send.Ranges B SLOTS) {base : Int}
    {text : List UInt8} (view : RangesView W r base text) (target : Nat) (count : Usize)
    (htot : target + count.val ≤ (rangesFlat W.view r).length) :
    ∀ (k : Nat) (out : Slice U8) (written : Usize) (offset : U64) (j : Usize),
      r.len.val - j.val = k → count.val ≤ out.val.length →
      j.val ≤ r.len.val → written.val ≤ count.val →
      (written.val < count.val →
        pre W.view r j.val + rangeStart r j.val + offset.val = target + written.val) →
      (out.val.take written.val).map octet = ((rangesFlat W.view r).drop target).take written.val →
      ∃ w out', send.Ranges.ranges_into_loop W.asRef W.asMut W.clone r out count written offset j =
          ok (w, out') ∧ w.val = count.val ∧ out'.val.length = out.val.length ∧
        (out'.val.take count.val).map octet = ((rangesFlat W.view r).drop target).take count.val := by
  intro k
  induction k with
  | zero =>
    intro out written offset j hk hol hj hw inv hp
    have hdone : ¬ written.val < count.val := by
      intro hlt
      have hpre := inv hlt
      have hj' : j.val = r.len.val := by omega
      rw [hj', pre_all] at hpre; omega
    rw [send.Ranges.ranges_into_loop]
    have hc : ¬ ((written < count) && (j < r.len)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro h; exact absurd h hdone
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have he : written.val = count.val := by omega
    exact ⟨written, out, rfl, he, rfl, by rw [← he]; exact hp⟩
  | succ k ih =>
    intro out written offset j hk hol hj hw inv hp
    by_cases hdone : written.val < count.val
    · have hpre := inv hdone
      have hjl : j.val < r.len.val := lt_len_of_pre W.view r j.val hj (by omega)
      obtain ⟨n, hn, hl, hnv⟩ := range_len_live W r view j hjl
      obtain ⟨st, hst, hstv⟩ := start_of_spec W r j
      have hsle := start_le W r view j.val hl
      obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := n) (y := st) (by omega))
      obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      have hj1' : j1.val = j.val + 1 := by rw [hj1v]; simp
      have hs1 : rangeStart r j1.val = 0 := by unfold rangeStart; rw [hj1']; simp
      have hp1 := pre_succ W.view r j.val hl
      rw [send.Ranges.ranges_into_loop]
      have hc : ((written < count) && (j < r.len)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hdone, hjl⟩
      simp only [hc, ↓reduceIte, hst, hn, hi1, bind_ok, lift]
      by_cases ho : offset < UScalar.cast .U64 i1
      · have ho' : offset.val < n.val - st.val := by
          have : offset.val < (UScalar.cast .U64 i1).val := ho
          rwa [wide, hi1v.1] at this
        obtain ⟨at_, x, hat, hx, hf, hs⟩ := live_at W r view j hjl
        rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hs
        have hoc : (UScalar.cast .Usize offset).val = offset.val := narrow _ (by
          have := usize_le_max n; omega)
        obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
          (Usize.add_spec (x := st) (y := UScalar.cast .Usize offset) (by
            have := usize_le_max n; rw [hoc]; omega))
        have hi4' : i4.val = rangeStart r j.val + offset.val := by rw [hi4v, hoc, hstv]
        obtain ⟨lim, hlim, hlimv⟩ := TableProofs.ok_of_spec
          (Usize.sub_spec (x := count) (y := written) (by omega))
        obtain ⟨sl, hsl, m, out', hcp, hm, hol', hp'⟩ := copy_step W r x hf j.val
          (rangeStart r j.val + offset.val) hl hs (by rw [← hnv, ← hstv]; omega) out written lim
          target (by omega) (by rw [hlimv.1]; omega) hp i4 hi4'
        obtain ⟨w2, hw2, hw2v⟩ := TableProofs.ok_of_spec
          (Usize.add_spec (x := written) (y := m) (by
            have := usize_le_max count; rw [hm, hlimv.1]; omega))
        simp only [ho, ↓reduceIte, hat, hx, hsl, hi4, hlim, bind_ok]
        rw [bind_two_ok hcp, bind_two_ok (m := (ok (out', m) : Result (Slice U8 × Usize))) rfl,
          hw2, bind_ok,
          bind_three_ok (m := (ok (out', w2, 0#u64) : Result (Slice U8 × Usize × U64))) rfl]
        simp only [hj1, bind_ok]
        obtain ⟨w, o2, h, hwv, hl2, hp2⟩ := ih out' w2 0#u64 j1 (by omega) (by rw [hol']; exact hol)
          (by omega) (by rw [hw2v, hm, hlimv.1]; omega) (by
            intro hlt
            have hfull : m.val = n.val - (rangeStart r j.val + offset.val) := by
              rw [hw2v] at hlt; rw [hm, ← hnv] at hlt ⊢; rw [hlimv.1] at hlt ⊢; omega
            rw [hs1, hj1', hp1, hw2v, ← hnv]; simp; omega) (by rw [hw2v]; exact hp')
        exact ⟨w, o2, h, hwv, by rw [hl2, hol'], hp2⟩
      · have ho' : n.val - st.val ≤ offset.val := by
          have : ¬ offset.val < (UScalar.cast .U64 i1).val := ho
          rw [wide, hi1v.1] at this; omega
        obtain ⟨o1, ho1, ho1v⟩ := TableProofs.ok_of_spec
          (U64.sub_spec (x := offset) (y := UScalar.cast .U64 i1) (by
            rw [wide, hi1v.1]; exact ho'))
        simp only [ho, ↓reduceIte]
        rw [ho1, bind_ok,
          bind_three_ok (m := (ok (out, written, o1) : Result (Slice U8 × Usize × U64))) rfl]
        simp only [hj1, bind_ok]
        exact ih out written o1 j1 (by omega) hol (by omega) hw (by
          intro hlt
          rw [hs1, hj1', hp1, ho1v.1, wide, hi1v.1, ← hnv]; have := inv hlt; omega) hp
    · have he : written.val = count.val := by omega
      rw [send.Ranges.ranges_into_loop]
      have hc : ¬ ((written < count) && (j < r.len)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro h; exact absurd h hdone
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨written, out, rfl, he, rfl, by rw [← he]; exact hp⟩

end Slots

/-! ## The gather ring -/

/-- Equal places of a list hold the same element. -/
theorem getElem_idx {α : Type} (l : List α) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (h : i = j) : l[i] = l[j] := by
  subst h; rfl

/-- Reading `cnt` octets around a ring from place `st` (`head + fr` around
the ring): the octets from `st` to the end, then the rest from the front. -/
theorem gather_read (g : List U8) (head fr cnt st : Nat) (hh : head ≤ g.length)
    (hfc : fr + cnt ≤ g.length) (hst1 : head + fr < g.length → st = head + fr)
    (hst2 : g.length ≤ head + fr → st = head + fr - g.length) :
    ((g.drop st).take (min cnt (g.length - st)) ++
        g.take (cnt - min cnt (g.length - st))).map octet =
      (List.range cnt).map (fun k => octet (g.getD ((head + (fr + k)) % g.length) 0#u8)) := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_append, List.length_take, List.length_drop,
      List.length_range]
    omega
  · intro k h1 h2
    simp only [List.length_map, List.length_range] at h2
    have hpos : 0 < g.length := by omega
    have hlt : (head + (fr + k)) % g.length < g.length := Nat.mod_lt _ hpos
    have hm := mod_lt_two (head + (fr + k)) g.length (by omega)
    -- Where octet `k` of the read sits in the ring.
    have hidx : ∀ m, m = min cnt (g.length - st) →
        (head + (fr + k)) % g.length = if k < m then st + k else k - m := by
      intro m hmv
      rw [hm]
      by_cases hc : head + fr < g.length
      · have := hst1 hc; split_ifs <;> omega
      · have := hst2 (by omega); split_ifs <;> omega
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_append]
    congr 1
    split
    · rename_i hk
      simp only [List.length_take, List.length_drop] at hk
      rw [List.getElem_take, List.getElem_drop]
      have e := hidx _ rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at e
      exact getElem_idx _ _ _ (by omega)
    · rename_i hk
      simp only [List.length_take, List.length_drop] at hk
      rw [List.getElem_take]
      have e := hidx _ rfl
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at e
      exact getElem_idx _ _ _ (by simp only [List.length_take, List.length_drop]; omega)

section Gather
variable {B S : Type} {SLOTS : Usize}

/-- The gather ring's retained octets from the `fr`th, `cnt` of them. -/
theorem gatherText_window (r : send.Ranges B SLOTS) (fr cnt : Nat)
    (h : fr + cnt ≤ r.gathered.val) :
    ((gatherText r).drop fr).take cnt = (List.range cnt).map
      (fun k => octet (r.gather.val.getD ((r.gather_head.val + (fr + k)) % r.gather.val.length) 0#u8)) := by
  apply List.ext_getElem
  · simp [gatherText]; omega
  · intro k h1 h2
    simp [gatherText, List.getElem_take, List.getElem_drop]

/-- `gather_into out at fr cnt`: the gather ring's retained octets from the
`fr`th, `cnt` of them, written into `out` at `at`, after a written prefix
of a target `T` whose next `cnt` octets they are. -/
theorem gather_into_spec (W : World B S) (r : send.Ranges B SLOTS) {base : Int}
    {text : List UInt8} (view : RangesView W r base text) (out : Slice U8) (at_ fr cnt : Usize)
    (hfit : at_.val + cnt.val ≤ out.val.length) (hg : fr.val + cnt.val ≤ r.gathered.val)
    (T : List UInt8) (hT : (out.val.take at_.val).map octet = T.take at_.val)
    (hT2 : (T.drop at_.val).take cnt.val = ((gatherText r).drop fr.val).take cnt.val) :
    ∃ n out', send.Ranges.gather_into W.asRef W.asMut W.clone r out at_ fr cnt = ok (n, out') ∧
      out'.val.length = out.val.length ∧
      (out'.val.take (at_.val + cnt.val)).map octet = T.take (at_.val + cnt.val) := by
  have hgl : r.gathered.val ≤ r.gather.val.length := view.gathered
  have hhd : r.gather_head.val ≤ r.gather.val.length := view.gatherHead
  have hcap : (alloc.vec.Vec.len r.gather).val = r.gather.val.length := by simp
  obtain ⟨st, hst, hst1, hst2, hstle⟩ := ring_index_spec r.gather_head fr
    (alloc.vec.Vec.len r.gather) (by rw [hcap]; exact hhd) (by rw [hcap]; omega)
  rw [hcap] at hst1 hst2 hstle
  obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := alloc.vec.Vec.len r.gather) (y := st) (by rw [hcap]; exact hstle))
  obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
    (min64_spec (UScalar.cast .U64 cnt) (UScalar.cast .U64 i1))
  rw [wide, wide, hi1v.1, hcap] at hi3v
  have hfirst : (UScalar.cast .Usize i3).val = i3.val := narrow _ (by rw [hi3v]; scalar_tac)
  obtain ⟨first, hfst⟩ : ∃ f, UScalar.cast .Usize i3 = f := ⟨_, rfl⟩
  rw [hfst] at hfirst
  have hfv : first.val = min cnt.val (r.gather.val.length - st.val) := by rw [hfirst, hi3v]
  obtain ⟨gs, hgs⟩ : ∃ gs, alloc.vec.Vec.deref r.gather = gs := ⟨_, rfl⟩
  have hgsv : gs.val = r.gather.val := by rw [← hgs]; exact Slice.from_val _ _
  have hmax : out.val.length ≤ Usize.max := by simp
  obtain ⟨n1, out1, hc1, hn1, ho1⟩ := copy_into_spec out at_ gs st first (by omega)
    (by rw [hgsv]; omega)
  rw [hgsv] at hn1 ho1
  have hn1v : n1.val = first.val := by rw [hn1, hfv]; omega
  obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := at_) (y := n1) (by rw [hn1v, hfv]; omega))
  obtain ⟨i5, hi5, hi5v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := cnt) (y := n1) (by rw [hn1v, hfv]; omega))
  have hl1 : out1.val.length = out.val.length := by rw [ho1]; simp
  obtain ⟨n2, out2, hc2, hn2, ho2⟩ := copy_into_spec out1 i4 gs 0#usize i5 (by omega)
    (by simp)
  rw [hgsv] at hn2 ho2
  have hn2v : n2.val = cnt.val - first.val := by
    rw [hn2, hi5v.1, hn1v, hl1, hi4v, hn1v]; simp; omega
  obtain ⟨i7, hi7, hi7v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := n1) (y := n2) (by have := usize_le_max cnt; rw [hn1v, hn2v]; omega))
  unfold send.Ranges.gather_into
  simp only [hst, hi1, hi3, hfst, lift, bind_ok, hgs]
  rw [bind_two_ok hc1]
  simp only [hi4, hi5, bind_ok]
  rw [bind_two_ok hc2]
  simp only [hi7, bind_ok]
  refine ⟨_, _, rfl, by rw [ho2]; simp [hl1], ?_⟩
  -- The target's next `cnt` octets are the two chunks.
  have hring := gather_read r.gather.val r.gather_head.val fr.val cnt.val st.val hhd (by omega)
    hst1 hst2
  rw [← gatherText_window r fr.val cnt.val hg, ← hT2, ← hfv] at hring
  have c1 : (((r.gather.val.drop st.val).take n1.val).map octet) =
      (T.drop at_.val).take n1.val := by
    have e1 : ((T.drop at_.val).take cnt.val).take first.val = (T.drop at_.val).take first.val := by
      rw [List.take_take]; congr 1; omega
    rw [hn1v, ← e1, ← hring, List.map_append, List.take_left' (by simp; omega)]
  have c2 : (((r.gather.val.drop (0#usize).val).take n2.val).map octet) =
      (T.drop i4.val).take n2.val := by
    have e2 : ((T.drop at_.val).take cnt.val).drop first.val =
        (T.drop (at_.val + first.val)).take (cnt.val - first.val) := by
      rw [List.drop_take, List.drop_drop]
    rw [hi4v, hn1v, hn2v, ← e2, ← hring, List.map_append, List.drop_left' (by simp; omega)]
    simp
  have hcl1 : ((r.gather.val.drop st.val).take n1.val).length = n1.val := by simp; omega
  have p1 := prefix_write out.val ((r.gather.val.drop st.val).take n1.val) T at_.val hT
    (by rw [c1, hcl1]) (by rw [hcl1]; omega)
  rw [hcl1, ← ho1] at p1
  have hcl2 : ((r.gather.val.drop (0#usize).val).take n2.val).length = n2.val := by simp; omega
  have p2 := prefix_write out1.val ((r.gather.val.drop (0#usize).val).take n2.val) T i4.val
    (by rw [hi4v]; exact p1) (by rw [c2, hcl2]) (by rw [hcl2, hl1, hi4v]; omega)
  rw [hcl2, ← ho2, hi4v] at p2
  rw [show at_.val + cnt.val = at_.val + n1.val + n2.val by omega]
  exact p2

end Gather

/-! ## The copied paths -/

section Copies
variable {B S : Type} {SLOTS : Usize}

/-- The empty short copy `Short::new` makes. -/
abbrev shortNone : byte_stream.octets.Short :=
  { len := 0#usize, octets := Array.repeat 64#usize 0#u8 }

theorem short_new_formed (view : B → Slice U8) :
    Formed view (.Short shortNone) := by
  show (0#usize).val ≤ _; simp

/-- The whole of a buffer, as one range. -/
abbrev wholeRange (view : B → Slice U8) (b : B) : byte_stream.octets.Octets B :=
  .Range ⟨b, 0#usize, Slice.len (view b)⟩

/-- `Payload::one` of a buffer the world wrote: one range over the whole
buffer. -/
theorem one_new_spec (W : World B S) (b : B) :
    ∃ o pl, byte_stream.octets.Octets.new W.asRef b = ok o ∧ types.Payload.one W.asRef o = ok pl ∧
      payload W.view pl = (W.view b).val.map octet ∧ Formed W.view pl.first ∧
      Formed W.view pl.second := by
  refine ⟨wholeRange W.view b, ⟨wholeRange W.view b, .Short shortNone⟩, ?_, ?_, ?_, ?_,
    short_new_formed W.view⟩
  · simp only [byte_stream.octets.Octets.new, piece.Piece.new, W.viewed b, bind_ok]
  · simp only [types.Payload.one, byte_stream.octets.Short.new, bind_ok]
  · simp [payload, octets]
  · show (0#usize).val ≤ (Slice.len (W.view b)).val ∧ (Slice.len (W.view b)).val ≤ _
    simp

/-- `copied j offset count`: a buffer of `count` octets from the world,
filled with the flat octets from range `j` at `offset`. -/
theorem copied_spec (W : World B S) (r : send.Ranges B SLOTS) {base : Int}
    {text : List UInt8} (view : RangesView W r base text) (j o : Usize) (cnt : U64) (st : S)
    (serves : W.Serves st) (hj : j.val < (slotTexts W.view r).length)
    (ho : o.val ≤ ((slotTexts W.view r)[j.val]).length) (hc : cnt.val ≤ Usize.max)
    (hfit : pre W.view r j.val + o.val + cnt.val ≤ (rangesFlat W.view r).length) :
    ∃ pl st', send.Ranges.copied W.asRef W.asMut W.clone W.services r j o cnt st = ok (pl, st') ∧
      payload W.view pl = ((rangesFlat W.view r).drop (pre W.view r j.val + o.val)).take cnt.val ∧
      Formed W.view pl.first ∧ Formed W.view pl.second ∧ W.Serves st' := by
  have hcv : (UScalar.cast .Usize cnt).val = cnt.val := narrow _ hc
  obtain ⟨b, st', hb, hbl, hbw, hserv⟩ := W.buffer st (UScalar.cast .Usize cnt) serves
  obtain ⟨b', hl, hw', hbl', hv⟩ := copied_loop_spec W r view (pre W.view r j.val + o.val)
    (UScalar.cast .Usize cnt) (by rw [hcv]; exact hfit) _ b 0#usize j o rfl hbw hbl
    (by rw [← slotTexts_length W.view r]; omega) (by simp)
    (fun _ => ⟨hj, ho, by simp⟩) (by simp)
  obtain ⟨o', pl, ho', hpl, hplv, hf1, hf2⟩ := one_new_spec W b'
  unfold send.Ranges.copied
  simp only [lift, bind_ok]
  rw [bind_two_ok hb]
  simp only [hl, ho', hpl, bind_ok]
  exact ⟨pl, st', rfl, by rw [hplv, hv, hcv], hf1, hf2, hserv⟩

/-- `gathered_span from count`: a buffer of `count` octets from the world,
filled with the retained octets from the `from`th, which end in the
gather ring: the part in the ranges, then the part in the ring. -/
theorem gathered_span_spec (W : World B S) (r : send.Ranges B SLOTS) {base : Int}
    {text : List UInt8} (view : RangesView W r base text) (fr : U64) (cnt : Usize) (st : S)
    (serves : W.Serves st) (hfit : fr.val + cnt.val ≤ text.length)
    (hR : (rangesText W.view r).length ≤ fr.val + cnt.val) :
    ∃ pl st', send.Ranges.gathered_span W.asRef W.asMut W.clone W.services r fr cnt st =
        ok (pl, st') ∧
      payload W.view pl = (text.drop fr.val).take cnt.val ∧
      Formed W.view pl.first ∧ Formed W.view pl.second ∧ W.Serves st' := by
  have ht := view.text
  have hG : (gatherText r).length = r.gathered.val := by simp [gatherText]
  have hbytes : r.bytes.val = (rangesText W.view r).length + r.gathered.val := by
    rw [view.bytes, ht, List.length_append, hG]
  have hsk := skip_le W r base text view
  have hflat : (rangesText W.view r).length + r.skip.val = (rangesFlat W.view r).length := by
    rw [rangesText_flat, List.length_drop]; unfold rangesFlat; omega
  have htl : text.length = (rangesText W.view r).length + r.gathered.val := by
    rw [← hbytes, view.bytes]
  obtain ⟨b, st', hb, hbl, hbw, hserv⟩ := W.buffer st cnt serves
  obtain ⟨ranged, hranged, hrv⟩ : ∃ x : U64, send.Ranges.ranged W.asRef W.asMut W.clone r = ok x ∧
      x.val = (rangesText W.view r).length := by
    unfold send.Ranges.ranged
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := r.bytes) (y := UScalar.cast .U64 r.gathered) (by rw [wide]; omega))
    exact ⟨x, by simp only [lift, bind_ok, hx], by rw [hxv.1, wide]; omega⟩
  -- The ranges' part, written first.
  obtain ⟨b1, written, hstep1, hb1w, hb1l, hwv, hb1p⟩ : ∃ (b1 : B) (written : Usize),
      (if fr < ranged then do
          let (s, as_mut_back) ← W.asMut.as_mut b
          let i ← ranged - fr
          let i1 ← lift (UScalar.cast .Usize i)
          let (written1, s1) ← send.Ranges.ranges_into W.asRef W.asMut W.clone r s fr i1
          let buffer2 := as_mut_back s1
          ok (buffer2, written1)
        else ok (b, 0#usize)) = ok (b1, written) ∧
      W.Writable b1 ∧ (W.view b1).val.length = cnt.val ∧
      written.val = (rangesText W.view r).length - fr.val ∧
      ((W.view b1).val.take written.val).map octet = (text.drop fr.val).take written.val := by
    by_cases hlt : fr < ranged
    · have hlt' : fr.val < (rangesText W.view r).length := by rw [← hrv]; exact hlt
      obtain ⟨back, hback, hbv⟩ := W.writeView b hbw
      obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := ranged) (y := fr) (by omega))
      have hic : (UScalar.cast .Usize i).val = (rangesText W.view r).length - fr.val := by
        rw [narrow _ (by rw [hiv.1, hrv]; have := usize_le_max cnt; omega), hiv.1, hrv]
      obtain ⟨w, out', hloop, hwv, hl', hp'⟩ := ranges_into_loop_spec W r view
        (fr.val + r.skip.val) (UScalar.cast .Usize i) (by rw [hic]; omega) _ (W.view b)
        0#usize fr 0#usize rfl (by rw [hic, hbl]; omega) (by simp) (by simp)
        (fun _ => by simp [pre, rangeStart]; omega) (by simp)
      obtain ⟨hvb, hwb'⟩ := hbv out' (by rw [hl'])
      refine ⟨back out', w, ?_, hwb', by rw [hvb, hl', hbl], by rw [hwv, hic], ?_⟩
      · simp only [hlt, ↓reduceIte]
        rw [bind_two_ok hback]
        simp only [hi, lift, bind_ok, send.Ranges.ranges_into]
        rw [bind_two_ok hloop]
      · rw [hvb, hwv, hp', hic, ht, rangesText_flat,
          List.drop_append_of_le_length (by simp; omega),
          List.take_append_of_le_length (by simp; omega), List.drop_drop]
        all_goals (congr 2; omega)
    · have hge : (rangesText W.view r).length ≤ fr.val := by
        have : ¬ fr.val < ranged.val := hlt
        omega
      exact ⟨b, 0#usize, by simp only [hlt, ↓reduceIte], hbw, hbl, by simp; omega, by simp⟩
  -- The gather ring's part, after it.
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (sub0_spec fr ranged)
  rw [hrv] at hiv
  have hgather : r.gathered.val ≤ Usize.max := le_trans view.gathered r.gather.property
  have hstart : (UScalar.cast .Usize i).val = fr.val - (rangesText W.view r).length := by
    rw [narrow _ (by rw [hiv]; omega), hiv]
  obtain ⟨back, hback, hbv⟩ := W.writeView b1 hb1w
  obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := cnt) (y := written) (by omega))
  obtain ⟨n, out', hg, hl', hp'⟩ := gather_into_spec W r view (W.view b1) written
    (UScalar.cast .Usize i) i1 (by rw [hi1v.1, hb1l]; omega) (by rw [hstart, hi1v.1, hwv]; omega)
    ((text.drop fr.val).take cnt.val) (by
      rw [hb1p, List.take_take]; congr 1; omega) (by
      rw [hi1v.1, hstart, List.drop_take, List.drop_drop, List.take_take, ht, hwv,
        List.drop_append, List.drop_of_length_le (l := rangesText W.view r)
          (by omega), List.nil_append]
      all_goals (congr 2 <;> omega))
  obtain ⟨hvb, hwb'⟩ := hbv out' (by rw [hl'])
  obtain ⟨o', pl, ho', hpl, hplv, hf1, hf2⟩ := one_new_spec W (back out')
  unfold send.Ranges.gathered_span
  rw [bind_two_ok hb]
  simp only [hranged, bind_ok]
  rw [bind_two_ok hstep1]
  simp only [hi, lift, bind_ok]
  rw [bind_two_ok hback]
  simp only [hi1, bind_ok]
  rw [bind_two_ok hg]
  simp only [ho', hpl, bind_ok]
  refine ⟨pl, st', rfl, ?_, hf1, hf2, hserv⟩
  have hall : out'.val = out'.val.take (written.val + i1.val) :=
    (List.take_of_length_le (by rw [hl', hb1l, hi1v.1]; omega)).symm
  rw [hplv, hvb, hall, hp', List.take_take]
  congr 1; rw [hi1v.1]; omega

end Copies

/-! ## `span` -/

section SpanAll
variable {B S : Type} {SLOTS : Usize}

theorem payload_empty_ok (W : World B S) :
    ∃ pl, types.Payload.empty W.asRef = ok pl ∧ payload W.view pl = [] ∧
      Formed W.view pl.first ∧ Formed W.view pl.second := by
  refine ⟨⟨.Short shortNone, .Short shortNone⟩, ?_, ?_, short_new_formed W.view,
    short_new_formed W.view⟩
  · simp only [types.Payload.empty, byte_stream.octets.Short.new, bind_ok]
  · simp [payload, octets]

theorem payload_one_spec (W : World B S) (o : byte_stream.octets.Octets B) (ho : Formed W.view o) :
    ∃ pl, types.Payload.one W.asRef o = ok pl ∧ payload W.view pl = octets W.view o ∧
      Formed W.view pl.first ∧ Formed W.view pl.second := by
  refine ⟨⟨o, .Short shortNone⟩, ?_, ?_, ho, short_new_formed W.view⟩
  · simp only [types.Payload.one, byte_stream.octets.Short.new, bind_ok]
  · simp [payload, octets]

/-- `part j offset count` of a live range `j` whose octets are `T`. -/
theorem part_spec (W : World B S) (r : send.Ranges B SLOTS) {base : Int} {text : List UInt8}
    (view : RangesView W r base text) (j o c : Usize) (hj : j.val < r.len.val) (T : List UInt8)
    (hT : (slotTexts W.view r)[j.val]? = some T) (h : o.val + c.val ≤ T.length) :
    ∃ x, send.Ranges.part W.asRef W.asMut W.clone r j o c = ok x ∧ Formed W.view x ∧
      octets W.view x = (T.drop o.val).take c.val := by
  obtain ⟨at_, x0, hat, hx, hf, hs⟩ := live_at W r view j hj
  rw [hT, Option.some.injEq] at hs
  subst hs
  have hl := formed_length W.view x0 hf
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := o) (y := c) (by have := (OctetsProofs.length x0).hBounds; scalar_tac))
  obtain ⟨y, hy, hyf, hyv⟩ := octets_part_spec W x0 hf o i (by omega) (by omega)
  unfold send.Ranges.part
  simp only [hat, hx, bind_ok, hi, hy]
  refine ⟨y, rfl, hyf, ?_⟩
  rw [hyv]; congr 1; omega

/-- RFC 9293 section 3.10.7.4 (the text a queue entry carries):
`span position count` reads the `count` retained octets from `position`,
on whichever path holds them, as a payload whose length fields count its
octets. Only the world's services move. With `count = 0` it reads
nothing. -/
theorem span_spec (W : World B S) (r : send.Ranges B SLOTS) {base : Int} {text : List UInt8}
    (view : RangesView W r base text) (p c : U64) (st : S) (serves : W.Serves st)
    (hbase : 0 < c.val → base ≤ (p.val : Int))
    (hfit : 0 < c.val → ((p.val : Int) - base).toNat + c.val ≤ text.length)
    (hc : c.val ≤ Usize.max) :
    ∃ pl st', send.Ranges.span W.asRef W.asMut W.clone W.services r p c st = ok (pl, st') ∧
      payload W.view pl = (text.drop ((p.val : Int) - base).toNat).take c.val ∧
      PayloadExact W.view pl ∧ W.Serves st' := by
  have exact_of : ∀ pl : types.Payload B, Formed W.view pl.first → Formed W.view pl.second →
      payload W.view pl = (text.drop ((p.val : Int) - base).toNat).take c.val →
      PayloadExact W.view pl := fun pl h1 h2 h3 =>
    ⟨formed_length _ _ h1, formed_length _ _ h2, by rw [h3]; simp; omega⟩
  by_cases hz : c = 0#u64
  · subst hz
    obtain ⟨pl, hpl, hv, h1, h2⟩ := payload_empty_ok W
    have hpv : payload W.view pl =
        (text.drop ((p.val : Int) - base).toNat).take (0#u64 : U64).val := by
      rw [hv]; simp
    unfold send.Ranges.span
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hpl, bind_ok]
    exact ⟨pl, st, rfl, hpv, exact_of pl h1 h2 hpv, serves⟩
  have hpos : 0 < c.val := by
    have : c.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by simp [e]))
    omega
  have hb := hbase hpos
  have hf := hfit hpos
  have hbv := view.base
  have hbase' : r.base.val ≤ p.val := by omega
  have hoff : ((p.val : Int) - base).toNat = p.val - r.base.val := by omega
  rw [hoff] at hf exact_of ⊢
  have ht := view.text
  have hbytes : r.bytes.val = text.length := view.bytes
  have hG : (gatherText r).length = r.gathered.val := by simp [gatherText]
  have htl : text.length = (rangesText W.view r).length + r.gathered.val := by
    rw [ht, List.length_append, hG]
  have hsk := skip_le W r base text view
  have hflat : (rangesText W.view r).length + r.skip.val = (rangesFlat W.view r).length := by
    rw [rangesText_flat, List.length_drop]; unfold rangesFlat; omega
  have h1 : ¬ ((p < r.base) || (c > r.bytes)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]
    exact ⟨hbase', by show c.val ≤ r.bytes.val; omega⟩
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := p) (y := r.base) hbase')
  obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := r.bytes) (y := c) (by omega))
  have h2 : ¬ i > i1 := fun h => by
    have : i1.val < i.val := h
    omega
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := i) (y := c) (by have := r.bytes.hBounds; scalar_tac))
  obtain ⟨ranged, hranged, hrv⟩ : ∃ x : U64, send.Ranges.ranged W.asRef W.asMut W.clone r = ok x ∧
      x.val = (rangesText W.view r).length := by
    unfold send.Ranges.ranged
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := r.bytes) (y := UScalar.cast .U64 r.gathered) (by rw [wide]; omega))
    exact ⟨x, by simp only [lift, bind_ok, hx], by rw [hxv.1, wide]; omega⟩
  have hcz : ¬ c = 0#u64 := hz
  unfold send.Ranges.span
  simp only [hcz, ↓reduceIte, h1, Bool.false_eq_true, hi, hi1, bind_ok, h2, hi2, hranged]
  by_cases hg : i2 > ranged
  · -- The text ends in the gather ring.
    have hg' : (rangesText W.view r).length < p.val - r.base.val + c.val := by
      have : ranged.val < i2.val := hg
      omega
    have hcc : (UScalar.cast .Usize c).val = c.val := narrow _ hc
    obtain ⟨pl, st', hs, hpl, hf1, hf2, hserv⟩ := gathered_span_spec W r view i
      (UScalar.cast .Usize c) st serves (by rw [hcc, hiv.1]; omega) (by rw [hcc, hiv.1]; omega)
    simp only [hg, ↓reduceIte, lift, bind_ok, hs]
    have hpv : payload W.view pl = (text.drop (p.val - r.base.val)).take c.val := by
      rw [hpl, hcc, hiv.1]
    exact ⟨pl, st', rfl, hpv, exact_of pl hf1 hf2 hpv, hserv⟩
  · -- The text lies in the ranges.
    have hg' : p.val - r.base.val + c.val ≤ (rangesText W.view r).length := by
      have : ¬ ranged.val < i2.val := hg
      omega
    simp only [hg, ↓reduceIte]
    obtain ⟨jj, oo, hl, hloc, hjj, hoo, hpre⟩ := locate_spec W r view p hbase' (by omega)
    rw [hloc, bind_ok]
    simp only []
    -- `locate`'s pair taken apart (by unfolding: `simp` does not reduce it).
    show ∃ pl st', (do
        let i4 ← send.Ranges.range_len W.asRef W.asMut W.clone r jj
        let first_len ← i4 - oo
        let i5 ← lift (UScalar.cast .U64 first_len)
        if c ≤ i5 then do
            let i6 ← lift (UScalar.cast .Usize c)
            let o1 ← send.Ranges.part W.asRef W.asMut W.clone r jj oo i6
            let p ← types.Payload.one W.asRef o1
            ok (p, st)
          else do
            let i6 ← lift (UScalar.cast .U64 first_len)
            let rest ← c - i6
            let i7 ← jj + 1#usize
            let i8 ← send.Ranges.range_len W.asRef W.asMut W.clone r i7
            let i9 ← lift (UScalar.cast .U64 i8)
            if (i7 < r.len) && (rest <= i9) then do
                let o1 ← send.Ranges.part W.asRef W.asMut W.clone r jj oo first_len
                let i10 ← lift (UScalar.cast .Usize rest)
                let o2 ← send.Ranges.part W.asRef W.asMut W.clone r i7 0#usize i10
                ok ({ first := o1, second := o2 }, st)
              else send.Ranges.copied W.asRef W.asMut W.clone W.services r jj oo c st) =
          ok (pl, st') ∧
        payload W.view pl = (text.drop (p.val - r.base.val)).take c.val ∧
        PayloadExact W.view pl ∧ W.Serves st'
    obtain ⟨n, hn, hl', hnv⟩ := range_len_live W r view jj hjj
    obtain ⟨fl, hfl, hflv⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := n) (y := oo) (by omega))
    simp only [hn, hfl, bind_ok, lift]
    have hT : (slotTexts W.view r)[jj.val]? = some (slotTexts W.view r)[jj.val] :=
      List.getElem?_eq_getElem hl
    -- The target, read from range `jj` at `oo`.
    have htarget : (text.drop (p.val - r.base.val)).take c.val =
        ((rangesFlat W.view r).drop (pre W.view r jj.val + oo.val)).take c.val := by
      rw [ht, rangesText_flat, List.drop_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by simp; omega), List.drop_drop, hpre]
      all_goals (congr 2; omega)
    have htarget0 := htarget
    rw [flat_drop W.view r jj.val oo.val hl (by omega)] at htarget
    by_cases hc1 : c ≤ UScalar.cast .U64 fl
    · -- Within range `jj`.
      have hc1' : c.val ≤ fl.val := by
        have : c.val ≤ (UScalar.cast .U64 fl).val := hc1
        rwa [wide] at this
      have hcc : (UScalar.cast .Usize c).val = c.val := narrow _ hc
      obtain ⟨x, hx, hxf, hxv⟩ := part_spec W r view jj oo (UScalar.cast .Usize c) hjj _ hT
        (by rw [hcc]; omega)
      obtain ⟨pl, hpl, hplv, hf1, hf2⟩ := payload_one_spec W x hxf
      simp only [hc1, ↓reduceIte, hx, hpl, bind_ok]
      have hpv : payload W.view pl = (text.drop (p.val - r.base.val)).take c.val := by
        rw [hplv, hxv, hcc, htarget, List.take_append_of_le_length (by simp; omega)]
      exact ⟨pl, st, rfl, hpv, exact_of pl hf1 hf2 hpv, serves⟩
    · have hc1' : fl.val < c.val := by
        have : ¬ c.val ≤ (UScalar.cast .U64 fl).val := hc1
        rw [wide] at this; omega
      obtain ⟨rest, hrest, hrestv⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := c) (y := UScalar.cast .U64 fl) (by rw [wide]; omega))
      obtain ⟨i7, hi7, hi7v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := jj) (y := 1#usize) (by
          have := view.len; have := SLOTS.hBounds; scalar_tac))
      have hi7' : i7.val = jj.val + 1 := by rw [hi7v]; simp
      obtain ⟨i8, hi8⟩ := range_len_ok W r view.head i7 (by have := view.len; omega)
      simp only [hc1, ↓reduceIte, hrest, hi7, hi8, bind_ok]
      by_cases hc2 : ((i7 < r.len) && (rest <= UScalar.cast .U64 i8)) = true
      · -- Across ranges `jj` and `jj + 1`.
        have hc2' := hc2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2'
        obtain ⟨h7, h8⟩ := hc2'
        have h7' : i7.val < r.len.val := h7
        obtain ⟨n7, hn7, hl7, hn7v⟩ := range_len_live W r view i7 h7'
        rw [hi8] at hn7
        obtain rfl := Result.ok_injective hn7
        have h8' : rest.val ≤ i8.val := by
          have : rest.val ≤ (UScalar.cast .U64 i8).val := h8
          rwa [wide] at this
        have hrc : (UScalar.cast .Usize rest).val = rest.val := narrow _ (by scalar_tac)
        obtain ⟨x1, hx1, hx1f, hx1v⟩ := part_spec W r view jj oo fl hjj _ hT (by omega)
        have hT7 : (slotTexts W.view r)[i7.val]? = some (slotTexts W.view r)[i7.val] :=
          List.getElem?_eq_getElem hl7
        obtain ⟨x2, hx2, hx2f, hx2v⟩ := part_spec W r view i7 0#usize (UScalar.cast .Usize rest)
          h7' _ hT7 (by rw [hrc, show (0#usize : Usize).val = 0 from rfl]; omega)
        simp only [hc2, ↓reduceIte, hx1, hx2, bind_ok]
        have hd : (slotTexts W.view r).drop (jj.val + 1) =
            (slotTexts W.view r)[i7.val] :: (slotTexts W.view r).drop (i7.val + 1) := by
          rw [← hi7']
          exact List.drop_eq_getElem_cons hl7
        have e1 : ((slotTexts W.view r)[jj.val].drop oo.val).take fl.val =
            (slotTexts W.view r)[jj.val].drop oo.val :=
          List.take_of_length_le (by simp; omega)
        have e2 : (((slotTexts W.view r)[i7.val]).drop (0#usize).val).take
            (UScalar.cast .Usize rest).val = ((slotTexts W.view r)[i7.val]).take rest.val := by
          rw [hrc]; simp
        have hT0 : ((slotTexts W.view r)[jj.val]).length = n.val := hnv.symm
        have hT1 : ((slotTexts W.view r)[i7.val]).length = i8.val := hn7v.symm
        have hfl' : fl.val = n.val - oo.val := by rw [hflv.1]
        have hrest' : rest.val = c.val - fl.val := by rw [hrestv.1, wide]
        have hpv : payload W.view { first := x1, second := x2 } =
            (text.drop (p.val - r.base.val)).take c.val := by
          show octets W.view x1 ++ octets W.view x2 = _
          rw [hx1v, hx2v, e1, e2, htarget, hd, List.flatten_cons, List.take_append,
            List.take_of_length_le (l := (slotTexts W.view r)[jj.val].drop oo.val)
              (by rw [List.length_drop, hT0]; omega),
            List.take_append_of_le_length (by rw [List.length_drop, hT0, hT1]; omega)]
          all_goals (congr 2; rw [List.length_drop, hT0]; omega)
        exact ⟨_, st, rfl, hpv, exact_of _ hx1f hx2f hpv, serves⟩
      · -- Copied across more ranges.
        simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨pl, st', hs, hpl, hf1, hf2, hserv⟩ := copied_spec W r view jj oo c st serves hl
          (by omega) hc (by omega)
        have hpv : payload W.view pl = (text.drop (p.val - r.base.val)).take c.val := by
          rw [hpl, htarget0]
        exact ⟨pl, st', hs, hpv, exact_of pl hf1 hf2 hpv, hserv⟩

/-- `SpanContract` (`Contracts.lean`) where `usize` has 64 bits: every
`u64` count then fits a `usize`. With 32 bits it needs that premise (the
T5 ledger counterexample of 03:13). -/
theorem span_of_64 (W : World B S) (h64 : System.Platform.numBits = 64) :
    SpanContract W SLOTS := by
  intro r base text st position count view serves hb hfit
  have hc : count.val ≤ Usize.max := by
    have hb' := count.hBounds
    rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq, h64]
    simp only [UScalarTy.numBits] at hb'
    omega
  exact span_spec W r view position count st serves (fun _ => hb) (fun _ => by omega) hc

end SpanAll

/-! ## `render`, for any entry -/

section RenderAny
variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : Bind.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- `message` carries the payload and the options it is given. -/
theorem message_shape (inst : core.convert.AsRef B (Slice U8)) (sq : U32) (ack : Option U32)
    (bits : U8) (urgent : Option U64) (window : U64) (opts : types.Options)
    (pl : types.Payload B) (m : types.Segment B)
    (h : rules.message inst sq ack bits urgent window opts pl = ok m) :
    m.payload = pl ∧ m.options = opts := by
  unfold rules.message at h
  cases ack <;> cases urgent <;> simp [lift] at h <;> (subst h; exact ⟨rfl, rfl⟩)

/-- The segment `render` builds carries the payload `span` read, and no
SACK option (`Options::absent`, with MSS and Window Scale on a SYN). -/
theorem render_shape (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (e : send.Sent)
    {seg : types.Segment B} {s' : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER}
    (h : rules.Tcp.render W.asRef W.asMut W.clone W.services s e = ok (seg, s'))
    {i : U64} (hi : send.Sent.text_start e = ok i) {pl : types.Payload B} {svc : S}
    (hspan : send.Ranges.span W.asRef W.asMut W.clone W.services s.ranges i e.len s.services =
      ok (pl, svc)) :
    seg.payload = pl ∧ Raw seg := by
  unfold rules.Tcp.render at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨o5, h5, h⟩ := bind_ok_inv h
  obtain ⟨o6, h6, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i', hi', h⟩ := bind_ok_inv h
  rw [hi] at hi'
  obtain rfl := Result.ok_injective hi'
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  rw [hspan] at hw
  obtain rfl := Result.ok_injective hw
  obtain ⟨m, hm, h⟩ := bind_ok_inv h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hmp, hmo⟩ := message_shape _ _ _ _ _ _ _ _ _ hm
  -- `Options::absent` has no SACK option, and a SYN's adds only MSS and
  -- Window Scale.
  have r5 : o5.sack_permitted = false ∧ o5.sack_len.val = 0 := by
    unfold types.Options.absent at h5
    have e5 := Result.ok_injective h5
    subst e5
    exact ⟨rfl, rfl⟩
  have r6 : o6.sack_permitted = false ∧ o6.sack_len.val = 0 := by
    cases hs : e.syn
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h6
      rw [← Result.ok_injective h6]
      exact r5
    · simp only [hs, ↓reduceIte] at h6
      obtain ⟨_, _, h6⟩ := bind_ok_inv h6
      obtain ⟨_, _, h6⟩ := bind_ok_inv h6
      rw [← Result.ok_injective h6]
      exact r5
  rw [← h'.1]
  exact ⟨hmp, by rw [Raw, hmo]; exact r6⟩

/-- `render` in the middle of an event, for an entry whose text fits a
`usize`: the spec's `render t sp`, an exact payload, no SACK option, and
`Mid` with only the world's services moved. -/
theorem render_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (scale : t.receiveScale ≤ 14) {base : Int} {text : List UInt8}
    (view : RangesView W s.ranges base text) {e : send.Sent} {sp : TcpSpec.Sent}
    (erel : SentRel base text e sp) (fits : sentEnd e ≤ U64.max) (room : e.len.val ≤ Usize.max) :
    ∃ seg svc, rules.Tcp.render W.asRef W.asMut W.clone W.services s e =
        ok (seg, { s with services := svc }) ∧
      segment W.view seg = TcpSpec.render t sp ∧ PayloadExact W.view seg.payload ∧ Raw seg ∧
      Mid W { s with services := svc } a t rel fx := by
  obtain ⟨i, hi, hiv⟩ : ∃ i : U64, send.Sent.text_start e = ok i ∧ i.val = textStart e := by
    unfold send.Sent.text_start textStart
    cases hs : e.syn
    · exact ⟨_, rfl, by simp⟩
    · have hf : e.start.val + 1 ≤ U64.max := by
        unfold sentEnd sentLength at fits; simp only [hs, ↓reduceIte] at fits; omega
      obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := e.start) (y := 1#u64) (by simpa using hf))
      exact ⟨i, by simp only [↓reduceIte]; exact hi, by rw [hiv]; simp⟩
  have hlen := erel.len
  have hdata := erel.data
  have hret := erel.retained
  have hfit : 0 < e.len.val → (((i.val : Nat) : Int) - base).toNat + e.len.val ≤ text.length := by
    intro hpos
    have h1 : sp.data.length = e.len.val := hlen.symm
    rw [hdata, List.length_take, List.length_drop] at h1
    rw [hiv]; omega
  obtain ⟨pl, svc, hspan, hpl, hex, hserv⟩ := span_spec W s.ranges view i e.len s.services
    mid.frame.serves (fun _ => by rw [hiv]; exact hret) hfit room
  have hd : payload W.view pl = sp.data := by rw [hpl, hdata, hiv]
  obtain ⟨seg, hrender, hseg⟩ := render_of_span W s mid.body.tcb scale erel hi hspan hd
  obtain ⟨hp, hraw⟩ := render_shape W s e hrender hi hspan
  refine ⟨seg, svc, hrender, hseg, by rw [hp]; exact hex, hraw, ?_⟩
  exact ⟨{ mid.body with }, { mid.outlets with }, { mid.frame with serves := hserv },
    mid.staged, mid.releasing, mid.released, mid.owed⟩

/-- The octets of a list of queue entries are `dataCells` long. -/
theorem dataCells_length : ∀ l : List TcpSpec.Sent,
    TcpSpec.SendReach.dataCells l = (l.flatMap (·.data)).length
  | [] => rfl
  | s :: rest => by
    simp only [TcpSpec.SendReach.dataCells, List.flatMap_cons, List.length_append,
      dataCells_length rest]

/-- The retained text fits a `usize`: it is the outstanding text and the
unsent octets, at most the send buffer (`SendReach.Side`), and the send
buffer is the gather ring's length (`Body.gather`), a `Vec`'s. -/
theorem text_le_usize (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (b : Body W s t) {SS Y D : Nat} (side : TcpSpec.SendReach.Side SS Y D t) {base : Int}
    {text : List UInt8} (view : RangesView W s.ranges base text) : text.length ≤ Usize.max := by
  obtain ⟨base', text', view', -, -, -, htext', -⟩ := b.send
  have e : text = text' := by rw [view.text, view'.text]
  have hcap : t.sendCapacity ≤ Usize.max := by rw [← b.gather]; exact s.ranges.gather.property
  have hroom := side.room
  have hc := side.cap
  simp only [TcpSpec.SendReach.view] at hroom hc
  rw [dataCells_length] at hroom
  rw [e, htext', List.length_append]
  omega

/-- RFC 9293 sections 3.8 and 3.10.7.4 (`TcpSpec.render`), unit T5:
`RenderContract` (`Contracts.lean`). Rendering any queue entry related to
a spec entry over the retained text, in the middle of an event, gives the
spec's segment as the engine builds it (an exact payload, no SACK option)
and keeps `Mid`: a SYN, a FIN, an entry with text, a part of one. -/
theorem render_of (W : World B S) :
    RenderContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx base text e sp mid ins view erel fits
  obtain ⟨SS, Y, D, side⟩ := ins.2
  have room : e.len.val ≤ Usize.max := by
    have h1 : sp.data.length = e.len.val := erel.len.symm
    rw [erel.data, List.length_take] at h1
    have := text_le_usize W mid.body side view
    have : (List.drop (((textStart e : Nat) : Int) - base).toNat text).length ≤ text.length := by
      simp
    omega
  obtain ⟨seg, svc, h, hseg, hex, hraw, m⟩ :=
    render_mid W mid ins.1.wf.2.2.1.1 view erel (le_u64_max _ fits) room
  exact ⟨seg, _, h, hseg, hex, hraw, m⟩

#print axioms span_spec
#print axioms render_mid
#print axioms render_of
#print axioms span_of_64

end RenderAny

end TcpEngineRefines

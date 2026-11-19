import TcpEngineRefines.Send.Ranges

/-! # Releasing acknowledged text

The Send fork's `Ranges::release` against `RangesView` (`View/Send.lean`):
an acknowledgment of `position` releases every retained octet before it
(RFC 9293 section 3.10.7.4, fifth step: the acknowledged octets leave the
retransmission queue). The ranges are released first, whole ranges and
part of the oldest, then the front of the gather ring.

- `liveSlots_pop`: emptying the head slot and moving the head drops the
  oldest live slot.
- `release_ranges_loop_spec`: the loop over the ranges releases
  `min (ranges' text) (position - base)` octets, keeps every `RangesView`
  fact about the slots, and stops with no range left or at `position`.
- `ranges_release_spec`: `release position` gives the view of
  `text.drop k` from `base + k`, with `k = min text.length (position - base)`,
  and keeps the gather ring (Astra 14:41 TCP-H1: the gather ring's length
  is framed through release).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

section Release
variable {B S : Type} {SLOTS : Usize}

/-- The octets of the live ranges, the released prefix included. -/
def rangesFlat (view : B → Slice U8) (r : send.Ranges B SLOTS) : List UInt8 :=
  (liveSlots r).flatMap fun o => (o.map (octets view)).getD []

theorem rangesText_flat (view : B → Slice U8) (r : send.Ranges B SLOTS) :
    rangesText view r = (rangesFlat view r).drop r.skip.val := rfl

/-- Emptying the head slot and moving the head one place drops the oldest
live slot. -/
theorem liveSlots_pop (r r' : send.Ranges B SLOTS) (hh : r.head.val < SLOTS.val)
    (hl : 0 < r.len.val) (hl2 : r.len.val ≤ SLOTS.val)
    (x : Option (byte_stream.octets.Octets B)) (hs : r'.slots = r.slots.set r.head x)
    (hh' : r'.head.val = (r.head.val + 1) % SLOTS.val) (hl' : r'.len.val = r.len.val - 1) :
    liveSlots r' = (liveSlots r).tail := by
  obtain ⟨n, hn⟩ : ∃ n, r.len.val = n + 1 := ⟨r.len.val - 1, by omega⟩
  unfold liveSlots
  rw [hs, hh', hl', hn, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map,
    Nat.add_sub_cancel]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  simp only [Function.comp_apply, Array.set_val_eq]
  have e : ((r.head.val + 1) % SLOTS.val + j) % SLOTS.val =
      (r.head.val + (j + 1)) % SLOTS.val := by
    rw [Nat.mod_add_mod]; congr 1; omega
  have hne : r.head.val ≠ (r.head.val + (j + 1)) % SLOTS.val := by
    rw [mod_lt_two _ _ (by omega)]; split_ifs <;> omega
  rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-- The slot facts of `RangesView` the release loop keeps. -/
structure SlotsOk (W : World B S) (r : send.Ranges B SLOTS) : Prop where
  head : r.head.val < SLOTS.val
  len : r.len.val ≤ SLOTS.val
  present : ∀ o ∈ liveSlots r, o.isSome
  formed : ∀ o ∈ liveSlots r, ∀ x, o = some x → Formed W.view x
  skip : r.skip.val = 0 ∨ ∃ o, (liveSlots r).head? = some (some o) ∧
    r.skip.val < (octets W.view o).length

/-- The oldest live slot holds a formed range `o`, whose octets begin the
ranges' octets, and the released prefix lies inside it. -/
theorem head_slot (W : World B S) (r : send.Ranges B SLOTS) (ok_ : SlotsOk W r)
    (hl : 0 < r.len.val) :
    ∃ o rest, liveSlots r = some o :: rest ∧ Formed W.view o ∧
      rangesFlat W.view r = octets W.view o ++
        rest.flatMap (fun o => (o.map (octets W.view)).getD []) ∧
      r.skip.val ≤ (octets W.view o).length ∧
      r.slots.val[r.head.val]? = some (some o) := by
  have hsl : r.slots.val.length = SLOTS.val := r.slots.property
  obtain ⟨n, hn⟩ : ∃ n, r.len.val = n + 1 := ⟨r.len.val - 1, by omega⟩
  have hls : liveSlots r = r.slots.val.getD r.head.val none ::
      (List.range n).map (fun j => r.slots.val.getD ((r.head.val + (j + 1)) % SLOTS.val) none) := by
    unfold liveSlots
    rw [hn, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, Nat.mod_eq_of_lt ok_.head]
    rfl
  obtain ⟨o, ho⟩ : ∃ o, r.slots.val.getD r.head.val none = some o := by
    have := ok_.present _ (by rw [hls]; exact List.mem_cons_self)
    exact Option.isSome_iff_exists.mp this
  refine ⟨o, _, by rw [hls, ho], ok_.formed _ (by rw [hls, ho]; exact List.mem_cons_self) o rfl,
    ?_, ?_, ?_⟩
  · unfold rangesFlat; rw [hls, ho]; simp
  · rcases ok_.skip with h | ⟨o', ho', hlt⟩
    · omega
    · rw [hls, ho] at ho'
      simp only [List.head?_cons, Option.some.injEq] at ho'
      rw [ho']; omega
  · rw [List.getD_eq_getElem?_getD] at ho
    have := ok_.head
    rw [List.getElem?_eq_getElem (by omega)] at ho ⊢
    simp only [Option.getD_some] at ho
    rw [ho]

/-- Small bounds for the loop's index arithmetic. -/
theorem head_lt_slots (r : send.Ranges B SLOTS) (h : r.head.val < SLOTS.val) :
    r.head.val < r.slots.length := by
  have h2 : r.slots.val.length = SLOTS.val := r.slots.property
  show r.head.val < r.slots.val.length
  omega

theorem succ_le_max (h H : Usize) (hh : h.val < H.val) : h.val + (1#usize).val ≤ Usize.max := by
  have := H.hBounds
  scalar_tac

theorem one_le_of_pos (x : Usize) (h : 0 < x.val) : (1#usize).val ≤ x.val := by
  show 1 ≤ x.val; omega

set_option maxHeartbeats 1000000 in
/-- `release_ranges`' loop. It releases `k = min (ranges' text) (position -
base)` octets: the base moves up by `k`, `bytes` goes down by `k`, and the
ranges hold their text less its first `k` octets. The gather ring is not
touched, and the loop stops with no live range or at `position`. -/
theorem release_ranges_loop_spec (W : World B S) (p : U64) :
    ∀ (n : Nat) (r : send.Ranges B SLOTS), r.len.val = n → SlotsOk W r →
      (rangesText W.view r).length ≤ r.bytes.val →
      ∃ r' : send.Ranges B SLOTS,
        send.Ranges.release_ranges_loop W.asRef W.asMut W.clone r p =
          ok (r'.slots, r'.head, r'.len, r'.skip, r'.base, r'.bytes, r'.gather, r'.gather_head,
            r'.gathered) ∧
        SlotsOk W r' ∧
        r'.base.val = r.base.val + min (rangesText W.view r).length (p.val - r.base.val) ∧
        r'.bytes.val = r.bytes.val - min (rangesText W.view r).length (p.val - r.base.val) ∧
        rangesText W.view r' =
          (rangesText W.view r).drop (min (rangesText W.view r).length (p.val - r.base.val)) ∧
        r'.gather = r.gather ∧ r'.gather_head = r.gather_head ∧ r'.gathered = r.gathered ∧
        (r'.len.val = 0 ∨ p.val ≤ r'.base.val) := by
  intro n
  induction n with
  | zero =>
    intro r hn ok_ _
    have hz : liveSlots r = [] := by simp [liveSlots, hn]
    have ht : rangesText W.view r = [] := by simp [rangesText, hz]
    unfold send.Ranges.release_ranges_loop
    have : ¬ (r.len > 0#usize && r.base < p) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro h; have : 0 < r.len.val := h; omega
    simp only [this]
    exact ⟨r, rfl, ok_, by simp [ht], by simp [ht], by simp [ht], rfl, rfl, rfl, Or.inl hn⟩
  | succ n ih =>
    intro r hn ok_ hbytes
    by_cases hlt : r.base < p
    · have hlt' : r.base.val < p.val := hlt
      have hpos : r.len > 0#usize := by show 0 < r.len.val; omega
      obtain ⟨o, rest, hls, hfo, hflat, hskip, hslot⟩ := head_slot W r ok_ (by omega)
      have hwhole := formed_length W.view o hfo
      -- `range_len 0` is the oldest range's length.
      have hrl : send.Ranges.range_len W.asRef W.asMut W.clone r 0#usize =
          ok (OctetsProofs.length o) := by
        obtain ⟨at_, hat, hatv⟩ := ranges_slot_spec W r ok_.head 0#usize (by
          have := ok_.head; simp; omega)
        have hatv' : at_.val = r.head.val := by
          rw [hatv]; simp [Nat.mod_eq_of_lt ok_.head]
        unfold send.Ranges.range_len
        obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
          (Array.index_usize_spec r.slots at_ (by rw [hatv']; exact head_lt_slots r ok_.head))
        have hxo : x = some o := by
          have := head_lt_slots r ok_.head
          have h2 : r.slots.val[at_.val]? = some x := by
            rw [hxv]; exact List.getElem?_eq_getElem (by rw [hatv']; exact this)
          rw [hatv', hslot] at h2
          exact (Option.some.inj h2).symm
        simp only [hat, hx, hxo, bind_ok, OctetsProofs.len_spec]
      obtain ⟨whole, hwh⟩ : ∃ w, OctetsProofs.length o = w := ⟨_, rfl⟩
      rw [hwh] at hrl hwhole
      have hflen : (rangesText W.view r).length =
          (octets W.view o).length - r.skip.val +
            (rest.flatMap (fun o => (o.map (octets W.view)).getD [])).length := by
        rw [rangesText_flat, hflat, List.length_drop, List.length_append]; omega
      obtain ⟨left, hleft, hleftv⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := whole) (y := r.skip) (by rw [hwhole]; exact hskip))
      have el : left.val = whole.val - r.skip.val := hleftv.1
      obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := p) (y := r.base) (by omega))
      obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (min64_spec (UScalar.cast .U64 left) i1)
      rw [wide] at hi2v
      have hcount : (UScalar.cast .Usize i2).val = i2.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by have := left.hBounds; rw [hi2v]; scalar_tac)
      obtain ⟨count, hc⟩ : ∃ c, UScalar.cast .Usize i2 = c := ⟨_, rfl⟩
      rw [hc] at hcount
      have hcv : count.val = min left.val (p.val - r.base.val) := by
        rw [hcount, hi2v, hi1v.1]
      obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := r.skip) (y := count) (by
          rw [hcv, el]; have := whole.hBounds; scalar_tac))
      have hcast4 := wide count
      obtain ⟨i5, hi5, hi5v⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := r.base) (y := UScalar.cast .U64 count) (by
          rw [hcast4, hcv]; have := p.hBounds; scalar_tac))
      have hL : left.val ≤ (rangesText W.view r).length := by rw [hflen, el, hwhole]; omega
      obtain ⟨i7, hi7, hi7v⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := r.bytes) (y := UScalar.cast .U64 count) (by
          rw [hcast4, hcv]; omega))
      have e3 : i3.val = r.skip.val + count.val := hi3v
      have e5 : i5.val = r.base.val + count.val := by rw [hi5v, hcast4]
      have e7 : i7.val = r.bytes.val - count.val := by rw [hi7v.1, hcast4]
      unfold send.Ranges.release_ranges_loop
      simp only [hpos, hlt, Bool.and_self, decide_true, ↓reduceIte, hrl, hleft, lift, hi1, hi2,
        hc, hi3, hi5, hi7, bind_ok]
      by_cases hpop : i3 ≥ whole
      · -- The oldest range is released whole.
        have hpop' : whole.val ≤ i3.val := hpop
        have hcl : count.val = left.val := by omega
        have hlp : left.val ≤ p.val - r.base.val := by omega
        simp only [hpop, ↓reduceIte]
        obtain ⟨⟨o0, back⟩, hm, -, hback⟩ := TableProofs.ok_of_spec
          (Array.index_mut_usize_spec r.slots r.head (head_lt_slots r ok_.head))
        obtain ⟨i8, hi8, hi8v⟩ := TableProofs.ok_of_spec
          (Usize.add_spec (x := r.head) (y := 1#usize) (succ_le_max r.head SLOTS ok_.head))
        obtain ⟨i10, hi10, hi10v⟩ := TableProofs.ok_of_spec
          (Usize.sub_spec (x := r.len) (y := 1#usize) (one_le_of_pos r.len (by omega)))
        have hi8' : i8.val = r.head.val + 1 := by simpa using hi8v
        have hi10' : i10.val = r.len.val - 1 := by simpa using hi10v.1
        have hhd := ok_.head
        obtain ⟨i9, h9, h9v⟩ : ∃ i9 : Usize, (if i8 < SLOTS then ok i8 else ok 0#usize) = ok i9 ∧
            i9.val = (r.head.val + 1) % SLOTS.val := by
          by_cases h : i8 < SLOTS
          · have h' : i8.val < SLOTS.val := h
            exact ⟨i8, by simp only [h, ↓reduceIte], by rw [hi8', Nat.mod_eq_of_lt (by omega)]⟩
          · have h' : ¬ i8.val < SLOTS.val := h
            exact ⟨0#usize, by simp only [h, ↓reduceIte], by
              rw [show r.head.val + 1 = SLOTS.val by omega, Nat.mod_self]; rfl⟩
        simp only [hm, hi8, h9, hi10, bind_ok, core.option.Option.take]
        let r1 : send.Ranges B SLOTS :=
          { r with slots := back none, head := i9, len := i10, skip := 0#usize, base := i5, bytes := i7 }
        have hl1 : liveSlots r1 = rest := by
          rw [liveSlots_pop r r1 ok_.head (by omega) ok_.len none (by simp [r1, hback])
            (by simp [r1, h9v]) (by simp [r1, hi10']), hls]
          rfl
        have ok1 : SlotsOk W r1 :=
          { head := by show i9.val < SLOTS.val; rw [h9v]; exact Nat.mod_lt _ (by omega)
            len := by show i10.val ≤ SLOTS.val; have := ok_.len; omega
            present := by
              rw [hl1]; intro x hx
              exact ok_.present x (by rw [hls]; exact List.mem_cons_of_mem _ hx)
            formed := by
              rw [hl1]; intro x hx
              exact ok_.formed x (by rw [hls]; exact List.mem_cons_of_mem _ hx)
            skip := Or.inl rfl }
        have ht1 : rangesText W.view r1 = (rangesText W.view r).drop left.val := by
          rw [rangesText_flat, rangesText_flat, hflat]
          show (rangesFlat W.view r1).drop 0 = _
          rw [List.drop_zero, List.drop_drop]
          unfold rangesFlat
          rw [hl1, show r.skip.val + left.val = (octets W.view o).length by omega, List.drop_left]
        have hr1b : r1.base = i5 := rfl
        have hr1y : r1.bytes = i7 := rfl
        have hb1 : (rangesText W.view r1).length ≤ r1.bytes.val := by
          rw [ht1, List.length_drop, hr1y]; omega
        obtain ⟨r', hr', ok', hbase, hby, htext, hg, hgh, hgd, hend⟩ :=
          ih r1 (by show i10.val = n; omega) ok1 hb1
        refine ⟨r', hr', ok', ?_, ?_, ?_, hg, hgh, hgd, hend⟩
        · rw [hbase, ht1, List.length_drop, hr1b]; omega
        · rw [hby, ht1, List.length_drop, hr1b, hr1y]; omega
        · rw [htext, ht1, List.drop_drop, List.length_drop, hr1b]; congr 1; omega
      · -- Part of the oldest range is released, up to `position`.
        have hpop' : ¬ whole.val ≤ i3.val := hpop
        simp only [hpop, ↓reduceIte]
        have hcp : count.val = p.val - r.base.val := by omega
        let r1 : send.Ranges B SLOTS := { r with skip := i3, base := i5, bytes := i7 }
        have hstop : send.Ranges.release_ranges_loop W.asRef W.asMut W.clone r1 p =
            ok (r1.slots, r1.head, r1.len, r1.skip, r1.base, r1.bytes, r1.gather, r1.gather_head,
              r1.gathered) := by
          unfold send.Ranges.release_ranges_loop
          have : ¬ (r1.len > 0#usize && r1.base < p) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
            intro _ h; have : i5.val < p.val := h; omega
          simp only [this, Bool.false_eq_true, ↓reduceIte]
        refine ⟨r1, hstop, ?_, ?_, ?_, ?_, rfl, rfl, rfl, Or.inr (by show p.val ≤ i5.val; omega)⟩
        · exact
            { head := ok_.head
              len := ok_.len
              present := ok_.present
              formed := ok_.formed
              skip := Or.inr ⟨o, by rw [show liveSlots r1 = liveSlots r from rfl, hls]; rfl, by
                show i3.val < _; omega⟩ }
        · show i5.val = _; omega
        · show i7.val = _; omega
        · have hk : min (rangesText W.view r).length (p.val - r.base.val) = count.val := by omega
          rw [hk, rangesText_flat, rangesText_flat]
          show (rangesFlat W.view r).drop i3.val = _
          rw [List.drop_drop, e3]
    · have hge : p.val ≤ r.base.val := by
        have : ¬ r.base.val < p.val := hlt; omega
      unfold send.Ranges.release_ranges_loop
      have : ¬ (r.len > 0#usize && r.base < p) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro _ h; exact hlt h
      simp only [this]
      have hz : p.val - r.base.val = 0 := by omega
      exact ⟨r, rfl, ok_, by simp [hz], by simp [hz], by simp [hz], rfl, rfl, rfl,
        Or.inr hge⟩


/-- Moving the gather ring's head `count` places forward drops the first
`count` gathered octets. -/
theorem gatherText_advance (r r' : send.Ranges B SLOTS) (hg : r'.gather = r.gather)
    (count : Nat)
    (hh : r'.gather_head.val % r.gather.val.length =
      (r.gather_head.val + count) % r.gather.val.length)
    (hd : r'.gathered.val = r.gathered.val - count) :
    gatherText r' = (gatherText r).drop count := by
  unfold gatherText
  rw [hg, hd]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
  congr 2
  rw [Nat.add_mod, hh, ← Nat.add_mod, Nat.add_assoc]

/-- `Ranges::release position`: the view of the retained text less its
first `k` octets, from `base + k`, where `k = min text.length (position -
base)`: every retained octet before `position` is released and no other.
The gather ring is kept. -/
theorem ranges_release_spec (W : World B S) (r : send.Ranges B SLOTS) (base : Int)
    (text : List UInt8) (view : RangesView W r base text) (p : U64) :
    ∃ r', send.Ranges.release W.asRef W.asMut W.clone r p = ok r' ∧
      RangesView W r' (base + (min text.length ((p.val : Int) - base).toNat : Nat))
        (text.drop (min text.length ((p.val : Int) - base).toNat)) ∧
      r'.gather = r.gather := by
  have hbase := view.base
  have hpb : ((p.val : Int) - base).toNat = p.val - r.base.val := by omega
  rw [hpb]
  have ok0 : SlotsOk W r := ⟨view.head, view.len, view.present, view.formed, view.skip⟩
  have htext := view.text
  have hRl : (rangesText W.view r).length ≤ r.bytes.val := by
    rw [view.bytes, htext, List.length_append]; omega
  obtain ⟨r1, hr1, ok1, hb1, hy1, ht1, hg1, hgh1, hgd1, hend⟩ :=
    release_ranges_loop_spec W p r.len.val r rfl ok0 hRl
  have hrr : send.Ranges.release_ranges W.asRef W.asMut W.clone r p = ok r1 := by
    unfold send.Ranges.release_ranges
    simp only [hr1, bind_ok]
    rfl
  have hgl : (gatherText r).length = r.gathered.val := by simp [gatherText]
  have hlen : text.length = (rangesText W.view r).length + r.gathered.val := by
    rw [htext, List.length_append, hgl]
  have hbytes : r.bytes.val = text.length := view.bytes
  unfold send.Ranges.release
  simp only [hrr, bind_ok]
  by_cases hcond : (r1.len = 0#usize && r1.gathered > 0#usize) && r1.base < p
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hl0, hgp⟩, hbp⟩ := hcond
    have hl0' : r1.len.val = 0 := by rw [hl0]; rfl
    have hgp' : 0 < r1.gathered.val := hgp
    have hbp' : r1.base.val < p.val := hbp
    -- No range is left, so every ranged octet was released.
    have hr1t : rangesText W.view r1 = [] := by simp [rangesText, liveSlots, hl0']
    have hkR : min (rangesText W.view r).length (p.val - r.base.val) =
        (rangesText W.view r).length := by
      have := congrArg List.length ht1
      rw [hr1t, List.length_drop] at this
      simp only [List.length_nil] at this
      omega
    rw [hkR] at hb1 hy1
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := p) (y := r1.base) (by omega))
    obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
      (min64_spec (UScalar.cast .U64 r1.gathered) i1)
    rw [wide] at hi2v
    have hcount : (UScalar.cast .Usize i2).val = i2.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := r1.gathered.hBounds; rw [hi2v]; scalar_tac)
    obtain ⟨count, hc⟩ : ∃ c, UScalar.cast .Usize i2 = c := ⟨_, rfl⟩
    rw [hc] at hcount
    have hcv : count.val = min r1.gathered.val (p.val - r1.base.val) := by
      rw [hcount, hi2v, hi1v.1]
    have hgd : r1.gathered.val = r.gathered.val := by rw [hgd1]
    have hghl : r1.gather_head.val ≤ (alloc.vec.Vec.len r1.gather).val := by
      rw [hgh1, hg1]; simpa using view.gatherHead
    have hcl : count.val ≤ (alloc.vec.Vec.len r1.gather).val := by
      have := view.gathered
      have hc0 : (alloc.vec.Vec.len r.gather).val = r.gather.val.length := by simp
      rw [hg1, hc0]; omega
    obtain ⟨i4, hi4, hi4a, hi4b, hi4c⟩ := ring_index_spec r1.gather_head count
      (alloc.vec.Vec.len r1.gather) hghl hcl
    obtain ⟨i5, hi5, hi5v⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := r1.gathered) (y := count) (by omega))
    have hcast := wide count
    obtain ⟨i7, hi7, hi7v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := r1.base) (y := UScalar.cast .U64 count) (by
        rw [hcast, hcv]; have := p.hBounds; scalar_tac))
    obtain ⟨i9, hi9, hi9v⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := r1.bytes) (y := UScalar.cast .U64 count) (by
        rw [hcast, hcv, hy1]; omega))
    simp only [lift, hi1, hi2, hc, hi4, hi5, hi7, hi9, bind_ok]
    refine ⟨_, rfl, ?_, hg1⟩
    have hk : min text.length (p.val - r.base.val) =
        (rangesText W.view r).length + count.val := by omega
    rw [hk]
    have hcap : (alloc.vec.Vec.len r1.gather).val = r.gather.val.length := by
      rw [hg1]; simp
    let r2 : send.Ranges B SLOTS := { r1 with base := i7, bytes := i9, gather_head := i4, gathered := i5 }
    have hgt : gatherText r2 = (gatherText r).drop count.val := by
      have e := gatherText_advance r r2 hg1 count.val ?_ (by
          show i5.val = _; rw [hi5v.1, hgd])
      · exact e
      · show i4.val % _ = _
        rw [hcap, hgh1] at hi4a hi4b
        by_cases hw : r.gather_head.val + count.val < r.gather.val.length
        · rw [hi4a hw]
        · rw [hi4b (by omega)]
          conv => rhs; rw [show r.gather_head.val + count.val =
            (r.gather_head.val + count.val - r.gather.val.length) + r.gather.val.length by omega]
          rw [Nat.add_mod_right]
    exact
      { head := ok1.head
        len := ok1.len
        present := ok1.present
        formed := ok1.formed
        skip := ok1.skip
        gatherHead := by show i4.val ≤ _; rw [hg1, ← hcap]; exact hi4c
        gathered := by show i5.val ≤ _; rw [hi5v.1, hg1, hgd]; have := view.gathered; omega
        base := by show (i7.val : Int) = _; rw [hi7v, hcast, hb1]; push_cast; omega
        bytes := by
          show i9.val = _
          rw [hi9v.1, hcast, hy1, List.length_drop, hbytes]; omega
        text := by
          show text.drop _ = rangesText W.view r1 ++ gatherText r2
          rw [htext, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
            Nat.add_sub_cancel_left, hgt, hr1t, List.nil_append] }
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨r1, rfl, ?_, hg1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcond
    -- What the loop released is all that is released.
    have hk : min text.length (p.val - r.base.val) =
        min (rangesText W.view r).length (p.val - r.base.val) := by
      rcases hend with h0 | hge
      · by_cases hbp : r1.base.val < p.val
        · have hg0 : r1.gathered.val = 0 := by
            have h0' : r1.len = 0#usize := UScalar.eq_of_val_eq (by simp [h0])
            by_contra hne
            exact hcond ⟨h0', by show 0 < r1.gathered.val; omega⟩ hbp
          rw [hgd1] at hg0
          omega
        · omega
      · omega
    rw [hk]
    have hdrop : text.drop (min (rangesText W.view r).length (p.val - r.base.val)) =
        rangesText W.view r1 ++ gatherText r1 := by
      rw [htext, List.drop_append_of_le_length (by omega), ← ht1]
      unfold gatherText
      rw [hg1, hgh1, hgd1]
    exact
      { head := ok1.head
        len := ok1.len
        present := ok1.present
        formed := ok1.formed
        skip := ok1.skip
        gatherHead := by rw [hg1, hgh1]; exact view.gatherHead
        gathered := by rw [hg1, hgd1]; exact view.gathered
        base := by rw [hb1]; push_cast; omega
        bytes := by rw [hy1, List.length_drop, hbytes]
        text := hdrop }

#print axioms release_ranges_loop_spec
#print axioms ranges_release_spec

end Release

end TcpEngineRefines

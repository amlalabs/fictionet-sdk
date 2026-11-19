import Http2EngineDrains

/-! # Connection errors refine the spec

The translated `Http2::step` on `SettingsTimeout`, `DecoderError` and
`CompressionFailure` (engines/http2/src) against the spec's `settingsTimeout`,
`decoderError` and `compressionFailure` (`Interface.attempted`, through
`Advance` and `Fail`, RFC 9113 sections 5.4.1, 6.5.3 and 6.8). From every
state the relation `Represents` holds in, and the spec's memory bound
(`Memory.Bounded`, which every reachable spec state meets), the step
returns, is the spec's default-option `advance` (`Taken`), and keeps the
relation. These inputs are not local submissions: the spec accepts them in
every state and so does the engine.

On a connection error the engine drops every queued transmission except a
SETTINGS frame of the preface not yet started, queues GOAWAY and the
transport close, reports the error and then a tunnel reset for each active
tunnel in identifier order, and drops the open field block.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineTable Http2EngineSweep Http2EngineSteps Http2EngineWire
  Http2EngineStarts Http2EngineDrains
open Http2Spec Http2Spec.Interface

namespace Http2EngineFail

/-! ## Rings -/

/-- Reading the item `i` places after the head. -/
theorem get_spec {T : Type} (r : Fifo T) (xs : List T) (h : RingHolds r xs) (i : Usize) :
    fictionet_engine_http2.ring.Ring.get r i = ok xs[i.val]? := by
  unfold fictionet_engine_http2.ring.Ring.get
  by_cases hi : i.val < xs.length
  · have hn : ¬ i >= r.len := by
      intro e; have := (UScalar.le_equiv _ _).mp e; rw [h.len] at this; omega
    have hh : r.head.val < r.slots.val.length := by
      rcases h.head with hh | hh
      · exact hh
      · have := h.fits; omega
    have hil : i.val < r.slots.val.length := lt_of_lt_of_le hi h.fits
    obtain ⟨p, hp, hpv⟩ := place_spec r i hh hil
    have hpl : p.val < r.slots.val.length := by rw [hpv]; exact Nat.mod_lt _ (by omega)
    have hit := h.items i.val hi
    rw [← hpv, List.getElem?_eq_getElem hpl] at hit
    simp only [hn, ↓reduceIte, hp, bind_ok, index_ok _ _ hpl, Option.some.inj hit,
      List.getElem?_eq_getElem hi]
  · have hn : i >= r.len := (UScalar.le_equiv _ _).mpr (by rw [h.len]; omega)
    simp [hn, List.getElem?_eq_none (show xs.length ≤ i.val by omega)]

/-- Reading the head. -/
theorem front_spec {T : Type} (r : Fifo T) (xs : List T) (h : RingHolds r xs) :
    fictionet_engine_http2.ring.Ring.front r = ok xs.head? := by
  unfold fictionet_engine_http2.ring.Ring.front
  cases xs with
  | nil =>
    have hl : r.len = 0#usize := UScalar.eq_of_val_eq (by rw [h.len]; rfl)
    simp [hl]
  | cons y ys =>
    have hn : r.len ≠ 0#usize := by
      intro e; have := congrArg UScalar.val e; rw [h.len] at this; simp at this
    have hh : r.head.val < r.slots.val.length := by
      rcases h.head with hh | hh
      · exact hh
      · have := h.fits; simp at this; omega
    have hy := h.items 0 (by simp)
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hh, List.getElem_cons_zero,
      List.getElem?_eq_getElem hh] at hy
    simp [hn, index_ok _ _ hh, Option.some.inj hy]

theorem keep_loop_spec {T : Type} (keep : Usize) :
    ∀ (k : Nat) (r : Fifo T) (xs : List T), r.len.val - keep.val = k → RingHolds r xs →
      ∃ v l, fictionet_engine_http2.ring.Ring.keep_loop r keep = ok (v, r.head, l) ∧
        RingHolds (⟨v, r.head, l⟩ : Fifo T) (xs.take keep.val) ∧
        v.val.length = r.slots.val.length := by
  intro k
  induction k with
  | zero =>
    intro r xs hk h
    rw [fictionet_engine_http2.ring.Ring.keep_loop]
    have hn : ¬ r.len > keep := by intro e; have := (UScalar.lt_equiv _ _).mp e; omega
    simp only [hn, ↓reduceIte]
    refine ⟨r.slots, r.len, rfl, ?_, rfl⟩
    have : xs.take keep.val = xs := List.take_of_length_le (by rw [← h.len]; omega)
    rw [this]; exact h
  | succ k ih =>
    intro r xs hk h
    rw [fictionet_engine_http2.ring.Ring.keep_loop]
    have hgt : r.len > keep := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨i, hi, hiv⟩ := usize_sub r.len 1#usize (by simp; omega)
    replace hiv : i.val = xs.length - 1 := by rw [hiv, h.len]; rfl
    have hpos : 0 < xs.length := by rw [← h.len]; omega
    have hh : r.head.val < r.slots.val.length := by
      rcases h.head with hh | hh
      · exact hh
      · have := h.fits; omega
    have hil : i.val < r.slots.val.length := by have := h.fits; omega
    obtain ⟨p, hp, hpv⟩ := place_spec r i hh hil
    have hpl : p.val < r.slots.val.length := by rw [hpv]; exact Nat.mod_lt _ (by omega)
    simp only [hgt, ↓reduceIte, hi, hp, bind_ok, index_mut_ok _ _ hpl]
    have hset : (alloc.vec.Vec.set r.slots p none).val = r.slots.val.set p.val none := by
      simp [alloc.vec.Vec.set_val_eq]
    have h1 : RingHolds ({ r with slots := alloc.vec.Vec.set r.slots p none, len := i } : Fifo T)
        (xs.take i.val) := by
      refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
      · show i.val = (xs.take i.val).length
        simp only [List.length_take]; omega
      · show (xs.take i.val).length ≤ (alloc.vec.Vec.set r.slots p none).val.length
        simp only [List.length_take, hset, List.length_set]; have := h.fits; omega
      · show r.head.val < (alloc.vec.Vec.set r.slots p none).val.length ∨ _
        simp only [hset, List.length_set]; exact Or.inl hh
      simp only [List.length_take] at hj
      have hj' : j < xs.length := by omega
      simp only [hset, List.length_set, List.getElem_take]
      rw [List.getElem?_set_ne]
      · exact h.items j hj'
      · intro e
        rw [hpv] at e
        have hn := h.fits
        by_cases hb : r.head.val + j < r.slots.val.length <;>
          by_cases hb' : r.head.val + i.val < r.slots.val.length
        · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at e; omega
        · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at e; omega
        · omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
    obtain ⟨v, l, hrun, hv, hvl⟩ := ih _ _ (by have := h.len; show i.val - keep.val = k; omega) h1
    refine ⟨v, l, hrun, ?_, by rw [hvl]; simp [hset]⟩
    rw [List.take_take, Nat.min_eq_left (by have := h.len; omega)] at hv
    exact hv

/-- Dropping every item after the first `keep`. -/
theorem keep_spec {T : Type} (r : Fifo T) (xs : List T) (h : RingHolds r xs) (keep : Usize) :
    ∃ r', fictionet_engine_http2.ring.Ring.keep r keep = ok r' ∧
      RingHolds r' (xs.take keep.val) ∧ r'.slots.val.length = r.slots.val.length := by
  obtain ⟨v, l, hrun, hv, hvl⟩ := keep_loop_spec keep _ r xs rfl h
  exact ⟨_, by simp [fictionet_engine_http2.ring.Ring.keep, hrun], hv, hvl⟩

/-! ## The dropped octets -/

theorem sum_drop_le {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (n : Nat), ((xs.drop n).map f).sum ≤ (xs.map f).sum
  | [], _ => by simp
  | _ :: _, 0 => le_refl _
  | x :: xs, n + 1 => by
    simp only [List.drop_succ_cons, List.map_cons, List.sum_cons]
    have := sum_drop_le f xs n; omega

theorem bytes_after_loop_spec (bytes : B → List UInt8) (role : fictionet_engine_http2.Role)
    (wire : Fifo (fictionet_engine_http2.Transmission B))
    (ws : List (fictionet_engine_http2.Transmission B))
    (h : RingHolds wire ws) (hagree : ∀ w ∈ ws, ∃ fs, lengthsAgree bytes fs w) :
    ∀ (k : Nat) (at_ : Usize) (d : U64), ws.length - at_.val = k →
      d.val + wireOctets bytes role (ws.drop at_.val) ≤ U64.max →
      ∃ n : U64, fictionet_engine_http2.bytes_after_loop wire role at_ d = ok n ∧
        n.val = d.val + wireOctets bytes role (ws.drop at_.val) := by
  intro k
  induction k with
  | zero =>
    intro at_ d hk _
    rw [fictionet_engine_http2.bytes_after_loop]
    have hge : ws.length ≤ at_.val := by omega
    have hn : ¬ at_ < wire.len := by
      intro e; have := (UScalar.lt_equiv _ _).mp e; rw [h.len] at this; omega
    simp only [fictionet_engine_http2.ring.Ring.impl.len, bind_ok, hn, ↓reduceIte]
    refine ⟨d, rfl, ?_⟩
    simp [wireOctets, List.drop_eq_nil_of_le hge]
  | succ k ih =>
    intro at_ d hk hb
    rw [fictionet_engine_http2.bytes_after_loop]
    have hlt : at_.val < ws.length := by omega
    have hc : at_ < wire.len := (UScalar.lt_equiv _ _).mpr (by rw [h.len]; exact hlt)
    have hw : wireOctets bytes role (ws.drop at_.val) =
        bytesOf bytes role ws[at_.val] + wireOctets bytes role (ws.drop (at_.val + 1)) := by
      unfold wireOctets; rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons]
    rw [hw] at hb
    obtain ⟨fs, hfs⟩ := hagree _ (List.getElem_mem hlt)
    obtain ⟨n1, hn1, hn1v⟩ := bytes_spec bytes role ws[at_.val] fs hfs (by scalar_tac)
    have htb : fictionet_engine_http2.transmission_bytes wire role at_ = ok n1 := by
      unfold fictionet_engine_http2.transmission_bytes
      rw [get_spec wire ws h at_, List.getElem?_eq_getElem hlt]
      simp [hn1]
    obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec (U64.add_spec (x := d) (y := n1) (by scalar_tac))
    obtain ⟨a1, ha1, ha1v⟩ := usize_add at_ 1#usize (by
      have := h.fits; have := wire.slots.property; simp; scalar_tac)
    replace ha1v : a1.val = at_.val + 1 := by rw [ha1v]; rfl
    simp only [fictionet_engine_http2.ring.Ring.impl.len, bind_ok, hc, ↓reduceIte, htb, hd1, ha1]
    obtain ⟨n, hrun, hnv⟩ := ih a1 d1 (by omega) (by rw [hd1v, ha1v]; omega)
    exact ⟨n, hrun, by rw [hnv, hd1v, ha1v, hw]; omega⟩

/-- The octets of the transmissions after the first `keep`. -/
theorem bytes_after_spec (bytes : B → List UInt8) (role : fictionet_engine_http2.Role)
    (wire : Fifo (fictionet_engine_http2.Transmission B))
    (ws : List (fictionet_engine_http2.Transmission B))
    (h : RingHolds wire ws) (hagree : ∀ w ∈ ws, ∃ fs, lengthsAgree bytes fs w) (keep : Usize)
    (hb : wireOctets bytes role ws ≤ U64.max) :
    ∃ n : U64, fictionet_engine_http2.bytes_after wire role keep = ok n ∧
      n.val = wireOctets bytes role (ws.drop keep.val) := by
  have hle : wireOctets bytes role (ws.drop keep.val) ≤ wireOctets bytes role ws :=
    sum_drop_le _ ws keep.val
  obtain ⟨n, hrun, hnv⟩ := bytes_after_loop_spec bytes role wire ws h hagree _ keep 0#u64 rfl
    (by simp; omega)
  exact ⟨n, by simp [fictionet_engine_http2.bytes_after, hrun], by rw [hnv]; simp⟩

/-! ## The wire's field storage -/

/-- What the transmission `at` places after the head carries
(`transmission_carried`): nothing past the end of the queue. -/
theorem transmission_carried_spec (bytes : B → List UInt8)
    (wire : Fifo (fictionet_engine_http2.Transmission B))
    (ws : List (fictionet_engine_http2.Transmission B))
    (h : RingHolds wire ws) (hagree : ∀ w ∈ ws, ∃ fs, lengthsAgree bytes fs w) (at_ : Usize) :
    ∃ (n : U32) (o : U64), fictionet_engine_http2.transmission_carried wire at_ = ok (n, o) ∧
      n.val = (wireCarried (ws.drop at_.val |>.take 1)).2 ∧
      o.val = (wireCarried (ws.drop at_.val |>.take 1)).1 := by
  unfold fictionet_engine_http2.transmission_carried
  rw [get_spec wire ws h at_]
  by_cases hlt : at_.val < ws.length
  · have e : (ws.drop at_.val).take 1 = [ws[at_.val]] := by
      rw [List.drop_eq_getElem_cons hlt]; rfl
    rw [List.getElem?_eq_getElem hlt, e]
    obtain ⟨fs, hfs⟩ := hagree _ (List.getElem_mem hlt)
    obtain ⟨n, o, hc, hnv, hov⟩ := Http2EngineDrains.carried_spec bytes ws[at_.val] fs hfs
    refine ⟨n, o, by simp [hc], ?_, ?_⟩ <;> simp [wireCarried, hnv, hov]
  · rw [List.getElem?_eq_none (by omega), List.drop_eq_nil_of_le (by omega)]
    exact ⟨0#u32, 0#u64, by simp, rfl, rfl⟩

theorem wireCarried_drop (ws : List (fictionet_engine_http2.Transmission B)) (i : Nat) :
    wireCarried (ws.drop i) =
      ((wireCarried ((ws.drop i).take 1)).1 + (wireCarried (ws.drop (i + 1))).1,
        (wireCarried ((ws.drop i).take 1)).2 + (wireCarried (ws.drop (i + 1))).2) := by
  have e := wireCarried_append ((ws.drop i).take 1) ((ws.drop i).drop 1)
  rw [List.take_append_drop, List.drop_drop] at e
  rw [e, Nat.add_comm i 1]

/-- The fields the first `keep` queued transmissions carry, and their name
and value octets: what they carry together (`wireCarried`). -/
theorem fields_before_loop_spec (bytes : B → List UInt8)
    (wire : Fifo (fictionet_engine_http2.Transmission B))
    (ws : List (fictionet_engine_http2.Transmission B))
    (h : RingHolds wire ws) (hagree : ∀ w ∈ ws, ∃ fs, lengthsAgree bytes fs w) (keep : Usize) :
    ∀ (k : Nat) (at_ f : Usize) (o : U64), keep.val - at_.val = k →
      f.val + (wireCarried ((ws.take keep.val).drop at_.val)).2 ≤ 2 ^ 28 →
      o.val + (wireCarried ((ws.take keep.val).drop at_.val)).1 ≤ 2 ^ 28 →
      ∃ (f' : Usize) (o' : U64), fictionet_engine_http2.fields_before_loop wire keep at_ f o =
          ok (f', o') ∧
        f'.val = f.val + (wireCarried ((ws.take keep.val).drop at_.val)).2 ∧
        o'.val = o.val + (wireCarried ((ws.take keep.val).drop at_.val)).1 := by
  intro k
  induction k with
  | zero =>
    intro at_ f o hk _ _
    rw [fictionet_engine_http2.fields_before_loop]
    have hn : ¬ at_ < keep := by intro e; have := (UScalar.lt_equiv _ _).mp e; omega
    have hnil : (ws.take keep.val).drop at_.val = [] := List.drop_eq_nil_of_le (by simp; omega)
    refine ⟨f, o, by simp [hn], ?_, ?_⟩ <;> simp [hnil, wireCarried]
  | succ k ih =>
    intro at_ f o hk hf ho
    rw [fictionet_engine_http2.fields_before_loop]
    have hc : at_ < keep := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨cn, co, hcar, hcnv, hcov⟩ := transmission_carried_spec bytes wire ws h hagree at_
    have hone : (ws.drop at_.val).take 1 = ((ws.take keep.val).drop at_.val).take 1 := by
      rw [List.drop_take, List.take_take]
      congr 1; omega
    rw [hone] at hcnv hcov
    have hsplit := wireCarried_drop (ws.take keep.val) at_.val
    rw [hsplit] at hf ho
    simp only at hf ho
    obtain ⟨f1, hf1, hf1v⟩ := usize_add f (UScalar.cast .Usize cn) (by
      rw [Http2EngineClassify.cast_u32_usize, hcnv]; have := usize_max_ge; omega)
    rw [Http2EngineClassify.cast_u32_usize] at hf1v
    obtain ⟨o1, ho1, ho1v⟩ := ok_of_spec (U64.add_spec (x := o) (y := co) (by rw [hcov]; scalar_tac))
    obtain ⟨a1, ha1, ha1v⟩ := usize_add at_ 1#usize (by
      have := keep.hBounds; simp; scalar_tac)
    replace ha1v : a1.val = at_.val + 1 := by rw [ha1v]; rfl
    obtain ⟨f', o', hrun, hf'v, ho'v⟩ := ih a1 f1 o1 (by omega)
      (by rw [hf1v, ha1v, hcnv]; omega) (by rw [ho1v, ha1v, hcov]; omega)
    refine ⟨f', o', ?_, ?_, ?_⟩
    · simp only [hc, ↓reduceIte, hcar, bind_ok]
      show (do
        let i ← lift (UScalar.cast .Usize cn)
        let fields1 ← f + i
        let octets1 ← o + co
        let at1 ← at_ + 1#usize
        fictionet_engine_http2.fields_before_loop wire keep at1 fields1 octets1) = ok (f', o')
      simp [lift, hf1, ho1, ha1, hrun]
    · rw [hf'v, hf1v, ha1v, hsplit, hcnv]; simp only; omega
    · rw [ho'v, ho1v, ha1v, hsplit, hcov]; simp only; omega

theorem fields_before_spec (bytes : B → List UInt8)
    (wire : Fifo (fictionet_engine_http2.Transmission B))
    (ws : List (fictionet_engine_http2.Transmission B))
    (h : RingHolds wire ws) (hagree : ∀ w ∈ ws, ∃ fs, lengthsAgree bytes fs w) (keep : Usize)
    (hb1 : (wireCarried ws).1 ≤ 2 ^ 28) (hb2 : (wireCarried ws).2 ≤ 2 ^ 28) :
    ∃ (f : Usize) (o : U64), fictionet_engine_http2.fields_before wire keep = ok (f, o) ∧
      f.val = (wireCarried (ws.take keep.val)).2 ∧ o.val = (wireCarried (ws.take keep.val)).1 := by
  have hle := wireCarried_le_take ws keep.val
  obtain ⟨f, o, hrun, hfv, hov⟩ := fields_before_loop_spec bytes wire ws h hagree keep _ 0#usize
    0#usize 0#u64 rfl (by simp; omega) (by simp; omega)
  exact ⟨f, o, hrun, by simpa using hfv, by simpa using hov⟩

/-- `ByteRing::keep`: every octet after the first `keep` leaves. -/
theorem byte_keep_spec (r : Octets) (bs : List U8) (h : OctetsHold r bs) (keep : Usize) :
    ∃ r', fictionet_engine_http2.octets.ByteRing.keep r keep = ok r' ∧
      OctetsHold r' (bs.take keep.val) ∧ r'.bytes = r.bytes := by
  unfold fictionet_engine_http2.octets.ByteRing.keep
  by_cases hk : keep < r.len
  · have hv := (UScalar.lt_equiv _ _).mp hk
    rw [h.len] at hv
    refine ⟨{ r with len := keep }, by simp [hk], ⟨by simp; omega, by simp; have := h.fits; omega,
      h.head, fun i hi => ?_⟩, rfl⟩
    simp only [List.length_take] at hi
    rw [List.getElem_take]
    exact h.items i (by omega)
  · have hv := (UScalar.lt_equiv keep r.len).not.mp hk
    rw [h.len] at hv
    refine ⟨r, by simp [hk], ?_, rfl⟩
    rw [List.take_of_length_le (by omega)]; exact h

/-! ## The stored identifiers, in order -/

theorem order_mem_lt (t : Table) (hs : Slots t) (s : Usize) (hm : s ∈ order t) :
    s.val < t.order.val.length := by
  have : s.val ∈ ((order t) ++ (freeSlots t)).map (·.val) :=
    List.mem_map.mpr ⟨s, List.mem_append_left _ hm, rfl⟩
  rw [hs.partition.mem_iff] at this
  exact List.mem_range.mp this

theorem slot_unique (t : Table) (hs : Slots t) (s s' : Usize) (hm : s ∈ order t)
    (hm' : s' ∈ order t) (he : idOf t s = idOf t s') : s = s' := by
  have hnd : ((order t).map (idOf t)).Nodup :=
    (List.pairwise_map.mpr hs.sorted).imp (fun h => Nat.ne_of_lt h)
  exact List.inj_on_of_nodup_map hnd hm hm' he

theorem slotOf_eq (t : Table) (hs : Slots t) (s : Usize) (hm : s ∈ order t) :
    slotOf t (idOf t s) = some s := by
  unfold slotOf
  cases hf : (order t).find? (fun r => idOf t r = idOf t s) with
  | none =>
    have := List.find?_eq_none.mp hf s hm
    simp at this
  | some r =>
    have hr := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [decide_eq_true_eq] at he
    rw [slot_unique t hs r s hr hm he]

theorem recordOf_at (t : Table) (s : Usize) (h : s.val < t.records.val.length) :
    recordOf t s = stream t.records.val[s.val] := by
  simp [recordOf, List.getElem?_eq_getElem h]

/-- The spec's identifiers of records meeting `P`, up to `high`, in the order
`keys` lists them, are the stored ones meeting it, ascending: `P` fails for
the default record, and every stored identifier is at most `high`. -/
theorem keys_filter (t : Table) (hs : Slots t) (r : Records Http2Spec.Stream)
    (hr : RecordsAre t r) (P : Http2Spec.Stream → Bool) (hP : P {} = false) (high : Nat)
    (hhigh : ∀ s ∈ order t, idOf t s ≤ high) :
    (r.keys high).filter (fun k => P (r k)) =
      ((order t).filter (fun s => P (recordOf t s))).map (idOf t) := by
  obtain ⟨⟨m, rfl, -⟩, hget⟩ := hr
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · have hk : m.keys.Pairwise (· < ·) :=
      m.ordered_keys.imp (fun h => Nat.compare_eq_lt.mp h)
    exact hk.sublist (List.filter_sublist.trans List.filter_sublist)
  · exact List.pairwise_map.mpr (hs.sorted.sublist List.filter_sublist)
  · intro k
    simp only [Records.keys, List.mem_filter, List.mem_map, Std.ExtTreeMap.mem_keys,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      rw [hget k] at hp
      cases hsl : slotOf t k with
      | none => rw [hsl] at hp; simp [hP] at hp
      | some s =>
        rw [hsl] at hp
        have hm := List.mem_of_find?_eq_some hsl
        have he := List.find?_some hsl
        simp only [decide_eq_true_eq] at he
        exact ⟨s, ⟨hm, by simpa using hp⟩, he⟩
    · rintro ⟨s, ⟨hm, hp⟩, rfl⟩
      have hget' := hget (idOf t s)
      rw [slotOf_eq t hs s hm] at hget'
      simp only [Option.map_some, Option.getD_some] at hget'
      refine ⟨⟨?_, hhigh s hm⟩, by rw [hget']; exact hp⟩
      by_contra hn
      have : Records.get (.finite m) (idOf t s) = default :=
        Std.ExtTreeMap.getD_eq_fallback hn
      rw [hget'] at this
      rw [this] at hp
      exact absurd hp (by rw [show (default : Http2Spec.Stream) = {} from rfl, hP]; simp)

/-! ## Tunnel resets -/

/-- RFC 9113 section 8.5: an active tunnel. -/
def tunnelS (r : RecordOf) : Bool := r.tunnel && activeS r.state

/-- The identifier stored in slot `s`, as the engine holds it. -/
def idAt (t : Table) (s : Usize) : U32 := (t.ids.val[s.val]?).getD 0#u32

theorem idAt_val (t : Table) (s : Usize) : (idAt t s).val = idOf t s := by
  unfold idAt idOf; cases t.ids.val[s.val]? <;> rfl

/-- The tunnel resets for the slots `L`, in order. -/
def resetsOf (t : Table) (L : List Usize) : List fictionet_engine_http2.Event :=
  (L.filter (holds t tunnelS)).map (fun s => .TunnelReset (idAt t s))

theorem active_spec (st : fictionet_engine_http2.streams.State) :
    fictionet_engine_http2.streams.State.active st = ok (activeS st) := by
  cases st <;> rfl

theorem tunnel_active_spec (t : Table) (hs : Slots t) (s : Usize)
    (hlt : s.val < t.order.val.length) :
    fictionet_engine_http2.streams.Streams.tunnel_active t s = ok (holds t tunnelS s) := by
  have hr : s.val < t.records.val.length := by rw [hs.records]; exact hlt
  unfold fictionet_engine_http2.streams.Streams.tunnel_active
  simp [index_ok _ _ hr, holds_at t _ s hr, tunnelS]

theorem tunnel_resets_loop_spec (t : Table) (hs : Slots t) :
    ∀ (k : Nat) (ev : Fifo fictionet_engine_http2.Event) (es : List fictionet_engine_http2.Event)
      (at_ : Usize), t.count.val - at_.val = k → at_.val ≤ t.count.val → RingHolds ev es →
      es.length + ((order t).drop at_.val).length ≤ ev.slots.val.length →
      ∃ ev', fictionet_engine_http2.streams.Streams.tunnel_resets_loop t ev at_ = ok ev' ∧
        RingHolds ev' (es ++ resetsOf t ((order t).drop at_.val)) ∧
        ev'.slots.val.length = ev.slots.val.length := by
  intro k
  induction k with
  | zero =>
    intro ev es at_ hk hle h _
    rw [fictionet_engine_http2.streams.Streams.tunnel_resets_loop]
    have hn : ¬ at_ < t.count := by intro e; have := (UScalar.lt_equiv _ _).mp e; omega
    have hd : (order t).drop at_.val = [] := List.drop_eq_nil_of_le (by simp [order]; omega)
    simp only [hn, ↓reduceIte, hd, resetsOf, List.filter_nil, List.map_nil, List.append_nil]
    exact ⟨ev, rfl, h, rfl⟩
  | succ k ih =>
    intro ev es at_ hk hle h room
    rw [fictionet_engine_http2.streams.Streams.tunnel_resets_loop]
    have hlt : at_.val < t.count.val := by omega
    have hc : at_ < t.count := (UScalar.lt_equiv _ _).mpr hlt
    have hcl : t.count.val ≤ t.order.val.length := by have := hs.counted; omega
    have hol : at_.val < t.order.val.length := by omega
    have holen : at_.val < (order t).length := by simp [order]; omega
    have hget : (order t)[at_.val] = t.order.val[at_.val] := by simp [order]
    have hmem : t.order.val[at_.val] ∈ order t := by rw [← hget]; exact List.getElem_mem holen
    have hslt := order_mem_lt t hs _ hmem
    have hdrop : (order t).drop at_.val =
        t.order.val[at_.val] :: (order t).drop (at_.val + 1) := by
      rw [List.drop_eq_getElem_cons holen, hget]
    obtain ⟨a1, ha1, ha1v⟩ := usize_add at_ 1#usize (by
      have := t.order.property; simp; scalar_tac)
    replace ha1v : a1.val = at_.val + 1 := by rw [ha1v]; rfl
    have hil : t.order.val[at_.val].val < t.ids.val.length := by rw [hs.ids]; exact hslt
    simp only [hc, ↓reduceIte, index_ok _ _ hol, tunnel_active_spec t hs _ hslt, bind_ok]
    rw [hdrop] at room
    simp only [List.length_cons] at room
    by_cases ht : holds t tunnelS t.order.val[at_.val] = true
    · obtain ⟨e1, hpush, he1, he1l, -⟩ := push_spec ev es
        (.TunnelReset (idAt t t.order.val[at_.val])) h (by omega)
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) t.ids
          t.order.val[at_.val] = ok (idAt t t.order.val[at_.val]) := by
        rw [index_ok _ _ hil]; simp [idAt, List.getElem?_eq_getElem hil]
      simp only [ht, ↓reduceIte, hidx, hpush, bind_ok, ha1]
      obtain ⟨ev', hrun, hev', hl'⟩ := ih e1 (es ++ [.TunnelReset (idAt t t.order.val[at_.val])])
        a1 (by omega) (by omega) he1 (by rw [he1l, ha1v]; simp only [List.length_append, List.length_singleton]; omega)
      refine ⟨ev', by simpa using hrun, ?_, by rw [hl', he1l]⟩
      rw [hdrop, resetsOf, List.filter_cons_of_pos ht, List.map_cons]
      rw [ha1v] at hev'
      simpa [resetsOf] using hev'
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, ha1, bind_ok]
      obtain ⟨ev', hrun, hev', hl'⟩ := ih ev es a1 (by omega) (by omega) h
        (by rw [ha1v]; omega)
      refine ⟨ev', hrun, ?_, hl'⟩
      rw [hdrop, resetsOf, List.filter_cons_of_neg ht]
      rw [ha1v] at hev'
      simpa [resetsOf] using hev'

/-- RFC 9113 section 5.1.1: an implicitly closed identifier is neither a
tunnel nor active, so `Lookup` and the stored record agree on active tunnels. -/
theorem lookup_tunnel (c : Connection) (id : Nat) :
    ((Lookup c id).tunnel && Active (Lookup c id).state) =
      ((c.streams id).tunnel && Active (c.streams id).state) := by
  unfold Lookup
  dsimp only
  by_cases hi : (c.streams id).state = .idle
  · split <;> split <;> simp_all [Active]
    all_goals (cases (c.streams.get id).tunnel <;> rfl)
  · have : ((c.streams id).state == .idle) = false := by simpa using hi
    simp [this]


theorem active_state (st : fictionet_engine_http2.streams.State) :
    Active (Http2EngineView.state st) = activeS st := by
  cases st <;> rfl

/-- The spec's tunnel resets on a connection error (`Fail`) are the
engine's. -/
theorem resets_eq (bytes : B → List UInt8) (h : Represents bytes x a) :
    (a.engine.streams.keys (max a.engine.localHigh a.engine.remoteHigh)).filter
        (fun id => a.engine.role == .server && (Lookup a.engine id).tunnel &&
          Active (Lookup a.engine id).state) =
      if Http2EngineView.role x.role = .server then
        ((order x.streams).filter (holds x.streams tunnelS)).map (idOf x.streams) else [] := by
  have hrole := h.role
  cases hr : x.role with
  | Client =>
    rw [hr] at hrole
    simp [hrole, Http2EngineView.role]
  | Server =>
    rw [hr] at hrole
    simp only [hrole, Http2EngineView.role, beq_self_eq_true, Bool.true_and, ↓reduceIte]
    have hlk : ∀ id, ((Lookup a.engine id).tunnel && Active (Lookup a.engine id).state) =
        ((fun st : Http2Spec.Stream => st.tunnel && Active st.state) (a.engine.streams id)) :=
      fun id => lookup_tunnel a.engine id
    simp only [hlk]
    rw [keys_filter x.streams h.slots a.engine.streams h.records
      (fun st : Http2Spec.Stream => st.tunnel && Active st.state) rfl]
    · congr 1
      apply List.filter_congr
      intro s hm
      rw [recordOf_at x.streams s (by rw [h.slots.records]; exact order_mem_lt _ h.slots s hm),
        holds_at x.streams _ s (by rw [h.slots.records]; exact order_mem_lt _ h.slots s hm)]
      simp only [tunnelS, Http2EngineView.stream, active_state]
    · intro s hm
      obtain ⟨-, hn⟩ := h.named s hm
      rw [h.localHigh, h.remoteHigh]
      split at hn <;> omega

/-! ## Notices that carry nothing -/

theorem noticesOf_append (ys : List fictionet_engine_http2.Event) :
    ∀ (es : List fictionet_engine_http2.Event) (os : List U8)
      (fs : List fictionet_engine_http2.FieldLengths) (is : List U32),
      carriedAll es fs = (os.length, fs.length, is.length) →
      noticesOf (es ++ ys) os fs is = noticesOf es os fs is ++ noticesOf ys [] [] []
  | [], os, fs, is, h => by
    simp only [carriedAll, Prod.mk.injEq] at h
    obtain ⟨ho, hf, hi⟩ := h
    rw [List.eq_nil_of_length_eq_zero ho.symm, List.eq_nil_of_length_eq_zero hf.symm,
      List.eq_nil_of_length_eq_zero hi.symm]
    simp [noticesOf]
  | e :: es, os, fs, is, h => by
    rcases hc : carried fs e with ⟨o, f, i⟩
    rcases hc' : carriedAll es (fs.drop f) with ⟨o', f', i'⟩
    simp only [carriedAll, hc, hc', Prod.mk.injEq] at h
    simp only [List.cons_append, noticesOf, hc, List.cons_append]
    rw [noticesOf_append ys es (os.drop o) (fs.drop f) (is.drop i)
      (by rw [hc']; simp only [List.length_drop, Prod.mk.injEq]; omega)]

/-- Events that carry no octets, fields or identifiers. -/
def Plain (ys : List fictionet_engine_http2.Event) : Prop :=
  ∀ y ∈ ys, ∀ fs, carried fs y = (0, 0, 0)

theorem carriedAll_plain : ∀ (ys : List fictionet_engine_http2.Event), Plain ys →
    ∀ fs, carriedAll ys fs = (0, 0, 0)
  | [], _, _ => rfl
  | y :: ys, hy, fs => by
    have hc : carried fs y = (0, 0, 0) := hy y (List.mem_cons_self ..) fs
    have ih := carriedAll_plain ys (fun z hz => hy z (List.mem_cons_of_mem _ hz))
    simp only [carriedAll, hc, List.drop_zero, ih]

theorem carriedAll_append (ys : List fictionet_engine_http2.Event) (hy : Plain ys) :
    ∀ (es : List fictionet_engine_http2.Event) (fs : List fictionet_engine_http2.FieldLengths),
      carriedAll (es ++ ys) fs = carriedAll es fs
  | [], fs => by simp only [List.nil_append, carriedAll_plain ys hy fs]; rfl
  | e :: es, fs => by
    simp only [List.cons_append, carriedAll]
    rw [carriedAll_append ys hy es]

theorem noticesOf_plain : ∀ (ys : List fictionet_engine_http2.Event), Plain ys →
    noticesOf ys [] [] [] = ys.map (noticeOf [] [] [])
  | [], _ => rfl
  | y :: ys, hy => by
    have hc : carried [] y = (0, 0, 0) := hy y (List.mem_cons_self ..) []
    have ih := noticesOf_plain ys (fun z hz => hy z (List.mem_cons_of_mem _ hz))
    simp only [noticesOf, hc, List.drop_nil, List.map_cons, ih]

theorem noticesOf_length : ∀ (es : List fictionet_engine_http2.Event) (os : List U8)
    (fs : List fictionet_engine_http2.FieldLengths) (is : List U32),
    (noticesOf es os fs is).length = es.length
  | [], _, _, _ => rfl
  | e :: es, os, fs, is => by
    simp only [noticesOf, List.length_cons, noticesOf_length]

/-! ## The connection error -/

/-- RFC 9113 section 6.8 (`LastProcessed`). -/
theorem last_processed_spec (bytes : B → List UInt8) (h : Represents bytes x a) :
    ∃ l : U32, fictionet_engine_http2.Http2.last_processed x = ok l ∧
      l.val = LastProcessed a.engine := by
  unfold fictionet_engine_http2.Http2.last_processed LastProcessed
  rw [h.goawaySent, h.remoteHigh]
  cases x.goaway_sent with
  | none => exact ⟨_, rfl, rfl⟩
  | some l =>
    by_cases hlt : l < x.remote_high
    · have := (UScalar.lt_equiv _ _).mp hlt
      exact ⟨l, by simp [hlt], by simp; omega⟩
    · have := (UScalar.lt_equiv l x.remote_high).not.mp hlt
      exact ⟨x.remote_high, by simp [hlt], by simp; omega⟩

/-- Queueing a transmission with room: its octets join the count. -/
theorem queue_spec (x : Conn B) (t : fictionet_engine_http2.Transmission B)
    (ws : List (fictionet_engine_http2.Transmission B)) (hw : RingHolds x.wire ws)
    (room : ws.length < x.wire.slots.val.length) (n : U64)
    (hn : fictionet_engine_http2.Transmission.bytes t x.role = ok n)
    (hq : x.queued_bytes.val + n.val ≤ U64.max) :
    ∃ q r, fictionet_engine_http2.Http2.queue x t = ok { x with queued_bytes := q, wire := r } ∧
      q.val = x.queued_bytes.val + n.val ∧ RingHolds r (ws ++ [t]) ∧
      r.slots.val.length = x.wire.slots.val.length := by
  obtain ⟨q, hq', hqv⟩ := ok_of_spec (U64.add_spec (x := x.queued_bytes) (y := n) hq)
  obtain ⟨r, hr, hrh, hrl, -⟩ := push_spec x.wire ws t hw room
  exact ⟨q, r, by simp [fictionet_engine_http2.Http2.queue, hn, hq', hr], hqv, hrh, hrl⟩

/-- Reporting an event with room. -/
theorem notify_spec (x : Conn B) (e : fictionet_engine_http2.Event)
    (es : List fictionet_engine_http2.Event) (he : RingHolds x.events es)
    (room : es.length < x.events.slots.val.length) :
    ∃ r, fictionet_engine_http2.Http2.notify x e = ok { x with events := r } ∧
      RingHolds r (es ++ [e]) ∧ r.slots.val.length = x.events.slots.val.length := by
  obtain ⟨r, hr, hrh, hrl, -⟩ := push_spec x.events es e he room
  exact ⟨r, by simp [fictionet_engine_http2.Http2.notify, hr], hrh, hrl⟩

/-- The spec state after the connection error `e` (`Fail`, then `attempted`
and `enqueue`): the queue keeps only a SETTINGS frame not yet started, then
GOAWAY and the close; the error and the tunnel resets are reported; the
open field block is dropped. `r` is the content after the per-step cleanup. -/
def failed (a : Interface.State) (e : Http2.ErrorCode) (r : Records Bytes) : Interface.State :=
  { a with
    engine := (Fail a.engine e).2
    wire := (if a.prefaceDrained then [] else a.wire.take 1) ++
      [.frame (.goaway (LastProcessed a.engine) e []), .closeTransport]
    events := a.events ++ (Fail a.engine e).1.events.map (fun ev => ⟨ev, none, []⟩)
    fragments := {}
    content := r }

def serverB : fictionet_engine_http2.Role → Bool
  | .Server => true
  | .Client => false

theorem server_spec (r : fictionet_engine_http2.Role) :
    fictionet_engine_http2.Role.server r = ok (serverB r) := by
  cases r <;> rfl

theorem tunnelReset_plain (t : Table) (L : List Usize) :
    Plain ([fictionet_engine_http2.Event.Error c] ++ resetsOf t L) := by
  intro y hy fs
  simp only [List.mem_append, List.mem_singleton, resetsOf, List.mem_map] at hy
  rcases hy with rfl | ⟨_, _, rfl⟩ <;> rfl

/-- The notices `Fail` reports are the engine's: the error, then a reset per
active tunnel in identifier order (servers only). -/
theorem fail_events (bytes : B → List UInt8) (h : Represents bytes x a)
    (c : fictionet_engine_http2.ErrorCode) :
    (Fail a.engine (code c)).1.events.map (fun ev => (⟨ev, none, []⟩ : Notice)) =
      ([fictionet_engine_http2.Event.Error c] ++
        (if serverB x.role then resetsOf x.streams (order x.streams) else [])).map
        (noticeOf [] [] []) := by
  have hr := resets_eq bytes h
  simp only [Fail]
  rw [hr]
  cases x.role <;>
    simp [serverB, Http2EngineView.role, resetsOf, noticeOf, idAt_val, List.map_map,
      Function.comp_def]

/-- GOAWAY carries eight octets, the close none (RFC 9113 section 6.8). -/
theorem wireOctets_goaway (bytes : B → List UInt8) (role : fictionet_engine_http2.Role)
    (ws : List (fictionet_engine_http2.Transmission B)) (l : U32)
    (c : fictionet_engine_http2.ErrorCode) :
    wireOctets bytes role (ws ++ [.Goaway l c, .CloseTransport]) = wireOctets bytes role ws + 8 := by
  simp [wireOctets, bytesOf, Http2EngineView.transmission, transmissionBytes, Http2.Frame.payload,
    Http2.beBytes]

/-- RFC 9113 sections 5.4.1 and 6.8: `Http2::fail` on a live connection. -/
theorem fail_spec (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) (hb : Memory.Bounded a) (hf : x.failure = none)
    (c : fictionet_engine_http2.ErrorCode) (r : Records Bytes)
    (hcont : ContentIs x.streams x.arena r) (hget : ∀ k, r k = a.content k) :
    ∃ x', fictionet_engine_http2.Http2.fail x c = ok x' ∧
      Represents bytes x' (failed a (code c) r) := by
  obtain ⟨ws, wos, wfs, hws, hwos, hwfs, haw, hwc, hagree⟩ := h.wire
  have hmem := agrees_mem bytes ws wfs hagree
  have hwosl : wos.length ≤ 2 ^ 28 := by
    have := hwos.fits; rw [h.wireFieldsRoom.1] at this; have := h.outputBytesRoom; omega
  have hwfsl : wfs.length ≤ 2 ^ 28 := by
    have := hwfs.fits; rw [h.wireFieldsRoom.2] at this; have := h.outputBytesRoom; omega
  obtain ⟨es, os, fs, is, hes, hos, hfs, his, hae, hca⟩ := h.events
  obtain ⟨l, hl, hlv⟩ := last_processed_spec bytes h
  -- The queued octets: the wire's, then the notices' and the blocks'.
  have hqa : queuedBytes a = wireOctets bytes x.role ws + (a.events.map noticeBytes).sum +
      a.processFields.sum := by
    simp only [queuedBytes, haw]
    rw [wire_bytes bytes x.role ws wos wfs hagree (by rw [hwc])]
  have hq := h.queuedBytes
  have hroom := h.queuedRoom
  simp only [hf, Option.isNone_none, ↓reduceIte] at hroom
  -- Dropping all but the first `keep`.
  let keep : Usize := if x.preface_drained then 0#usize else 1#usize
  have hkeep : keep.val ≤ 1 := by simp only [keep]; split <;> simp
  obtain ⟨n, hn, hnv⟩ := bytes_after_spec bytes x.role x.wire ws hws hmem keep
    (by have := x.queued_bytes.hBounds; scalar_tac)
  have hsplit : wireOctets bytes x.role ws =
      wireOctets bytes x.role (ws.take keep.val) + wireOctets bytes x.role (ws.drop keep.val) := by
    unfold wireOctets; rw [List.map_take, List.map_drop, List.sum_take_add_sum_drop]
  have hle : n.val ≤ x.queued_bytes.val := by rw [hq, hqa, hnv]; omega
  obtain ⟨q1, hq1, hq1v⟩ := ok_of_spec (UScalar.sub_spec (x := x.queued_bytes) (y := n) hle)
  obtain ⟨w1, hw1, hw1h, hw1l⟩ := keep_spec x.wire ws hws keep
  -- The kept transmissions' field lists stay in the wire's field storage.
  have hwcle := wireCarried_le_take ws keep.val
  rw [hwc] at hwcle
  simp only at hwcle
  obtain ⟨kf, ko, hfb, hkfv, hkov⟩ := fields_before_spec bytes x.wire ws hws hmem keep
    (by rw [hwc]; exact hwosl) (by rw [hwc]; exact hwfsl)
  obtain ⟨fr, hfr, hfrh, hfrl⟩ := keep_spec x.wire_fields.fields wfs hwfs kf
  have hko : (UScalar.cast .Usize ko).val = ko.val := cast_usize ko (by rw [hkov]; omega)
  obtain ⟨br, hbr, hbrh, hbrb⟩ := byte_keep_spec x.wire_fields.octets wos hwos (UScalar.cast .Usize ko)
  rw [hko] at hbrh
  rw [hkfv] at hfrh
  rw [hkov] at hbrh
  have hdrop : fictionet_engine_http2.Http2.drop_wire_after x keep =
      ok { x with queued_bytes := q1, wire := w1, wire_fields := ⟨br, fr⟩ } := by
    simp [fictionet_engine_http2.Http2.drop_wire_after, hn, hq1, hw1, hfb, hfr, lift, hbr]
  -- What the kept transmissions stand for.
  obtain ⟨htk, hagk⟩ := transmissionsOf_take bytes x.role keep.val ws wos wfs hagree
    (by rw [hwc]) (by rw [hwc])
  have hwck : wireCarried (ws.take keep.val) = ((wos.take (wireCarried (ws.take keep.val)).1).length,
      (wfs.take (wireCarried (ws.take keep.val)).2).length) := by
    simp only [List.length_take]; rw [Nat.min_eq_left hwcle.1, Nat.min_eq_left hwcle.2]
  have hcap : 8 ≤ x.wire.slots.val.length := by rw [h.wireRoom, queueCapacity]; omega
  have htake : (ws.take keep.val).length ≤ 1 := by simp; omega
  -- GOAWAY and the close.
  obtain ⟨q2, w2, hqu2, hq2v, hw2h, hw2l⟩ := queue_spec
    { x with queued_bytes := q1, wire := w1, wire_fields := ⟨br, fr⟩ }
    (.Goaway l c) _ hw1h (by show _ < w1.slots.val.length; rw [hw1l]; omega) 8#u64 rfl
    (by show q1.val + 8 ≤ U64.max; rw [hq1v.1, U64.max_eq]; omega)
  obtain ⟨q3, w3, hqu3, hq3v, hw3h, hw3l⟩ := queue_spec
    { x with queued_bytes := q2, wire := w2, wire_fields := ⟨br, fr⟩ } .CloseTransport _ hw2h
    (by show _ < w2.slots.val.length; simp only [List.length_append, List.length_singleton]
        rw [hw2l, hw1l]; omega) 0#u64 rfl
    (by show q2.val + 0 ≤ U64.max; rw [hq2v, hq1v.1, U64.max_eq]; simp; omega)
  -- The error, then the tunnel resets.
  have hevlen : es.length + 1 + (order x.streams).length ≤ x.events.slots.val.length := by
    have ho := hb.output
    have hcr : Memory.slack a ≤ Memory.credit a := by
      unfold Memory.credit; rw [h.failure, hf]; simp
    have hel : a.events.length = es.length := by rw [hae, noticesOf_length]
    have hw : es.length ≤ outputWork a := by unfold outputWork; omega
    have hord : (order x.streams).length ≤ x.limits.streams.val := by
      simp only [order, List.length_take]; rw [← h.tableRoom]; omega
    rw [h.eventRoom, queueCapacity]
    simp only [Memory.slack] at hcr ho
    rw [h.outputLimit, h.streamLimit] at ho
    rw [h.streamLimit] at hcr
    omega
  obtain ⟨e4, hn4, he4h, he4l⟩ := notify_spec
    { x with queued_bytes := q3, wire := w3, wire_fields := ⟨br, fr⟩ }
    (.Error c) es hes (by simp only; omega)
  obtain ⟨e5, he5, he5h, he5l⟩ : ∃ e5,
      (if serverB x.role then fictionet_engine_http2.streams.Streams.tunnel_resets x.streams e4
        else ok e4) = ok e5 ∧
      RingHolds e5 (es ++ [.Error c] ++
        (if serverB x.role then resetsOf x.streams (order x.streams) else [])) ∧
      e5.slots.val.length = x.events.slots.val.length := by
    cases serverB x.role
    · exact ⟨e4, rfl, by simpa using he4h, he4l⟩
    · obtain ⟨e5, hrun, h5, hl5⟩ := tunnel_resets_loop_spec x.streams h.slots _ e4
        (es ++ [.Error c]) 0#usize rfl (by simp) he4h (by simp; rw [he4l]; omega)
      exact ⟨e5, by simpa [fictionet_engine_http2.streams.Streams.tunnel_resets] using hrun,
        by simpa using h5, by rw [hl5, he4l]⟩
  -- The translated run.
  have hk : (if x.preface_drained = true then ok 0#usize else ok 1#usize : Result Usize) =
      ok keep := by
    simp only [keep]; split <;> rfl
  let x' : Conn B := { x with
    queued_bytes := q3
    wire := w3
    wire_fields := ⟨br, fr⟩
    events := e5
    failure := some c
    transport_closed := true
    block := none
    goaway_sent := some l
    fragments := { x.fragments with len := 0#usize, frames := 0#usize, payload := 0#u64 } }
  have hrun : fictionet_engine_http2.Http2.fail x c = ok x' := by
    unfold fictionet_engine_http2.Http2.fail
    simp only [hl, hk, bind_ok, hdrop, hqu2, hqu3, hn4, server_spec]
    rw [he5]
    simp [fictionet_engine_http2.Fragments.clear]
    rfl
  refine ⟨_, hrun, ?_⟩
  -- The spec side.
  have hlk : ∀ k, Lookup (Fail a.engine (code c)).2 k = Lookup a.engine k :=
    lookup_same a _ rfl rfl rfl rfl
  have hplain : Plain ([fictionet_engine_http2.Event.Error c] ++
      (if serverB x.role then resetsOf x.streams (order x.streams) else [])) := by
    cases serverB x.role
    · intro y hy fs; simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with rfl | hy
      · rfl
      · simp at hy
    · exact tunnelReset_plain _ _
  have hfe := fail_events bytes h c
  -- The kept transmissions, then GOAWAY and the close, with the kept field lists.
  obtain ⟨kept, hkept⟩ : ∃ l', l' =
      ws.take keep.val ++ [fictionet_engine_http2.Transmission.Goaway l c, .CloseTransport] :=
    ⟨_, rfl⟩
  obtain ⟨kos, hkos⟩ : ∃ l', l' = wos.take (wireCarried (ws.take keep.val)).1 := ⟨_, rfl⟩
  obtain ⟨kfs, hkfs⟩ : ∃ l', l' = wfs.take (wireCarried (ws.take keep.val)).2 := ⟨_, rfl⟩
  rw [← hkos, ← hkfs] at htk hwck
  rw [← hkfs] at hagk hfrh
  rw [← hkos] at hbrh
  have happ := transmissionsOf_append bytes x.role
    [fictionet_engine_http2.Transmission.Goaway l c, .CloseTransport] [] [] (ws.take keep.val)
    kos kfs hagk hwck
  simp only [List.append_nil, ← hkept] at happ
  have hagkept : WireAgrees bytes kept kfs := by
    have := wireAgrees_append bytes
      [fictionet_engine_http2.Transmission.Goaway l c, .CloseTransport] []
      ⟨trivial, trivial, trivial⟩ (ws.take keep.val) kfs hagk (congrArg Prod.snd hwck)
    simpa [← hkept] using this
  have hwckept : wireCarried kept = (kos.length, kfs.length) := by
    rw [hkept, wireCarried_append, hwck]
    rfl
  have hkeepw : (if a.prefaceDrained then [] else a.wire.take 1) = a.wire.take keep.val := by
    simp only [h.prefaceDrained, keep]; cases x.preface_drained <;> simp
  have hwire : (failed a (code c) r).wire = transmissionsOf bytes x.role kept kos kfs := by
    rw [happ]
    simp only [failed]
    rw [hkeepw, haw, ← htk]
    simp [transmissionsOf, Http2EngineView.transmission, hlv]
  have hevents : (failed a (code c) r).events =
      noticesOf (es ++ [.Error c] ++
        (if serverB x.role then resetsOf x.streams (order x.streams) else [])) os fs is := by
    rw [List.append_assoc, noticesOf_append _ es os fs is hca, noticesOf_plain _ hplain, ← hae,
      ← hfe]
    rfl
  have hnb : (((Fail a.engine (code c)).1.events.map
      (fun ev => (⟨ev, none, []⟩ : Notice))).map noticeBytes).sum = 0 := by
    rw [hfe]
    cases serverB x.role <;>
      simp [resetsOf, noticeOf, noticeBytes, eventBytes, List.map_map, Function.comp_def]
  have hwo : ((failed a (code c) r).wire.map transmissionBytes).sum =
      wireOctets bytes x.role (ws.take keep.val) + 8 := by
    rw [hwire, wire_bytes bytes x.role kept kos kfs hagkept (by rw [hwckept])]
    rw [hkept]; exact wireOctets_goaway bytes x.role (ws.take keep.val) l c
  have h8 : q3.val = x.queued_bytes.val - n.val + 8 := by
    rw [hq3v, hq2v, hq1v.1]; simp
  exact
  { h with
    failure := rfl
    goawaySent := by show some (LastProcessed a.engine) = some l.val; rw [hlv]
    transportClosed := rfl
    block := rfl
    content := hcont
    wire := ⟨kept, kos, kfs, by rw [hkept]; simpa using hw3h, hbrh, hfrh, hwire, hwckept, hagkept⟩
    wireFieldsRoom := ⟨by show br.bytes.val.length = _; rw [hbrb]; exact h.wireFieldsRoom.1,
      by show fr.slots.val.length = _; rw [hfrl]; exact h.wireFieldsRoom.2⟩
    events := ⟨_, os, fs, is, he5h, hos, hfs, his, hevents, by
      rw [List.append_assoc, carriedAll_append _ hplain]; exact hca⟩
    fragments := ⟨by simp [failed, x', fragmentsOf], by simp [x']⟩
    failedEmpty := quiet_failedEmpty bytes h _ r hlk hget
    fragmentsClear := fun _ => rfl
    queuedBytes := by
      show q3.val = queuedBytes (failed a (code c) r)
      unfold queuedBytes
      rw [hwo]
      simp only [failed, List.map_append, List.sum_append, hnb]
      rw [h8, hq, hqa, hsplit, hnv]
      omega
    queuedRoom := by
      simp only [x', Option.isNone_some, Bool.false_eq_true, ↓reduceIte, h8]
      omega
    wireRoom := by show w3.slots.val.length = _; rw [hw3l, hw2l, hw1l]; exact h.wireRoom
    eventRoom := by show e5.slots.val.length = _; rw [he5l]; exact h.eventRoom }

/-! ## The steps -/

/-- An input the spec always accepts (not a local submission, not chosen by
the peer) whose result before the cleanup is `a1`, related to `x1`: the
engine's sweep gives the spec's step. -/
theorem finish (bytes : B → List UInt8) (x1 : Conn B) (a a1 : Interface.State)
    (i : Interface.Input) (hloc : i.localSubmission = false) (hpeer : i.peerDriven = false)
    (hin : i.supported a = true)
    (hatt : attempted {} a i = a1) (hrep : Represents bytes x1 a1) :
    ∃ x2, fictionet_engine_http2.Http2.sweep x1 = ok x2 ∧ Taken a i (sweep a1) ∧
      Represents bytes x2 (sweep a1) := by
  obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes _ _ hrep
  refine ⟨x2, hsw, ⟨?_, ?_⟩, hrep2⟩
  · simp only [engineOptions, admitted, hin, hloc, Bool.not_false, Bool.true_or, Bool.and_self]
  · simp only [engineOptions, advance, admitted, hin, hloc, Bool.not_false, Bool.true_or,
      Bool.and_self, ↓reduceIte, proposed, hpeer, Bool.false_and, Bool.false_eq_true, hatt]

/-- The state before the batch is enqueued (`attempted`'s base). -/
abbrev base (a : Interface.State) : Interface.State :=
  { a with wire := [], events := [], processFields := [] }

/-- A step that changes no connection field keeps the relation, with the
content after the per-step cleanup. -/
theorem quiet_rep (bytes : B → List UInt8) (h : Represents bytes x a) (i : Interface.Input)
    (hi : ∀ f d, i ≠ .receive f d) (hd : ∀ id n, i ≠ .deliver id n) :
    Represents bytes x { a with content := contentAfter (base a) i a.engine } := by
  have hl : ∀ k, Lookup a.engine k = Lookup a.engine k := fun _ => rfl
  obtain ⟨hcont, hget⟩ := content_same bytes h (base a) rfl i a.engine hi hd hl
  exact { h with content := hcont, failedEmpty := quiet_failedEmpty bytes h a.engine _ hl hget }

theorem valid_spec (e : fictionet_engine_http2.ErrorCode) :
    fictionet_engine_http2.ErrorCode.valid e = ok (codeValid (code e)) := by
  cases e with
  | Unknown v =>
    simp only [fictionet_engine_http2.ErrorCode.valid, code, codeValid, Http2.ErrorCode.valid]
    have h13 : (13#u32 : U32).val = 13 := by simp
    have : v.val < 2 ^ 32 := by have := v.hBounds; simpa using this
    by_cases hv : 13#u32 < v
    · have := (UScalar.lt_equiv _ _).mp hv; simp [hv]; omega
    · have := (UScalar.lt_equiv 13#u32 v).not.mp hv; simp [hv]; omega
  | _ => rfl

/-- The code a reader-detected error is sent with (`decoderError`). -/
def sentCode (e : fictionet_engine_http2.ErrorCode) : fictionet_engine_http2.ErrorCode :=
  if codeValid (code e) then e else .InternalError

theorem sentCode_code (e : fictionet_engine_http2.ErrorCode) :
    code (sentCode e) = if codeValid (code e) then code e else .internalError := by
  unfold sentCode; split <;> rfl

theorem decoder_error_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) (hb : Memory.Bounded a) (e : fictionet_engine_http2.ErrorCode) :
    ∃ x' a', fictionet_engine_http2.Http2.step x (.DecoderError e) = ok (true, x') ∧
      Taken a (input (.DecoderError e)) a' ∧ Represents bytes x' a' := by
  cases hf : x.failure with
  | some f =>
    have hfa : a.engine.failure = some (code f) := by rw [h.failure, hf]; rfl
    have hatt : attempted {} a (input (.DecoderError e)) =
        { a with content := contentAfter (base a) (input (.DecoderError e)) a.engine } := by
      apply state_ext <;> simp [attempted, baseAdvance, enqueue, Advance, hfa, input]
      · rw [← hfa]
      · refine Eq.symm (h.fragmentsClear ?_); simp [hfa]
    obtain ⟨x2, hsw, hsub, hrep⟩ := finish bytes x a _ _ rfl rfl rfl hatt
      (quiet_rep bytes h _ (by intro _ _ e; cases e) (by intro _ _ e; cases e))
    refine ⟨x2, _, ?_, hsub, hrep⟩
    simp [fictionet_engine_http2.Http2.step, fictionet_engine_http2.Http2.decoder_error, hf, hsw]
  | none =>
    have hfa : a.engine.failure = none := by rw [h.failure, hf]; rfl
    let c' := (Fail a.engine (code (sentCode e))).2
    have hl : ∀ k, Lookup c' k = Lookup a.engine k := lookup_same a c' rfl rfl rfl rfl
    obtain ⟨hcont, hget⟩ := content_same bytes h (base a) rfl (input (.DecoderError e)) c'
      (by intro _ _ e; cases e) (by intro _ _ e; cases e) hl
    obtain ⟨x1, hfail, hrep1⟩ := fail_spec bytes x a h hb hf (sentCode e) _ hcont hget
    have hatt : attempted {} a (input (.DecoderError e)) =
        failed a (code (sentCode e)) (contentAfter (base a) (input (.DecoderError e)) c') := by
      apply state_ext <;> simp [attempted, baseAdvance, enqueue, Advance, hfa, input, failed, c',
        sentCode_code, Fail, notice, replaceNoticeError, replaceError, Interface.transmission]
      all_goals (cases a.prefaceDrained <;> rfl)
    obtain ⟨x2, hsw, hsub, hrep⟩ := finish bytes x1 a _ _ rfl rfl rfl hatt hrep1
    refine ⟨x2, _, ?_, hsub, hrep⟩
    have hrun : fictionet_engine_http2.Http2.decoder_error x e = ok x1 := by
      unfold fictionet_engine_http2.Http2.decoder_error
      simp only [hf, core.option.Option.is_none, Option.isNone_none, ↓reduceIte, valid_spec,
        bind_ok]
      rw [← hfail]; unfold sentCode; split <;> simp
    simp [fictionet_engine_http2.Http2.step, hrun, hsw]

/-- RFC 9113 section 4.3: the field block decoder failed; the connection
error is COMPRESSION_ERROR. -/
theorem compression_failure_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) (hb : Memory.Bounded a) :
    ∃ x' a', fictionet_engine_http2.Http2.step x .CompressionFailure = ok (true, x') ∧
      Taken a (input .CompressionFailure) a' ∧ Represents bytes x' a' := by
  cases hf : x.failure with
  | some f =>
    have hfa : a.engine.failure = some (code f) := by rw [h.failure, hf]; rfl
    have hatt : attempted {} a (input .CompressionFailure) =
        { a with content := contentAfter (base a) (input .CompressionFailure) a.engine } := by
      apply state_ext <;> simp [attempted, baseAdvance, enqueue, Advance, hfa, input]
      · rw [← hfa]
      · refine Eq.symm (h.fragmentsClear ?_); simp [hfa]
    obtain ⟨x2, hsw, hsub, hrep⟩ := finish bytes x a _ _ rfl rfl rfl hatt
      (quiet_rep bytes h _ (by intro _ _ e; cases e) (by intro _ _ e; cases e))
    refine ⟨x2, _, ?_, hsub, hrep⟩
    simp [fictionet_engine_http2.Http2.step, fictionet_engine_http2.Http2.decoder_error, hf, hsw]
  | none =>
    have hfa : a.engine.failure = none := by rw [h.failure, hf]; rfl
    let c' := (Fail a.engine .compressionError).2
    have hl : ∀ k, Lookup c' k = Lookup a.engine k := lookup_same a c' rfl rfl rfl rfl
    obtain ⟨hcont, hget⟩ := content_same bytes h (base a) rfl (input .CompressionFailure) c'
      (by intro _ _ e; cases e) (by intro _ _ e; cases e) hl
    obtain ⟨x1, hfail, hrep1⟩ := fail_spec bytes x a h hb hf .CompressionError _ hcont hget
    have hatt : attempted {} a (input .CompressionFailure) =
        failed a .compressionError (contentAfter (base a) (input .CompressionFailure) c') := by
      apply state_ext <;> simp [attempted, baseAdvance, enqueue, Advance, hfa, input, failed, c',
        Fail, notice, replaceNoticeError, replaceError, Interface.transmission]
      all_goals (cases a.prefaceDrained <;> rfl)
    obtain ⟨x2, hsw, hsub, hrep⟩ := finish bytes x1 a _ _ rfl rfl rfl hatt hrep1
    refine ⟨x2, _, ?_, hsub, hrep⟩
    have hrun : fictionet_engine_http2.Http2.decoder_error x .CompressionError = ok x1 := by
      unfold fictionet_engine_http2.Http2.decoder_error
      have hv : codeValid (code .CompressionError) = true := rfl
      simp only [hf, core.option.Option.is_none, Option.isNone_none, ↓reduceIte, valid_spec,
        bind_ok, hv]
      exact hfail
    simp [fictionet_engine_http2.Http2.step, hrun, hsw]

/-- RFC 9113 section 6.5.3: the oldest SETTINGS of ours written to the
transport is overdue (`settingsTimeout`'s test). -/
theorem settings_overdue_spec (bytes : B → List UInt8) (h : Represents bytes x a) :
    fictionet_engine_http2.Http2.settings_overdue x =
      ok (a.engine.settingsSentAt.head?.any
        (fun sent => sent + a.engine.rtt + a.engine.settingsDelay ≤ a.engine.now)) := by
  obtain ⟨ts, hts, hat⟩ := h.stamps
  unfold fictionet_engine_http2.Http2.settings_overdue
  rw [front_spec x.stamps ts hts, hat, h.rtt, h.settingsDelay, h.now]
  cases ts with
  | nil => simp
  | cons t rest =>
    by_cases h1 : x.now.val < t.val
    · simp [h1]; omega
    · obtain ⟨s, hs, hsv⟩ := ok_of_spec (UScalar.sub_spec (x := x.now) (y := t) (by omega))
      by_cases h2 : s.val < x.rtt.val
      · simp [h1, hs, h2]; omega
      · obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := s) (y := x.rtt) (by omega))
        have : x.settings_delay.val ≤ d.val ↔
            t.val + x.rtt.val + x.settings_delay.val ≤ x.now.val := by omega
        simp [h1, hs, h2, hd, this]

/-- RFC 9113 section 6.5.3: "If the sender of a SETTINGS frame does not
receive an acknowledgment within a reasonable amount of time, it MAY issue a
connection error of type SETTINGS_TIMEOUT." The timer runs from the frame's
write. -/
theorem settings_timeout_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) (hb : Memory.Bounded a) :
    ∃ x' a', fictionet_engine_http2.Http2.step x .SettingsTimeout = ok (true, x') ∧
      Taken a (input .SettingsTimeout) a' ∧ Represents bytes x' a' := by
  have hov := settings_overdue_spec bytes h
  let ov := a.engine.settingsSentAt.head?.any
    (fun sent => sent + a.engine.rtt + a.engine.settingsDelay ≤ a.engine.now)
  have htc := h.transportClosed
  by_cases hgo : x.failure = none ∧ x.transport_closed = false ∧ ov = true
  · obtain ⟨hf, hc, hv⟩ := hgo
    have hfa : a.engine.failure = none := by rw [h.failure, hf]; rfl
    let c' := (Fail a.engine .settingsTimeout).2
    have hl : ∀ k, Lookup c' k = Lookup a.engine k := lookup_same a c' rfl rfl rfl rfl
    obtain ⟨hcont, hget⟩ := content_same bytes h (base a) rfl (input .SettingsTimeout) c'
      (by intro _ _ e; cases e) (by intro _ _ e; cases e) hl
    obtain ⟨x1, hfail, hrep1⟩ := fail_spec bytes x a h hb hf .SettingsTimeout _ hcont hget
    have hatt : attempted {} a (input .SettingsTimeout) =
        failed a .settingsTimeout (contentAfter (base a) (input .SettingsTimeout) c') := by
      have hv' : a.engine.settingsSentAt.head?.any
          (fun sent => sent + a.engine.rtt + a.engine.settingsDelay ≤ a.engine.now) = true := hv
      apply state_ext <;> simp [attempted, baseAdvance, enqueue, Advance, hfa, input, failed, c',
        Fail, notice, replaceNoticeError, replaceError, Interface.transmission, htc, hc, hv']
      all_goals (cases a.prefaceDrained <;> rfl)
    obtain ⟨x2, hsw, hsub, hrep⟩ := finish bytes x1 a _ _ rfl rfl rfl hatt hrep1
    refine ⟨x2, _, ?_, hsub, hrep⟩
    have hrun : fictionet_engine_http2.Http2.settings_timeout x = ok x1 := by
      unfold fictionet_engine_http2.Http2.settings_timeout
      simp only [hf, hc, core.option.Option.is_none, Option.isNone_none, hov, bind_ok]
      have hv' : a.engine.settingsSentAt.head?.any
          (fun sent => sent + a.engine.rtt + a.engine.settingsDelay ≤ a.engine.now) = true := hv
      simp [hv', hfail]
    simp [fictionet_engine_http2.Http2.step, hrun, hsw]
  · have hquiet : (Advance {} a.engine .settingsTimeout) = ({}, a.engine) := by
      unfold Advance
      by_cases hf : x.failure = none
      · have hfa : a.engine.failure = none := by rw [h.failure, hf]; rfl
        simp only [hfa, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have : ¬ (a.engine.transportClosed = false ∧ ov = true) := by
          rw [htc]; intro ⟨h1, h2⟩; exact hgo ⟨hf, h1, h2⟩
        have : (!a.engine.transportClosed && ov) = false := by
          cases h1 : a.engine.transportClosed <;> cases h2 : ov <;> simp_all
        simp only [ov] at this
        simp [this]
      · have hfa : a.engine.failure.isSome = true := by
          rw [h.failure]; cases hx : x.failure
          · exact absurd hx hf
          · rfl
        simp [hfa]
    have hatt : attempted {} a (input .SettingsTimeout) =
        { a with content := contentAfter (base a) (input .SettingsTimeout) a.engine } := by
      apply state_ext <;> simp [attempted, baseAdvance, enqueue, input, hquiet]
      all_goals first
        | (intro h1 h2; rw [h2] at h1; simp at h1)
        | exact fragments_same bytes h a.engine rfl rfl rfl _ _ Iff.rfl Iff.rfl
    obtain ⟨x2, hsw, hsub, hrep⟩ := finish bytes x a _ _ rfl rfl rfl hatt
      (quiet_rep bytes h _ (by intro _ _ e; cases e) (by intro _ _ e; cases e))
    refine ⟨x2, _, ?_, hsub, hrep⟩
    have hrun : fictionet_engine_http2.Http2.settings_timeout x = ok x := by
      unfold fictionet_engine_http2.Http2.settings_timeout
      cases hf : x.failure with
      | some _ => simp
      | none =>
        cases hc : x.transport_closed with
        | true => simp
        | false =>
          have hv : ov = false := by
            cases hv : ov
            · rfl
            · exact absurd ⟨hf, hc, hv⟩ hgo
          simp only [ov] at hv
          simp [hov, hv]
    simp [fictionet_engine_http2.Http2.step, hrun, hsw]

#print axioms decoder_error_refines
#print axioms compression_failure_refines
#print axioms settings_timeout_refines

end Http2EngineFail

import IpRustLinksKeep
import IpRustFrees
import IpRustExpiry
import IpRustCharge

/-! # `keep`: a fragment joins its reassembly

`reassembly::Ip::keep` adds the fragment `piece` to the reassembly of key
`k`: in row `found` when one is held (moved last in the slot chain, the
fragment inserted after the fragment row `after`, the end and the
offset-zero record updated), or in a new row (`push_back`). It charges the
fragment's row and octets, the offset-zero record and, for a new
reassembly, its row and key, and releases a replaced offset-zero record.
When there is no fragment row, no reassembly row or not the storage, it
leaves the engine as it was.

`keep_spec`: the spec's `m.put k (some (accumulate ..))` (`Receive4.keep`,
`Receive6.keep`): when that state fits, the engine's result is related to
it; when the engine refuses, it does not fit. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Keep

variable {B : Type} (bytes : B → List U8)

/-- The spec state after `keep` adds `piece` (with the offset-zero record
`zero`, if any) to the reassembly of `k`. -/
def kept (m : IpSpec.Machine) (k : engine.Key) (piece : engine.Fragment B)
    (zero : Option (engine.Zero B)) : IpSpec.Machine :=
  m.put (key k) (some (IpSpec.accumulate m.now (m.lookup (key k)) (fragment bytes piece)
    (zero.map (IpRust.zero bytes))))

theorem linksOk_perm {T : Type} {N : Usize} {l : types.Links T N}
    {cs ds : List types.Chain} (h : LinksOk l cs) (p : cs.Perm ds) : LinksOk l ds := by
  have rows := List.Perm.flatMap_right (rowsOf l) p
  exact { h with
    disjoint := rows.nodup h.disjoint
    count := h.count.trans (p.map (fun c => c.len.val)).sum_eq
    held := fun r hr => (h.held r hr).trans rows.mem_iff
    below := fun r hr => h.below r (rows.mem_iff.mpr hr) }

theorem perm_eraseIdx_back {T : Type} (xs : List T) (p : Nat) (hp : p < xs.length) :
    xs.Perm (xs.eraseIdx p ++ [xs[p]]) := by
  rw [List.eraseIdx_eq_take_drop_succ]
  have split : xs = xs.take p ++ xs[p] :: xs.drop (p + 1) := by
    rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
  conv_lhs => rw [split]
  simpa only [List.append_assoc] using
    (List.Perm.refl (xs.take p)).append (List.perm_append_singleton xs[p] _).symm

theorem forall₂_eraseIdx {T U : Type} {R : T → U → Prop} {xs : List T} {ys : List U}
    (h : List.Forall₂ R xs ys) (p : Nat) : List.Forall₂ R (xs.eraseIdx p) (ys.eraseIdx p) := by
  induction h generalizing p with
  | nil => simp
  | cons h hs ih =>
    cases p with
    | zero => simpa using hs
    | succ p => simpa using List.Forall₂.cons h (ih p)

theorem forall₂_append {T U : Type} {R : T → U → Prop} {xs xs' : List T} {ys ys' : List U}
    (h : List.Forall₂ R xs ys) (h' : List.Forall₂ R xs' ys') :
    List.Forall₂ R (xs ++ xs') (ys ++ ys') := by
  induction h with
  | nil => exact h'
  | cons h hs ih => exact .cons h ih

theorem linksOk_empty {T : Type} {N : Usize} {l : types.Links T N}
    {cs : List types.Chain} (h : LinksOk l cs) : LinksOk l (cs ++ [types.Chain.EMPTY]) := by
  have rows : (cs ++ [types.Chain.EMPTY]).flatMap (rowsOf l) = cs.flatMap (rowsOf l) := by
    simp [rowsOf, types.Chain.EMPTY, chainRows]
  exact { h with
    disjoint := by rw [rows]; exact h.disjoint
    count := by simpa [types.Chain.EMPTY] using h.count
    held := by rw [rows]; exact h.held
    below := by rw [rows]; exact h.below }

theorem holds_empty {T : Type} {N : Usize} (l : types.Links T N) (sized : N.val ≤ endRow) :
    ChainHolds l types.Chain.EMPTY [] := by
  refine ⟨by simp [types.Chain.EMPTY], ?_, ?_,
    .inr ⟨by simp [rowsOf, types.Chain.EMPTY, chainRows], ?_⟩, ?_, ?_⟩
  · intro k hk; simp at hk
  · simpa [types.Chain.EMPTY, chainEnd, end_val] using sized
  · simpa [types.Chain.EMPTY, end_val] using sized
  · simp [rowsOf, types.Chain.EMPTY, chainRows]
  · simp [rowsOf, types.Chain.EMPTY, chainRows]

theorem slots_fragment_count {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (m : IpSpec.Machine) (rel : Rel bytes s m) :
    s.fragments.len.val = (m.slots.map (fun e => e.2.fragments.length)).sum := by
  obtain ⟨_, xs, _, good, hs, _⟩ := rel.slots
  rw [good.count]
  have counts : ∀ xs es,
      List.Forall₂ (fun r e => ∃ fs, ChainHolds s.fragments r.fragments fs ∧
        Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f) xs es →
      (xs.map (fun r => r.fragments.len.val)).sum =
        (es.map (fun e => e.2.fragments.length)).sum := by
    intro xs es hs
    induction hs with
    | nil => rfl
    | @cons r e rs es h hs ih =>
      obtain ⟨fs, hf, ⟨_, gs, perm, _, _, rfl⟩, _⟩ := h
      simp only [List.map_cons, List.sum_cons, slot, List.length_map]
      rw [hf.length, ← perm.length_eq, ih]
  simpa only [List.map_map, Function.comp_def] using counts xs m.slots hs

theorem insert_arranged (fs : List (engine.Fragment B)) (piece : engine.Fragment B)
    (sorted : fs.Pairwise (fun a b => a.start.val ≤ b.start.val)) :
    (fs.take (fs.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length ++
      piece :: fs.drop (fs.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length).Pairwise
        (fun a b => a.start.val ≤ b.start.val) := by
  induction fs with
  | nil => simp
  | cons a fs ih =>
    obtain ⟨low, sorted⟩ := List.pairwise_cons.mp sorted
    by_cases h : a.start.val ≤ piece.start.val
    · simp only [List.takeWhile_cons, decide_eq_true_eq, h, ↓reduceIte,
        List.length_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih sorted⟩
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact low b (List.mem_of_mem_take hb)
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact h
        · exact low b (List.mem_of_mem_drop hb)
    · simp only [List.takeWhile_cons, decide_eq_true_eq, h, ↓reduceIte,
        List.length_nil, List.take_zero, List.drop_zero, List.nil_append]
      exact List.pairwise_cons.mpr ⟨fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · have := low b hb; omega, List.pairwise_cons.mpr ⟨low, sorted⟩⟩

theorem numbered_append (gs : List (engine.Fragment B)) (piece : engine.Fragment B)
    (numbered : ∀ i (hi : i < gs.length), gs[i].arrival.val = i)
    (arrival : piece.arrival.val = gs.length) :
    ∀ i (hi : i < (gs ++ [piece]).length), (gs ++ [piece])[i].arrival.val = i := by
  intro i hi
  by_cases lt : i < gs.length
  · simpa [List.getElem_append_left lt] using numbered i lt
  · have eq : i = gs.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    simpa using arrival

theorem zero_charge_spec (inst : core.convert.AsRef B (Slice U8))
    (z : Option (engine.Zero B))
    (hin : ∀ zr, z = some zr → HeldIn bytes zr.header ∧ HeldIn bytes zr.invoking)
    (size : ∀ zr, z = some zr →
      0 < (held bytes zr.header).length + (held bytes zr.invoking).length ∧
      (held bytes zr.header).length + (held bytes zr.invoking).length ≤ 262144) :
    ∃ c : U64,
      (match (generalizing := false) z with
      | none => ok (none, 0#u64)
      | some zr => do
        let a ← types.Held.len inst zr.header
        let b ← types.Held.len inst zr.invoking
        let charge ← a + b
        ok (z, charge)) = ok (z, c) ∧
      c.val = (match z.map (zero bytes) with
        | none => 0 | some zr => zr.header.length + zr.invoking.length) ∧
      c.val ≤ 262144 ∧ (c.val = 0 ↔ z = none) := by
  cases z with
  | none => exact ⟨0#u64, rfl, rfl, by decide, by simp⟩
  | some zr =>
    obtain ⟨hh, hi⟩ := hin zr rfl
    obtain ⟨pos, bound⟩ := size zr rfl
    obtain ⟨a, ha, av⟩ := held_len bytes inst zr.header hh
    obtain ⟨b, hb, bv⟩ := held_len bytes inst zr.invoking hi
    obtain ⟨c, hc, cv⟩ := add_ok a b (by omega)
    refine ⟨c, by simp [ha, hb, hc], ?_, by omega, by simp; omega⟩
    simp only [Option.map_some, zero, List.length_set]
    rw [cv, av, bv]

theorem lookup_slot (m : IpSpec.Machine) (p : Nat) (hp : p < m.slots.length)
    (nd : IpSpec.SlotsDistinct m) : m.lookup m.slots[p].1 = some m.slots[p].2 := by
  have find : ∀ (es : List (IpSpec.Key × IpSpec.Reassembly)) (p : Nat)
      (hp : p < es.length), (es.map Prod.fst).Nodup →
      es.find? (fun e => e.1 == es[p].1) = some es[p] := by
    intro es
    induction es with
    | nil => intro p hp; simp at hp
    | cons a es ih =>
      intro p hp nd
      obtain ⟨ne, nd⟩ := List.nodup_cons.mp nd
      cases p with
      | zero => simp
      | succ p =>
        have hp : p < es.length := by simpa using hp
        have neq : a.1 ≠ es[p].1 := by
          intro h
          exact ne (h ▸ List.mem_map_of_mem (List.getElem_mem hp))
        simpa [List.find?_cons, neq] using ih p hp nd
  simp [IpSpec.Machine.lookup, find m.slots p hp nd]

theorem kept_storage_balance (m : IpSpec.Machine) (k : engine.Key) (piece : engine.Fragment B)
    (z : Option (engine.Zero B)) :
    (kept bytes m k piece z).storage +
        IpSpec.storageList (fun e => e.1.storage + e.2.storage) m.slots =
      m.storage + IpSpec.storageList (fun e => e.1.storage + e.2.storage)
        (kept bytes m k piece z).slots := by
  unfold IpSpec.Machine.storage kept IpSpec.Machine.put
  dsimp only
  omega

theorem zero_storage_at {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (row : Usize) (r : engine.Reassembly B)
    (rowS : row.val < S.val) (item : s.slots.items.val[row.val]? = some (some r))
    (rin : ReassemblyIn bytes r)
    (small : (match r.zero.map (zero bytes) with
      | none => 0 | some zr => zr.header.length + zr.invoking.length) < 2 ^ 64) :
    ∃ c, reassembly.Ip.zero_storage inst s row = ok c ∧
      c.val = (match r.zero.map (zero bytes) with
        | none => 0 | some zr => zr.header.length + zr.invoking.length) := by
  unfold reassembly.Ip.zero_storage
  rw [links_get_some s.slots row rowS r item, bind_ok]
  dsimp only
  cases hz : r.zero with
  | none => exact ⟨0#u64, rfl, rfl⟩
  | some zr =>
    obtain ⟨hh, hi⟩ := rin zr hz
    obtain ⟨a, ha, av⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst zr.header hh
    obtain ⟨b, hb, bv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst zr.invoking hi
    simp only [hz, Option.map_some, zero, List.length_set] at small
    obtain ⟨c, hc, cv⟩ := add_ok a b (by rw [av, bv]; exact small)
    refine ⟨c, by simp only [ha, hb, hc, bind_ok], ?_⟩
    simp only [Option.map_some, zero, List.length_set]
    rw [cv, av, bv]

theorem kept_rel {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (k : engine.Key) (piece : engine.Fragment B)
    (z : Option (engine.Zero B)) (l : types.Links (engine.Reassembly B) S)
    (ch : types.Chain) (f : types.Links (engine.Fragment B) F) (v : U64)
    (slots : LinksOk l [ch] ∧
      ∃ xs, ChainHolds l ch xs ∧ LinksOk f (xs.map (·.fragments)) ∧
        List.Forall₂ (fun r e => ∃ fs, ChainHolds f r.fragments fs ∧
          Arranged bytes r fs e ∧ ∀ a ∈ fs, FragmentIn bytes a) xs (kept bytes m k piece z).slots ∧
        ∀ r ∈ xs, ReassemblyIn bytes r)
    (storage : v.val = (kept bytes m k piece z).storage)
    (budget : (kept bytes m k piece z).storage ≤ s.config.state_budget.val)
    (frags : ((kept bytes m k piece z).slots.map (fun e => e.2.fragments.length)).sum ≤ F.val)
    (fresh : IpSpec.Fresh (conf s.config Q S F H) (kept bytes m k piece z))
    (headers : ∀ e ∈ (kept bytes m k piece z).slots, IpSpec.ZeroHasHeader e) :
    Rel bytes { s with slots := l, slot_chain := ch, fragments := f, storage := v }
      (kept bytes m k piece z) := by
  exact {
    now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
    errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
    sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
    icmp := rel.icmp, delivered := rel.delivered, slots := slots
    recent := rel.recent, sent := rel.sent, paths := rel.paths, routes := rel.routes
    failed := rel.failed, controls := rel.controls, errors := rel.errors
    storage := storage.symm
    fits := ⟨budget, rel.fits.2.1, rel.fits.2.2.1, rel.fits.2.2.2.1,
      rel.fits.2.2.2.2.1, frags, rel.fits.2.2.2.2.2.2⟩
    distinct := IpSpec.distinct_put _ _ _ rel.distinct
    oneRoute := rel.oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily
    routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
    freshSlots := fresh, zeroHeaders := headers, valid := rel.valid
    issued := rel.issued, ids := rel.ids }

theorem keep_finish {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m' : IpSpec.Machine) (rel : Rel bytes s m)
    (found : Usize) (added replaced : U64) (next : Result (engine.Ip B Q S F H))
    (call : Result (Bool × engine.Ip B Q S F H))
    (run : call = do
      let bF ← types.Links.is_full s.fragments
      if bF then ok (true, s) else
        let bS ← types.Links.is_full s.slots
        if (found >= S) && bS then ok (true, s) else
          let bFit ← reassembly.Ip.fits_after inst s added replaced
          if bFit then
            let t ← next
            let t' ← engine.Ip.release_storage inst t replaced
            let v ← t'.storage + added
            ok (true, { t' with storage := v })
          else ok (true, s))
    (replaced_le : replaced.val ≤ s.storage.val)
    (storage : m'.storage = s.storage.val - replaced.val + added.val)
    (frags : (m'.slots.map (fun e => e.2.fragments.length)).sum = s.fragments.len.val + 1)
    (slotRoom : S.val ≤ found.val → s.slots.len.val < S.val)
    (take : s.fragments.len.val < F.val → m'.storage ≤ s.config.state_budget.val →
      ∀ v : U64, v.val = m'.storage →
      ∃ l ch f, next = ok { s with slots := l, slot_chain := ch, fragments := f } ∧
        Rel bytes { s with slots := l, slot_chain := ch, fragments := f, storage := v } m') :
    ∃ s', call = ok (true, s') ∧ s'.config = s.config ∧ HandlesStep s s' ∧
      (Rel bytes s' m' ∨ (s' = s ∧ ¬ m'.Fits (conf s.config Q S F H))) := by
  rw [run]
  simp only [types.Links.is_full, bind_ok]
  by_cases full : s.fragments.len ≥ F
  · simp only [full]
    refine ⟨s, rfl, rfl, HandlesStep.refl s, .inr ⟨rfl, fun fits => ?_⟩⟩
    have := fits.2.2.2.2.2.1
    have := (UScalar.le_equiv _ _).mp full
    simp only [conf] at *
    omega
  have roomF : s.fragments.len.val < F.val := by
    have : ¬ F.val ≤ s.fragments.len.val := fun h => full ((UScalar.le_equiv _ _).mpr h)
    omega
  have noFull : ¬ ((found >= S) && (s.slots.len >= S)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    intro h
    have := slotRoom ((UScalar.le_equiv _ _).mp h.1)
    have := (UScalar.le_equiv _ _).mp h.2
    omega
  simp only [full, noFull, fits_after_spec inst s added replaced replaced_le
    (by simpa only [conf, rel.storage] using rel.fits.1), bind_ok]
  by_cases budget : m'.storage ≤ s.config.state_budget.val
  · have b : s.storage.val - replaced.val + added.val ≤ s.config.state_budget.val := by omega
    simp only [b, decide_true, ↓reduceIte]
    obtain ⟨u, hu, uv⟩ := ok_of_spec (UScalar.sub_spec (x := s.storage) (y := replaced) replaced_le)
    have uv : u.val = s.storage.val - replaced.val := uv.1
    obtain ⟨v, hv, vv⟩ := add_ok u added (by have := s.config.state_budget.hBounds; scalar_tac)
    obtain ⟨l, ch, f, hn, hr⟩ := take roomF budget v (by omega)
    have release : engine.Ip.release_storage inst
        { s with slots := l, slot_chain := ch, fragments := f } replaced =
        ok { s with slots := l, slot_chain := ch, fragments := f, storage := u } := by
      unfold engine.Ip.release_storage
      simp only [show s.storage ≥ replaced from (UScalar.le_equiv _ _).mpr replaced_le,
        ↓reduceIte, hu, bind_ok]
    simp only [hn, release, hv, bind_ok]
    exact ⟨_, rfl, rfl, HandlesStep.of_same rfl rfl rfl rfl, .inl hr⟩
  · have b : ¬ s.storage.val - replaced.val + added.val ≤ s.config.state_budget.val := by omega
    simp only [b, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨s, rfl, rfl, HandlesStep.refl s, .inr ⟨rfl, fun fits => budget fits.1⟩⟩

theorem add_fragment_tail {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (xs : List (engine.Reassembly B))
    (es : List (IpSpec.Key × IpSpec.Reassembly)) (r : engine.Reassembly B)
    (fs gs : List (engine.Fragment B)) (row : Usize) (piece : engine.Fragment B)
    (z : Option (engine.Zero B)) (last : Option U32) (after : Usize)
    (okS : LinksOk s.slots [s.slot_chain])
    (holdS : ChainHolds s.slots s.slot_chain (xs ++ [r]))
    (hrow : (rowsOf s.slots s.slot_chain)[xs.length]? = some row.val)
    (okF : LinksOk s.fragments (xs.map (·.fragments) ++ [r.fragments]))
    (holdF : ChainHolds s.fragments r.fragments fs)
    (others : List.Forall₂ (fun r e => ∃ fs, ChainHolds s.fragments r.fragments fs ∧
      Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f) xs es)
    (rin : ∀ a ∈ xs ++ [r], ReassemblyIn bytes a)
    (sorted : fs.Pairwise (fun a b => a.start.val ≤ b.start.val))
    (perm : gs.Perm fs) (numbered : ∀ i (hi : i < gs.length), gs[i].arrival.val = i)
    (held_ : r.held.val = IpSpec.storageList (fun f => f.bytes.length) (gs.map (fragment bytes)))
    (fin : ∀ f ∈ fs, FragmentIn bytes f) (pieceIn : FragmentIn bytes piece)
    (zin : ∀ zr, z = some zr → HeldIn bytes zr.header ∧ HeldIn bytes zr.invoking)
    (arrival : piece.arrival.val = gs.length)
    (bound : r.held.val + (1 + (held bytes piece.data).length) < 2 ^ 64)
    (room : s.fragments.len.val < F.val) (sized : F.val ≤ endRow)
    (place :
      ((fs.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length = 0 ∧
          F.val ≤ after.val) ∨
        (0 < (fs.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length ∧
          (rowsOf s.fragments r.fragments)[
            (fs.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length - 1]? =
            some after.val)) :
    ∃ l f r', reassembly.Ip.add_fragment inst s row piece z last after =
        ok { s with slots := l, fragments := f } ∧
      r'.key = r.key ∧ r'.first = r.first ∧ r'.last = last ∧
      r'.zero = (match z with | none => r.zero | some _ => z) ∧ r'.abandoned = r.abandoned ∧
      LinksOk l [s.slot_chain] ∧ ChainHolds l s.slot_chain (xs ++ [r']) ∧
      LinksOk f ((xs ++ [r']).map (·.fragments)) ∧
      List.Forall₂ (fun r e => ∃ fs, ChainHolds f r.fragments fs ∧
        Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f)
        (xs ++ [r']) (es ++ [slot bytes r' (gs ++ [piece])]) ∧
      (∀ r ∈ xs ++ [r'], ReassemblyIn bytes r) := by
  have hp : xs.length < (xs ++ [r]).length := by simp
  have rget : (xs ++ [r])[xs.length] = r := by simp
  have rowS : row.val < S.val := by
    have := okS.below row.val (by simpa using List.mem_of_getElem? hrow)
    have := okS.fresh
    omega
  obtain ⟨j, hj, item⟩ := holdS.items xs.length hp
  rw [hrow] at hj
  cases hj
  rw [rget] at item
  have read : reassembly.Ip.slot_fragments inst s row = ok r.fragments := by
    simp [reassembly.Ip.slot_fragments, links_get_some s.slots row rowS r item]
  obtain ⟨len, hlen, lenv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst piece.data pieceIn
  obtain ⟨charge, hc, cv⟩ := add_ok 1#u64 len (by simp; omega)
  have cv : charge.val = 1 + (held bytes piece.data).length := by simpa [lenv] using cv
  obtain ⟨h, hh, hv⟩ := add_ok r.held charge (by omega)
  let i := (fs.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length
  have hi : i ≤ fs.length := (List.takeWhile_sublist _).length_le
  obtain ⟨j, f, c, runF, _, _, goodF, storedF, _, _, othersF, _, _⟩ :=
    insert_after_spec s.fragments (xs.map (·.fragments)) [] r.fragments fs piece
      (by simpa using okF) holdF room sized i hi after place
  let r' : engine.Reassembly B := { r with
    fragments := c
    held := h
    last := last
    zero := (match z with | none => r.zero | some _ => z) }
  obtain ⟨back, runS, goodS, storedS, _, _, _, _⟩ :=
    get_mut_spec s.slots [s.slot_chain] s.slot_chain (by simp) (xs ++ [r]) okS holdS
      xs.length hp row hrow r'
  rw [rget] at runS
  have set_last : (xs ++ [r]).set xs.length r' = xs ++ [r'] := by simp
  rw [set_last] at storedS
  have arranged : Arranged bytes r' (fs.take i ++ piece :: fs.drop i)
      (slot bytes r' (gs ++ [piece])) := by
    refine ⟨insert_arranged fs piece sorted, gs ++ [piece], ?_,
      numbered_append gs piece numbered arrival, ?_, rfl⟩
    · apply (perm.append (List.Perm.refl [piece])).trans
      have hp := (List.Perm.refl (fs.take i)).append
        (List.perm_append_singleton piece (fs.drop i))
      simpa only [← List.append_assoc, List.take_append_drop] using hp
    · simp only [r', IpSpec.storageList, List.map_append, List.map_singleton,
        Admission.charge_append, Admission.charge_singleton] at held_ ⊢
      simp only [fragment]
      omega
  refine ⟨back (some r'), f, r', ?_, rfl, rfl, rfl, (by cases z <;> rfl), rfl, goodS, storedS,
    by simpa [r', List.map_append] using goodF, ?_, ?_⟩
  · unfold reassembly.Ip.add_fragment
    simp only [read, hlen, hc, runF, bind_ok]
    simp only [runS, bind_ok]
    cases z <;> simp [hh, r']
  · apply forall₂_append
    · have transport : ∀ as_ bs,
          List.Forall₂ (fun r e => ∃ fs, ChainHolds s.fragments r.fragments fs ∧
            Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f) as_ bs →
          (∀ r ∈ as_, ∀ fs, ChainHolds s.fragments r.fragments fs →
            ChainHolds f r.fragments fs) →
          List.Forall₂ (fun r e => ∃ fs, ChainHolds f r.fragments fs ∧
            Arranged bytes r fs e ∧ ∀ f ∈ fs, FragmentIn bytes f) as_ bs := by
        intro as_ bs hs
        induction hs with
        | nil => intro _; exact .nil
        | @cons a b as_ bs h hs ih =>
          intro tr
          obtain ⟨fs, hf, ha, hin⟩ := h
          exact .cons ⟨fs, tr a (by simp) fs hf, ha, hin⟩
            (ih (fun r hr => tr r (by simp [hr])))
      exact transport xs es others (fun r hr =>
        othersF r.fragments (by simpa using List.mem_map_of_mem hr))
    · exact .cons ⟨_, storedF, arranged, fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · exact fin a (List.mem_of_mem_take ha)
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact pieceIn
          · exact fin a (List.mem_of_mem_drop ha)⟩ .nil
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact rin a (List.mem_append_left _ ha)
    · have eq : a = r' := by simpa using ha
      subst a
      intro zr hz
      cases z with
      | none => exact rin r (by simp) zr hz
      | some zr' => exact zin zr hz

/-- RFC 791 3.2 and RFC 8200 4.5 (`Receive4.keep`, `Receive6.keep`):
`keep` on a fragment whose reassembly is in row `found` (`END` for a new
one), with its end `last` (`FinalEnd`), numbered after the held ones, and
placed after the last held fragment that starts at or before it (`after`;
`END` when none does), always takes it. The result is related to the
spec's state with the fragment added (`kept`), or, when the engine has no
room, it is the engine as it was and that state does not fit. -/
theorem keep_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (found : Usize) (k : engine.Key) (piece : engine.Fragment B)
    (zero : Option (engine.Zero B)) (last : Option U32) (after : Usize)
    (room : IpSpec.Available (conf s.config Q S F H) m (key k))
    (at_ : (S.val ≤ found.val ∧ m.lookup (key k) = none) ∨
      ∃ p : Nat, (rowsOf s.slots s.slot_chain)[p]? = some found.val ∧
        (m.slots[p]?).map Prod.fst = some (key k))
    (pieceIn : FragmentIn bytes piece)
    (pieceSmall : (held bytes piece.data).length ≤ 65535)
    (zeroIn : ∀ zr, zero = some zr → HeldIn bytes zr.header ∧ HeldIn bytes zr.invoking)
    (zeroSize : ∀ zr, zero = some zr →
      0 < (held bytes zr.header).length + (held bytes zr.invoking).length ∧
      (held bytes zr.header).length + (held bytes zr.invoking).length ≤ 262144)
    (arrival : piece.arrival.val = (((m.lookup (key k)).map (·.fragments)).getD []).length)
    (lastV : last.map (·.val) =
      IpSpec.FinalEnd ((m.lookup (key k)).bind (·.last)) (fragment bytes piece))
    (place : ∀ r fs, found.val < S.val → s.slots.items.val[found.val]? = some (some r) →
      ChainHolds s.fragments r.fragments fs →
      ((fs.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length = 0 ∧
          F.val ≤ after.val) ∨
        (0 < (fs.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length ∧
          (rowsOf s.fragments r.fragments)[
            (fs.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length - 1]? =
            some after.val))
    (fresh : IpSpec.Fresh (conf s.config Q S F H) (kept bytes
      m k piece zero))
    (headers : ∀ e ∈ (kept bytes m k piece zero).slots,
      IpSpec.ZeroHasHeader e) :
    ∃ s', reassembly.Ip.keep inst s found k piece zero last after = ok (true, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧
      (Rel bytes s' (kept bytes m k piece zero) ∨
        (s' = s ∧ ¬ (kept bytes m k piece zero).Fits
          (conf s.config Q S F H))) := by
  obtain ⟨okS, xs, holdS, okF, inSlots, rin⟩ := rel.slots
  have count := slots_fragment_count bytes s m rel
  obtain ⟨len, hlen, lenv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst piece.data pieceIn
  obtain ⟨pc, hpc, pcv⟩ := add_ok 1#u64 len (by simp; omega)
  have pcv : pc.val = 1 + (held bytes piece.data).length := by simpa [lenv] using pcv
  obtain ⟨zc, hz, zcv, zbound, znone⟩ :=
    zero_charge_spec bytes inst.coreconvertAsRefSelfSliceU8Inst zero zeroIn zeroSize
  obtain ⟨mid, hmid, midv⟩ := add_ok pc zc (by omega)
  have lenx := inSlots.length_eq
  have lenS : s.slots.len.val = xs.length := by
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      holdS.length] using okS.count
  rcases at_ with ⟨foundS, look⟩ | ⟨p, hrow, hk⟩
  · have noFound : ¬ found < S := fun h => by
      have := (UScalar.lt_equiv _ _).mp h
      omega
    have noKeys : ∀ e ∈ m.slots, e.1 ≠ key k := by
      simpa only [IpSpec.Machine.lookup, Option.map_eq_none_iff, List.find?_eq_none,
        beq_iff_eq] using look
    have filter : m.slots.filter (fun e => e.1 != key k) = m.slots := by
      apply List.filter_eq_self.mpr
      intro e he
      simpa using noKeys e he
    have put : (kept bytes m k piece zero).slots = m.slots ++
        [(key k, IpSpec.accumulate m.now none (fragment bytes piece) (zero.map (IpRust.zero bytes)))] := by
      unfold kept
      rw [IpSpec.Machine.put_eq]
      simp only [look, filter]
    obtain ⟨kc, hkc, kcv⟩ := key_storage_spec k
    obtain ⟨fc, hfc, fcv⟩ := add_ok 1#u64 kc (by
      have : (key k).storage ≤ 32 := by cases k <;> simp [key, IpSpec.Key.storage, length_a4, length_a16]
      simp; omega)
    have fcv : fc.val = 1 + (key k).storage := by simpa [kcv] using fcv
    obtain ⟨added, ha, av⟩ := add_ok mid fc (by
      have : (key k).storage ≤ 32 := by cases k <;> simp [key, IpSpec.Key.storage, length_a4, length_a16]
      omega)
    have av : added.val = 1 + (held bytes piece.data).length + zc.val + (1 + (key k).storage) := by omega
    have replaced : (if zc > 0#u64 then reassembly.Ip.zero_storage inst s found else ok 0#u64) =
        ok 0#u64 := by
      have get := links_get_end s.slots found ((UScalar.le_equiv _ _).mpr foundS)
      simp only [reassembly.Ip.zero_storage, get, bind_ok]
      split <;> rfl
    have replacedNat : (if 0 < zc.val then reassembly.Ip.zero_storage inst s found else ok 0#u64) =
        ok 0#u64 := by simpa using replaced
    have storage : (kept bytes m k piece zero).storage = s.storage.val + added.val := by
      have bal := kept_storage_balance bytes m k piece zero
      rw [put] at bal
      have ns : (IpSpec.accumulate m.now none (fragment bytes piece)
          (zero.map (IpRust.zero bytes))).storage = 1 + (held bytes piece.data).length + zc.val := by
        simp only [IpSpec.accumulate, IpSpec.Reassembly.storage]
        rw [zcv]
        simp [IpSpec.storageList, fragment]
        cases zero <;> rfl
      simp only [IpSpec.storageList, Admission.charge_append, Admission.charge_singleton] at bal
      rw [ns, rel.storage] at bal
      omega
    have frags : ((kept bytes m k piece zero).slots.map (fun e => e.2.fragments.length)).sum =
        s.fragments.len.val + 1 := by
      simp only [put, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        IpSpec.accumulate, List.length_singleton, count]
    have roomS : s.slots.len.val < S.val := by
      rcases room with present | room
      · exact False.elim (present look)
      · have : m.slots.length < S.val := lt_of_lt_of_le room (Nat.min_le_right _ _)
        omega
    let r : engine.Reassembly B := {
      key := k, first := s.now, fragments := types.Chain.EMPTY, held := 0#u64
      last := last, zero := zero, abandoned := false }
    let next : Result (engine.Ip B Q S F H) := do
      let (pushed, l, ch) ← types.Links.push_back s.slots s.slot_chain r
      match pushed with
      | core.result.Result.Ok row =>
        reassembly.Ip.add_fragment inst { s with slots := l, slot_chain := ch }
          row piece none last types.END
      | core.result.Result.Err _ => ok { s with slots := l, slot_chain := ch }
    apply keep_finish bytes inst s m (kept bytes m k piece zero) rel found added 0#u64 next
      (reassembly.Ip.keep inst s found k piece zero last after)
    · unfold reassembly.Ip.keep
      simp only [hlen, hpc, bind_ok]
      cases zero <;> simp only at hz ⊢
      all_goals rw [hz, bind_ok]
      all_goals simp [noFound, hkc, hfc, replacedNat, hmid, ha, next, r]
      all_goals rfl
    · simp
    · simpa using storage
    · exact frags
    · exact fun _ => roomS
    · intro roomF budget v vv
      obtain ⟨row, l, ch, push, _, _, _, goodS, storedS, rows, _, _⟩ :=
        push_back_spec s.slots s.slot_chain xs r okS holdS roomS rel.sizes.2.1
      have row : (rowsOf l ch)[xs.length]? = some row.val := by
        rw [rows]
        have len : (rowsOf s.slots s.slot_chain).length = xs.length := by
          simp [rowsOf, chainRows_length, holdS.length]
        simp [← len]
      have rin' : ∀ a ∈ xs ++ [r], ReassemblyIn bytes a := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact rin a ha
        · have eq : a = r := by simpa using ha
          subst a
          exact zeroIn
      obtain ⟨l', f, r', add, kr, first, last', zr, abandoned, goodS', storedS', goodF', views, rin''⟩ :=
        add_fragment_tail bytes inst { s with slots := l, slot_chain := ch } xs m.slots r [] []
          _ piece none last types.END goodS storedS row
          (by simpa [r] using linksOk_empty okF) (holds_empty _ rel.sizes.2.2)
          inSlots rin' (by simp) (.refl []) (by simp) rfl (by simp) pieceIn
          (by simp) (by simpa [look] using arrival) (by simp [r]; omega)
          roomF rel.sizes.2.2 (.inl ⟨rfl, by simpa [end_val] using rel.sizes.2.2⟩)
      have view : slot bytes r' ([] ++ [piece]) =
          (key k, IpSpec.accumulate m.now none (fragment bytes piece) (zero.map (IpRust.zero bytes))) := by
        have lv : last.map (·.val) = IpSpec.FinalEnd none (fragment bytes piece) := by
          simpa [look] using lastV
        simp only [slot, kr, first, last', zr, abandoned, r, IpSpec.accumulate,
          List.nil_append, List.map_singleton, rel.now, lv]
      refine ⟨l', ch, f, ?_, kept_rel bytes s m rel k piece zero l' ch f v
        ⟨goodS', xs ++ [r'], storedS', goodF', ?_, rin''⟩ vv budget (by omega) fresh headers⟩
      · dsimp only [next]
        rw [push, bind_ok]
        exact add
      · rw [put, ← view]
        exact views
  · have hp : p < m.slots.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hk
      simp at hk
    have hpx : p < xs.length := by omega
    have kk : m.slots[p].1 = key k := by
      rw [List.getElem?_eq_getElem hp] at hk
      simpa using hk
    have look : m.lookup (key k) = some m.slots[p].2 := by
      rw [← kk]
      exact lookup_slot m p hp rel.distinct
    obtain ⟨fs, holdF, ⟨sorted, gs, perm, numbered, held_, he⟩, fin⟩ := inSlots.get hpx hp
    simp only [List.get_eq_getElem] at he held_ holdF
    obtain ⟨j, hj, item⟩ := holdS.items p hpx
    rw [hrow] at hj
    cases hj
    have rowS : found.val < S.val := by
      have := okS.below found.val (by simpa using List.mem_of_getElem? hrow)
      have := okS.fresh
      omega
    have foundLt : found < S := (UScalar.lt_equiv _ _).mpr rowS
    have put : (kept bytes m k piece zero).slots = m.slots.eraseIdx p ++
        [(key k, IpSpec.accumulate m.now (some m.slots[p].2)
          (fragment bytes piece) (zero.map (IpRust.zero bytes)))] := by
      unfold kept
      rw [IpSpec.Machine.put_eq, ← kk, filter_key_eraseIdx _ p hp rel.distinct]
      simp only [kk, look]
    have oldCharge := storageList_eraseIdx (fun e : IpSpec.Key × IpSpec.Reassembly =>
      e.1.storage + e.2.storage) m.slots p hp
    have below : 1 + m.slots[p].1.storage + m.slots[p].2.storage ≤ s.storage.val := by
      have st := rel.storage
      unfold IpSpec.Machine.storage at st
      omega
    let oldZero : Nat := match xs[p].zero.map (IpRust.zero bytes) with
      | none => 0 | some zr => zr.header.length + zr.invoking.length
    have oldStorage : m.slots[p].2.storage = xs[p].held.val + oldZero := by
      rw [he]
      change IpSpec.storageList (fun f => f.bytes.length) (gs.map (fragment bytes)) + oldZero = _
      rw [held_]
    have zeroSmall : (match xs[p].zero.map (IpRust.zero bytes) with
        | none => 0 | some zr => zr.header.length + zr.invoking.length) < 2 ^ 64 := by
      change oldZero < 2 ^ 64
      rw [oldStorage] at below
      have bounds : s.storage.val < 2 ^ 64 := s.storage.hBounds
      omega
    obtain ⟨oldZ, oldRun, oldV⟩ := zero_storage_at bytes inst s found xs[p] rowS item
      (rin _ (List.getElem_mem hpx)) zeroSmall
    let replaced : U64 := if zc > 0#u64 then oldZ else 0#u64
    have repRun : (if zc > 0#u64 then reassembly.Ip.zero_storage inst s found else ok 0#u64) =
        ok replaced := by
      by_cases h : zc > 0#u64 <;> simp only [h, ↓reduceIte, oldRun, replaced]
    have repRunNat : (if 0 < zc.val then reassembly.Ip.zero_storage inst s found else ok 0#u64) =
        ok replaced := by simpa using repRun
    have repNone : zero = none → replaced.val = 0 := by
      intro zn
      have cz := znone.mpr zn
      simp only [replaced, show ¬ zc > 0#u64 by scalar_tac, ↓reduceIte]
      rfl
    have repSome : zero ≠ none → replaced.val = oldZero := by
      intro zn
      have cz : zc.val ≠ 0 := fun h => zn (znone.mp h)
      have pos : zc > 0#u64 := by scalar_tac
      simpa only [replaced, pos, ↓reduceIte] using oldV
    have repLe : replaced.val ≤ s.storage.val := by
      rw [oldStorage] at below
      by_cases zn : zero = none
      · rw [repNone zn]; omega
      · rw [repSome zn]; omega
    obtain ⟨added, ha, av⟩ := add_ok mid 0#u64 (by have := mid.hBounds; scalar_tac)
    have av : added.val = 1 + (held bytes piece.data).length + zc.val := by simp at av; omega
    have storage : (kept bytes m k piece zero).storage =
        s.storage.val - replaced.val + added.val := by
      have bal := kept_storage_balance bytes m k piece zero
      rw [put] at bal
      simp only [IpSpec.storageList, Admission.charge_append, Admission.charge_singleton] at bal
      have oldFrag : IpSpec.storageList (fun f => f.bytes.length) m.slots[p].2.fragments =
          xs[p].held.val := by rw [he]; exact held_.symm
      have newStorage : (IpSpec.accumulate m.now (some m.slots[p].2)
          (fragment bytes piece) (zero.map (IpRust.zero bytes))).storage =
          xs[p].held.val + (1 + (held bytes piece.data).length) +
            (match (generalizing := false) zero with
            | none => oldZero
            | some _ => zc.val) := by
        have frag : IpSpec.storageList (fun f => f.bytes.length)
            (m.slots[p].2.fragments ++ [fragment bytes piece]) =
            xs[p].held.val + (1 + (held bytes piece.data).length) := by
          simpa only [IpSpec.storageList, Admission.charge_append, Admission.charge_singleton,
            fragment] using congrArg (· + (1 + (held bytes piece.data).length)) oldFrag
        cases hz0 : zero with
        | none =>
          simp only [IpSpec.accumulate, Option.map_none, IpSpec.Reassembly.storage, frag]
          rw [he]
          rfl
        | some zz =>
          simp only [IpSpec.accumulate, Option.map_some, IpSpec.Reassembly.storage, frag]
          have zv := zcv
          rw [hz0] at zv
          simp only [Option.map_some] at zv
          rw [← zv]
      rw [newStorage, rel.storage] at bal
      simp only [IpSpec.storageList] at oldCharge
      rw [oldStorage, kk] at oldCharge
      cases hz0 : zero with
      | none =>
        have rv := repNone hz0
        have zv := znone.mpr hz0
        simp only [hz0] at bal
        omega
      | some zz =>
        have rv := repSome (by simp [hz0])
        simp only [hz0] at bal
        omega
    have frags : ((kept bytes m k piece zero).slots.map (fun e => e.2.fragments.length)).sum =
        s.fragments.len.val + 1 := by
      have e := storageList_eraseIdx (fun e : IpSpec.Key × IpSpec.Reassembly =>
        e.2.fragments.length) m.slots p hp
      have permSum := ((perm_eraseIdx_back m.slots p hp).map (fun e => e.2.fragments.length)).sum_eq
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at permSum
      simp only [put, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        IpSpec.accumulate, List.length_append, List.length_singleton, count]
      omega
    let next : Result (engine.Ip B Q S F H) := do
      let (_, l, ch) ← types.Links.move_to_back s.slots s.slot_chain found
      reassembly.Ip.add_fragment inst { s with slots := l, slot_chain := ch }
        found piece zero last after
    apply keep_finish bytes inst s m (kept bytes m k piece zero) rel found added replaced next
      (reassembly.Ip.keep inst s found k piece zero last after)
    · unfold reassembly.Ip.keep
      simp only [hlen, hpc, bind_ok]
      cases zero <;> simp only at hz ⊢
      all_goals rw [hz, bind_ok]
      all_goals simp [foundLt, repRunNat, hmid, ha, next]
    · exact repLe
    · exact storage
    · exact frags
    · intro h; omega
    · intro roomF budget v vv
      obtain ⟨l, ch, move, goodS, storedS, rows, items, _, _, _⟩ :=
        move_to_back_spec s.slots s.slot_chain xs okS holdS rel.sizes.2.1 p hpx found hrow
      have newRow : (rowsOf l ch)[(xs.eraseIdx p).length]? = some found.val := by
        rw [rows]
        have len : ((rowsOf s.slots s.slot_chain).eraseIdx p).length = (xs.eraseIdx p).length := by
          rw [List.length_eraseIdx_of_lt (by simpa [rowsOf, chainRows_length, holdS.length] using hpx),
            List.length_eraseIdx_of_lt hpx]
          simp [rowsOf, chainRows_length, holdS.length]
        simp [← len]
      have movedF : LinksOk s.fragments ((xs.eraseIdx p).map (·.fragments) ++ [xs[p].fragments]) := by
        simpa only [List.map_append, List.map_singleton] using
          linksOk_perm okF ((perm_eraseIdx_back xs p hpx).map (·.fragments))
      have heldBound : xs[p].held.val + (1 + (held bytes piece.data).length) < 2 ^ 64 := by
        have old := below
        rw [oldStorage] at old
        have st : xs[p].held.val + (1 + (held bytes piece.data).length) ≤
            (kept bytes m k piece zero).storage := by
          rw [storage]
          by_cases zn : zero = none
          · rw [repNone zn]; omega
          · rw [repSome zn]; omega
        have bounds : s.config.state_budget.val < 2 ^ 64 := s.config.state_budget.hBounds
        omega
      have rin' : ∀ a ∈ xs.eraseIdx p ++ [xs[p]], ReassemblyIn bytes a := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact rin a (List.mem_of_mem_eraseIdx ha)
        · have eq : a = xs[p] := by simpa using ha
          rw [eq]
          exact rin _ (List.getElem_mem hpx)
      obtain ⟨l', f, r', add, kr, first, last', zr, abandoned, goodS', storedS', goodF', views, rin''⟩ :=
        add_fragment_tail bytes inst { s with slots := l, slot_chain := ch }
          (xs.eraseIdx p) (m.slots.eraseIdx p) xs[p] fs gs found piece zero last after
          goodS storedS newRow movedF holdF (forall₂_eraseIdx inSlots p) rin' sorted perm
          numbered held_ fin pieceIn zeroIn (by simpa [look, he, slot] using arrival)
          heldBound roomF rel.sizes.2.2 (place xs[p] fs rowS item holdF)
      have view : slot bytes r' (gs ++ [piece]) =
          (key k, IpSpec.accumulate m.now (some m.slots[p].2)
            (fragment bytes piece) (zero.map (IpRust.zero bytes))) := by
        have keyeq : key xs[p].key = key k := by rw [← kk, he]; rfl
        have lv : last.map (·.val) = IpSpec.FinalEnd m.slots[p].2.last (fragment bytes piece) := by
          simpa [look] using lastV
        rw [he] at lv ⊢
        cases zero <;> simp [slot, kr, first, last', zr, abandoned, IpSpec.accumulate,
          keyeq, List.map_append, lv]
      refine ⟨l', ch, f, ?_, kept_rel bytes s m rel k piece zero l' ch f v
        ⟨goodS', xs.eraseIdx p ++ [r'], storedS', goodF', ?_, rin''⟩ vv budget
        (by omega) fresh headers⟩
      · dsimp only [next]
        rw [move, bind_ok]
        exact add
      · rw [put, ← view]
        exact views

end Keep

end IpRust

#print axioms IpRust.keep_spec

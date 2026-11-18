import Http2EngineView

/-! # The content arena

Chains of chunks in the translated `octets::Arena` (engines/http2/src):
their lengths, joining two chains, a chain unchanged where its links are,
the octets content holds, and `Arena::clear`, which returns content's chain
to the front of the free chain and leaves every other chain as it was.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView

namespace Http2EngineArena

/-! ## Vectors and machine integers -/

theorem index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  have : v[i.val]? = some v.val[i.val] := by
    simp [List.getElem?_eq_getElem h]
  rw [this]

theorem index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize]
  have : v[i.val]? = some v.val[i.val] := by
    simp [List.getElem?_eq_getElem h]
  rw [this]
  simp

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_add (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b)
    (by simp only [UScalar.max_USize_eq]; exact h))
  exact ⟨c, hc, hv⟩

theorem usize_sub (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, hc, hv.1⟩

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits,
    U64.numBits]

/-! ## Chains -/

/-- The chunk after `c`. -/
def nxt (next : List Usize) (c : Nat) : Nat := ((next[c]?).map (·.val)).getD 0

/-- The chunk `k` links after `c`. -/
def after (next : List Usize) : Nat → Nat → Nat
  | 0, c => c
  | k + 1, c => after next k (nxt next c)

@[simp] theorem chain_zero (next : List Usize) (c : Nat) : chain next 0 c = [] := rfl

theorem chain_succ (next : List Usize) (k c : Nat) :
    chain next (k + 1) c = c :: chain next k (nxt next c) := rfl

@[simp] theorem chain_length (next : List Usize) (k c : Nat) : (chain next k c).length = k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp [chain_succ, ih]

theorem chain_add (next : List Usize) (k m c : Nat) :
    chain next (k + m) c = chain next k c ++ chain next m (after next k c) := by
  induction k generalizing c with
  | zero => simp [after]
  | succ k ih =>
    rw [Nat.add_right_comm, chain_succ, ih, chain_succ]
    rfl

/-- The chunk after a non-empty chain is the one its last chunk links to. -/
theorem after_last (next : List Usize) (k c l : Nat)
    (hl : (chain next (k + 1) c).getLast? = some l) : after next (k + 1) c = nxt next l := by
  induction k generalizing c with
  | zero =>
    simp [chain_succ] at hl
    subst hl
    rfl
  | succ k ih =>
    rw [chain_succ] at hl
    have : (c :: chain next (k + 1) (nxt next c)).getLast? =
        (chain next (k + 1) (nxt next c)).getLast? := by
      rw [List.getLast?_cons]
      cases e : (chain next (k + 1) (nxt next c)).getLast? with
      | none =>
        have := congrArg List.length (List.getLast?_eq_none_iff.mp e)
        simp at this
      | some v => rfl
    rw [this] at hl
    exact ih _ hl

/-- A chain is the same in two link tables that agree on its links. -/
theorem chain_congr (nx ny : List Usize) (k c : Nat)
    (h : ∀ d ∈ (chain nx k c).dropLast, nxt nx d = nxt ny d) : chain nx k c = chain ny k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      show c :: chain nx (k + 1) (nxt nx c) = c :: chain ny (k + 1) (nxt ny c)
      have hc : nxt nx c = nxt ny c := by
        apply h
        rw [chain_succ, chain_succ, List.dropLast_cons_of_ne_nil (by simp)]
        simp
      rw [← hc, ih]
      intro d hd
      apply h
      rw [chain_succ, List.dropLast_cons_of_ne_nil (by simp [chain_succ])]
      exact List.mem_cons_of_mem _ hd

theorem nxt_set (next : List Usize) (c d : Nat) (v : Usize) (hc : c < next.length) :
    nxt (next.set c v) d = if d = c then v.val else nxt next d := by
  unfold nxt
  by_cases h : d = c
  · subst h; simp [List.getElem?_set_self hc]
  · simp [h, List.getElem?_set_ne (Ne.symm h)]

/-- Changing one link leaves a chain that does not pass through it. -/
theorem chain_set (next : List Usize) (k c l : Nat) (v : Usize) (hl : l < next.length)
    (h : l ∉ (chain next k c).dropLast) : chain (next.set l v) k c = chain next k c := by
  apply (chain_congr _ _ _ _ _).symm
  intro d hd
  rw [nxt_set _ _ _ _ hl]
  have : d ≠ l := fun e => h (e ▸ hd)
  simp [this]

/-! ## Content -/

theorem chunksOf_zero (o : Held) (h : o.len.val = 0) : chunksOf o = 0 := by
  simp [chunksOf, h]

theorem chainOf_length (A : Chunks) (o : Held) : (chainOf A o).length = chunksOf o := by
  simp [chainOf]

/-- The chunks of the stored content and the free ones are distinct. -/
theorem partition_nodup (A : Chunks) (os : List Held) (h : ArenaHolds A os) :
    ((os.flatMap (chainOf A)) ++ freeChain A).Nodup :=
  h.partition.nodup_iff.mpr List.nodup_range

theorem partition_lt (A : Chunks) (os : List Held) (h : ArenaHolds A os) (c : Nat)
    (hc : c ∈ (os.flatMap (chainOf A)) ++ freeChain A) : c < A.next.val.length :=
  List.mem_range.mp (h.partition.mem_iff.mp hc)

/-- The arena relation does not depend on the order of the content. -/
theorem holds_perm (A : Chunks) (os os' : List Held) (h : ArenaHolds A os) (p : os.Perm os') :
    ArenaHolds A os' where
  bytes := h.bytes
  partition := ((List.Perm.flatMap_right _ p).append_right _).symm.trans h.partition
  shape := fun o ho => h.shape o (p.mem_iff.mpr ho)
  small := h.small

/-- Chunks inside the arena hold a whole chunk of octets each. -/
theorem chunks_length (A : Chunks) (os : List Held) (h : ArenaHolds A os) (cs : List Nat)
    (hin : ∀ c ∈ cs, c < A.next.val.length) :
    (cs.flatMap (fun c => (A.bytes.val.drop (c * chunk)).take chunk)).length =
      chunk * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hin c (by simp)
    have hrest := ih (fun d hd => hin d (List.mem_cons_of_mem _ hd))
    simp only [List.flatMap_cons, List.length_append, List.length_take, List.length_drop,
      List.length_cons, hrest, h.bytes]
    have : chunk ≤ chunk * A.next.val.length - c * chunk := by
      have : (c + 1) * chunk ≤ A.next.val.length * chunk := Nat.mul_le_mul_right _ hc
      simp only [chunk] at this ⊢
      rw [Nat.mul_comm 256 A.next.val.length]
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [Nat.min_eq_left this, Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- Content holds exactly its length in octets. -/
theorem octetsOf_length (A : Chunks) (os : List Held) (h : ArenaHolds A os) (o : Held)
    (ho : o ∈ os) : (octetsOf A o).length = o.len.val := by
  by_cases hz : o.len.val = 0
  · simp [octetsOf, hz]
  obtain ⟨hs, -⟩ := h.shape o ho (by omega)
  have hin : ∀ c ∈ chainOf A o, c < A.next.val.length := by
    intro c hc
    apply partition_lt A os h c
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, ho, hc⟩)
  have hflat := chunks_length A os h (chainOf A o) hin
  rw [chainOf_length] at hflat
  have hcover : o.start.val + o.len.val ≤ chunk * chunksOf o := by
    simp only [chunksOf, hz, ↓reduceIte, chunk]
    omega
  simp only [octetsOf, List.length_take, List.length_drop, hflat]
  omega

/-! ## Clearing content -/

theorem not_mem_dropLast (l : List Nat) (x : Nat) (hd : l.Nodup) (hl : l.getLast? = some x) :
    x ∉ l.dropLast := by
  have hne : l ≠ [] := by intro e; simp [e] at hl
  have hx : l.getLast hne = x := by
    rw [List.getLast?_eq_some_getLast hne] at hl; exact Option.some.inj hl
  have := List.dropLast_append_getLast hne
  rw [← this, hx] at hd
  intro hm
  exact (List.nodup_append.mp hd).2.2 x hm x (List.mem_singleton_self x) rfl

theorem chunk_eq : fictionet_engine_http2.octets.CHUNK = 256#usize := by
  unfold fictionet_engine_http2.octets.CHUNK; rfl

theorem chunks_spec (o : Held) (hb : o.start.val + o.len.val + chunk ≤ 2 ^ 32 - 1) :
    fictionet_engine_http2.octets.Octets.chunks o ⦃ c => c.val = chunksOf o ⦄ := by
  unfold fictionet_engine_http2.octets.Octets.chunks
  have := usize_max_ge
  rw [chunk_eq]
  split
  · rename_i h
    simp [chunksOf, h]
  · rename_i h
    have hz : o.len.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    simp only [chunk] at hb
    step*
    simp only [chunksOf, hz, ↓reduceIte, chunk]
    scalar_tac

/-- `Arena::clear`: the content's chunks join the front of the free chain
and the content is left empty; every other content keeps its chain. -/
theorem clear_spec (A : Chunks) (o : Held) (os : List Held) (h : ArenaHolds A (o :: os)) :
    ∃ A' o', fictionet_engine_http2.octets.Arena.clear A o = ok (A', o') ∧ o'.len.val = 0 ∧
      ArenaHolds A' os ∧ A'.bytes = A.bytes ∧ A'.next.val.length = A.next.val.length ∧
      (∀ o' ∈ os, chainOf A' o' = chainOf A o') := by
  have hnodup := partition_nodup A _ h
  have hlen := h.partition.length_eq
  simp only [List.flatMap_cons, List.length_append, List.length_range, chainOf_length] at hlen
  by_cases hz : o.len.val = 0
  · have hz' : o.len = 0#usize := UScalar.eq_of_val_eq (by simpa using hz)
    refine ⟨A, o, by simp [fictionet_engine_http2.octets.Arena.clear, hz'], hz, ?_, rfl, rfl,
      fun _ _ => rfl⟩
    refine ⟨h.bytes, ?_, fun o' ho' => h.shape o' (List.mem_cons_of_mem _ ho'), h.small⟩
    have := h.partition
    simp only [List.flatMap_cons, chainOf, chunksOf, hz, ↓reduceIte, chain_zero,
      List.nil_append] at this
    exact this
  obtain ⟨hs, hlast⟩ := h.shape o (by simp) (by omega)
  have hin : ∀ c ∈ chainOf A o, c < A.next.val.length := fun c hc =>
    partition_lt A _ h c (List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, by simp, hc⟩))
  have hlastlt : o.last.val < A.next.val.length :=
    hin _ (List.mem_of_getLast? hlast)
  have hfree : (freeChain A).length = A.free.val := by simp [freeChain]
  have hk : chunksOf o + A.free.val ≤ A.next.val.length := by omega
  have hcover : o.start.val + o.len.val + chunk ≤ 2 ^ 32 - 1 := by
    have : (o.start.val + o.len.val + chunk - 1) / chunk ≤ 2 ^ 23 := by
      have := h.small
      simp only [chunksOf, hz, ↓reduceIte] at hk
      omega
    simp only [chunk] at this ⊢
    omega
  obtain ⟨ck, hck, hckv⟩ := ok_of_spec (chunks_spec o hcover)
  obtain ⟨i1, hi1, hi1v⟩ := usize_add A.free ck (by
    have := usize_max_ge; have := h.small; omega)
  -- The chain of `o` is nonempty: some `k + 1` chunks.
  obtain ⟨k, hkk⟩ : ∃ k, chunksOf o = k + 1 := ⟨chunksOf o - 1, by
    simp only [chunksOf, hz, ↓reduceIte, chunk]; omega⟩
  let next' := A.next.val.set o.last.val A.free_head
  have hdisj : ∀ c ∈ chainOf A o, c ∉ os.flatMap (chainOf A) ∧ c ∉ freeChain A := by
    intro c hc
    simp only [List.flatMap_cons, List.append_assoc] at hnodup
    have hn := List.nodup_append.mp hnodup
    refine ⟨fun hm => hn.2.2 c hc c (List.mem_append_left _ hm) rfl,
      fun hm => hn.2.2 c hc c (List.mem_append_right _ hm) rfl⟩
  have hlastIn : o.last.val ∈ chainOf A o := List.mem_of_getLast? hlast
  have hother : ∀ o' ∈ os, chain next' (chunksOf o') o'.first.val = chainOf A o' := by
    intro o' ho'
    apply chain_set _ _ _ _ _ hlastlt
    intro hm
    exact (hdisj _ hlastIn).1 (List.mem_flatMap.mpr ⟨o', ho', List.dropLast_subset _ hm⟩)
  have hown : chain next' (chunksOf o) o.first.val = chainOf A o := by
    apply chain_set _ _ _ _ _ hlastlt
    have hd : (chainOf A o).Nodup := by
      simp only [List.flatMap_cons, List.append_assoc] at hnodup
      exact (List.nodup_append.mp hnodup).1
    exact not_mem_dropLast _ _ hd hlast
  have hfreeSame : chain next' A.free.val A.free_head.val = freeChain A := by
    apply chain_set _ _ _ _ _ hlastlt
    intro hm
    exact (hdisj _ hlastIn).2 (List.dropLast_subset _ hm)
  have hafter : after next' (chunksOf o) o.first.val = A.free_head.val := by
    have hl' : (chain next' (k + 1) o.first.val).getLast? = some o.last.val := by
      rw [← hkk, hown]; exact hlast
    rw [hkk, after_last _ _ _ _ hl', nxt_set _ _ _ _ hlastlt]
    simp
  have hnewFree : chain next' (A.free.val + chunksOf o) o.first.val =
      chainOf A o ++ freeChain A := by
    rw [Nat.add_comm, chain_add, hown, hafter, hfreeSame]
  have hz' : ¬ (o.len = 0#usize) := fun e => hz (by rw [e]; rfl)
  let A' : Chunks := ⟨A.bytes, alloc.vec.Vec.set A.next o.last A.free_head, o.first, i1⟩
  have hset : A'.next.val = next' := by simp [A', alloc.vec.Vec.set_val_eq, next']
  have hchainA' : ∀ o' : Held, chainOf A' o' = chain next' (chunksOf o') o'.first.val := by
    intro o'; simp only [chainOf, hset]
  have hsame : ∀ o' ∈ os, chainOf A' o' = chainOf A o' := fun o' ho' => by
    rw [hchainA', hother o' ho']
  have hlenA' : A'.next.val.length = A.next.val.length := by simp [hset, next']
  refine ⟨A', ⟨fictionet_engine_http2.octets.NONE, fictionet_engine_http2.octets.NONE, 0#usize,
    0#usize⟩, ?_, rfl, ?_, rfl, hlenA', hsame⟩
  · simp [fictionet_engine_http2.octets.Arena.clear, hz', index_mut_ok _ _ hlastlt, hck, hi1,
      fictionet_engine_http2.octets.Octets.empty, A']
  · have hfreeA' : freeChain A' = chainOf A o ++ freeChain A := by
      simp only [freeChain, hset]
      have : A'.free.val = A.free.val + chunksOf o := by simp [A', hi1v, hckv]
      rw [this, hnewFree]; rfl
    have hflat : os.flatMap (chainOf A') = os.flatMap (chainOf A) := by
      simp only [List.flatMap]
      congr 1
      exact List.map_congr_left hsame
    refine ⟨by simp [A', h.bytes], ?_, fun o' ho' hp => ?_, by rw [hlenA']; exact h.small⟩
    · rw [hfreeA', hflat, hlenA']
      have hp := h.partition
      simp only [List.flatMap_cons] at hp
      refine List.Perm.trans ?_ hp
      rw [← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    · rw [hsame o' ho']
      exact h.shape o' (List.mem_cons_of_mem _ ho') hp

end Http2EngineArena

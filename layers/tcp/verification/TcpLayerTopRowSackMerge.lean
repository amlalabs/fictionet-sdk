import TcpLayerTopInv
import TcpProtoSpec.SendStream

/-! # Lemmas for the SACK history clause: merged intervals, counting, offsets

Pure facts the SACK history clause of `RowSackCong` and its `IsLost` reading
(RFC 6675 section 4, `sackIsLost`) rest on.

* `mergeSackIntervals_cover`: the merged intervals cover exactly the points
  the given intervals cover (`insertSackInterval` joins overlapping or
  adjacent intervals only).
* `three_le_length_of_mem`: three pairwise different members make a list of
  length at least three.
* `nodup_cover_length_le`: a list of distinct points, each in one of the
  intervals, is no longer than the sum of the interval widths.
* `points_nodup` / `points_length`: the octets of runs in order are distinct
  and as many as the run widths add up to.
* `pairwise_trichotomy`, `apart_end_not_sacked`: on a board in order the end
  of a run lies in no run.
* `seqOff` algebra: offsets from a base in sequence space (`seqOff U v`, the
  distance from `UInt32.ofNat U` up to `v`), against `lt32` / `le32` and a
  moved base.
* `sackAgreed_append`, `sackAgreed_of_mem_history`: SACK agreement stays once
  reached, and a block in the SACK history implies it.
-/

open TcpProtoSpec
open TcpProtoSpec.SackRecovery (Board Apart)

set_option autoImplicit false

namespace TcpLayerTopRowSackMerge

/-! ## Interval cover -/

/-- Some interval of `l` holds the point `p`. -/
def ivCover (l : List (Nat × Nat)) (p : Nat) : Prop :=
  ∃ q ∈ l, q.1 ≤ p ∧ p < q.2

theorem ivCover_nil (p : Nat) : ¬ ivCover [] p := by
  rintro ⟨q, hq, -⟩
  cases hq

theorem ivCover_cons {a : Nat × Nat} {l : List (Nat × Nat)} {p : Nat} :
    ivCover (a :: l) p ↔ (a.1 ≤ p ∧ p < a.2) ∨ ivCover l p := by
  constructor
  · rintro ⟨q, hq, h⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, h⟩
  · rintro (h | ⟨q, hq, h⟩)
    · exact ⟨a, List.mem_cons_self, h⟩
    · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- Joining two intervals that overlap or touch covers exactly their points. -/
theorem join_cover (a b c d p : Nat) (h1 : ¬ b < c) (h2 : ¬ d < a) :
    (min a c ≤ p ∧ p < max b d) ↔ (a ≤ p ∧ p < b) ∨ (c ≤ p ∧ p < d) := by
  rw [Nat.min_def, Nat.max_def]
  split <;> split <;> omega

theorem insertSackInterval_cover (p : Nat) :
    ∀ (l : List (Nat × Nat)) (iv : Nat × Nat),
      ivCover (insertSackInterval iv l) p ↔ (iv.1 ≤ p ∧ p < iv.2) ∨ ivCover l p
  | [], iv => by
    rw [show insertSackInterval iv [] = [iv] from rfl, ivCover_cons]
    exact or_congr_right ⟨fun h => absurd h (ivCover_nil p), fun h => absurd h (ivCover_nil p)⟩
  | h :: t, iv => by
    rw [insertSackInterval]
    split
    · rw [ivCover_cons]
    · split
      · rw [ivCover_cons, ivCover_cons, insertSackInterval_cover p t iv]
        exact or_left_comm
      · rename_i hlt1 hlt2
        rw [insertSackInterval_cover p t, ivCover_cons]
        have key := join_cover iv.1 iv.2 h.1 h.2 p hlt1 hlt2
        dsimp only
        rw [key, or_assoc]

theorem foldl_insert_cover (p : Nat) :
    ∀ (ivs acc : List (Nat × Nat)),
      ivCover (ivs.foldl (fun acc iv => insertSackInterval iv acc) acc) p ↔
        ivCover acc p ∨ ivCover ivs p
  | [], acc => by
    rw [List.foldl_nil]
    exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' (ivCover_nil p))⟩
  | iv :: ivs, acc => by
    rw [List.foldl_cons, foldl_insert_cover p ivs]
    show ivCover (insertSackInterval iv acc) p ∨ ivCover ivs p ↔ _
    rw [insertSackInterval_cover p acc iv, ivCover_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

/-- The merged intervals cover exactly the points the given ones cover. -/
theorem mergeSackIntervals_cover (ivs : List (Nat × Nat)) (p : Nat) :
    ivCover (mergeSackIntervals ivs) p ↔ ivCover ivs p := by
  unfold mergeSackIntervals
  rw [foldl_insert_cover p ivs []]
  exact ⟨fun h => h.elim (fun h' => absurd h' (ivCover_nil p)) id, Or.inr⟩

/-! ## Counting -/

/-- Three pairwise different members: length at least three. -/
theorem three_le_length_of_mem {α : Type} {l : List α} {a b c : α}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ l.length := by
  have hnd : [a, b, c].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
      ⟨fun h => by cases h, List.nodup_nil⟩⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact hab h
      rcases List.mem_cons.mp h with h | h
      · exact hac h
      · cases h
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact hbc h
      · cases h
  have hsub : [a, b, c] ⊆ l := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc
    · cases hx
  have := hnd.length_le_of_subset hsub
  simpa using this

/-- Distinct points, each in one of the intervals of `L`, are no more than the
sum of the widths of `L`. -/
theorem nodup_cover_length_le :
    ∀ (L : List (Nat × Nat)) (P : List Nat), P.Nodup → (∀ p ∈ P, ivCover L p) →
      P.length ≤ (L.map fun iv => iv.2 - iv.1).sum
  | [], P, _, cov => by
    cases P with
    | nil => simp
    | cons p P => exact absurd (cov p List.mem_cons_self) (ivCover_nil p)
  | iv :: L, P, nd, cov => by
    have h1 : P.countP (fun p => decide (iv.1 ≤ p ∧ p < iv.2)) ≤ iv.2 - iv.1 := by
      rw [List.countP_eq_length_filter]
      have hsub : P.filter (fun p => decide (iv.1 ≤ p ∧ p < iv.2)) ⊆
          List.range' iv.1 (iv.2 - iv.1) := by
        intro x hx
        have hx2 := of_decide_eq_true (List.mem_filter.mp hx).2
        exact List.mem_range'_1.mpr ⟨hx2.1, by omega⟩
      have hlen := (List.Nodup.sublist List.filter_sublist nd).length_le_of_subset hsub
      simpa using hlen
    have h2 : P.countP (fun p => ¬ decide (iv.1 ≤ p ∧ p < iv.2)) ≤
        (L.map fun iv => iv.2 - iv.1).sum := by
      rw [List.countP_eq_length_filter]
      refine nodup_cover_length_le L _ (List.Nodup.sublist List.filter_sublist nd) ?_
      intro p hp
      obtain ⟨hpP, hn⟩ := List.mem_filter.mp hp
      rcases ivCover_cons.mp (cov p hpP) with h | h
      · exfalso
        simp [h.1, h.2] at hn
      · exact h
    rw [List.length_eq_countP_add_countP (fun p => decide (iv.1 ≤ p ∧ p < iv.2)),
      List.map_cons, List.sum_cons]
    omega

/-- The octets of a list of runs. -/
def points (D : List (Nat × Nat)) : List Nat :=
  D.flatMap fun r => List.range' r.1 (r.2 - r.1)

theorem mem_points {D : List (Nat × Nat)} {x : Nat} :
    x ∈ points D ↔ ∃ r ∈ D, r.1 ≤ x ∧ x < r.2 := by
  unfold points
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hx⟩
    rw [List.mem_range'_1] at hx
    exact ⟨r, hr, hx.1, by omega⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r, hr, List.mem_range'_1.mpr ⟨h1, by omega⟩⟩

theorem points_length (D : List (Nat × Nat)) :
    (points D).length = (D.map fun r => r.2 - r.1).sum := by
  unfold points
  induction D with
  | nil => rfl
  | cons r D ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_range', List.map_cons,
      List.sum_cons]

/-- The octets of runs in order (each ending at or before the next starts)
are distinct. -/
theorem points_nodup :
    ∀ (D : List (Nat × Nat)), D.Pairwise (fun r q => r.2 ≤ q.1) → (points D).Nodup
  | [], _ => List.nodup_nil
  | r :: D, hp => by
    rw [List.pairwise_cons] at hp
    unfold points
    rw [List.flatMap_cons]
    show List.Pairwise (· ≠ ·) _
    rw [List.pairwise_append]
    refine ⟨List.nodup_range', points_nodup D hp.2, ?_⟩
    intro a ha b hb
    rw [List.mem_range'_1] at ha
    obtain ⟨q, hq, hbq⟩ := mem_points.mp hb
    have := hp.1 q hq
    omega

/-! ## Boards in order -/

/-- Two members of a pairwise list are equal or related one way or the other. -/
theorem pairwise_trichotomy {α : Type} {R : α → α → Prop} (l : List α) (hp : l.Pairwise R)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b ∨ R b a := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hp.1 _ hb'))
    · exact Or.inr (Or.inr (hp.1 _ ha'))
    · exact ih hp.2 ha' hb'

/-- On a board in order, the end of a run lies in no run. -/
theorem apart_end_not_sacked {b : Board} (hap : Apart b) {r : Nat × Nat} (hr : r ∈ b) :
    ¬ ∃ s ∈ b, s.1 ≤ r.2 ∧ r.2 < s.2 := by
  obtain ⟨hw, hpw⟩ := (TcpLayerScoreboard.apart_iff b).1 hap
  rintro ⟨s, hs, h1, h2⟩
  have hwr := hw r hr
  rcases pairwise_trichotomy b hpw hr hs with rfl | h | h
  · omega
  · omega
  · have := hw s hs
    omega

/-! ## Offsets in sequence space -/

/-- The distance in sequence space from `UInt32.ofNat U` up to `v`. -/
abbrev seqOff (U : Nat) (v : UInt32) : Nat := (v - UInt32.ofNat U).toNat

theorem seqOff_lt (U : Nat) (v : UInt32) : seqOff U v < 4294967296 := by
  unfold seqOff
  exact (v - UInt32.ofNat U).toBitVec.isLt

/-- The offset as the residue it is. -/
theorem seqOff_eq (U : Nat) (v : UInt32) :
    seqOff U v = (4294967296 - U % 4294967296 + v.toNat) % 4294967296 := by
  unfold seqOff
  rw [UInt32.toNat_sub, TcpLayerArrive.ofNat32]
  simp only [Nat.reducePow]

/-- The offset of `UInt32.ofNat M` from `U ≤ M` is `M - U` within a cycle. -/
theorem seqOff_ofNat {U M : Nat} (h : U ≤ M) (hd : M - U < 4294967296) :
    seqOff U (UInt32.ofNat M) = M - U := by
  rw [seqOff_eq, TcpLayerArrive.ofNat32]
  omega

/-- Moving the base forward, to a point not past `U + seqOff U v`. -/
theorem seqOff_rebase {U U' : Nat} (v : UInt32) (h1 : U ≤ U') (h2 : U' ≤ U + seqOff U v) :
    seqOff U' v = U + seqOff U v - U' := by
  have hv : v.toNat < 4294967296 := v.toBitVec.isLt
  rw [seqOff_eq U' v]
  rw [seqOff_eq U v] at h2 ⊢
  omega

/-- `lt32` from the base: the offset is in the forward half. -/
theorem lt32_base_iff (U : Nat) (v : UInt32) :
    lt32 (UInt32.ofNat U) v = true ↔ 0 < seqOff U v ∧ seqOff U v < 2147483648 :=
  TcpProtoSpec.SendStream.lt32_iff _ _

/-- `lt32` between two points in the forward half of one base: their offsets. -/
theorem lt32_seqOff_iff (U : Nat) (a b : UInt32) (ha : seqOff U a < 2147483648)
    (hb : seqOff U b < 2147483648) : lt32 a b = true ↔ seqOff U a < seqOff U b := by
  rw [TcpProtoSpec.SendStream.lt32_iff]
  have hA : a.toNat < 4294967296 := a.toBitVec.isLt
  have hB : b.toNat < 4294967296 := b.toBitVec.isLt
  rw [seqOff_eq] at ha hb ⊢
  rw [seqOff_eq]
  rw [UInt32.toNat_sub]
  simp only [Nat.reducePow]
  omega

/-- `le32` between two points in the forward half of one base: their offsets. -/
theorem le32_seqOff_iff (U : Nat) (a b : UInt32) (ha : seqOff U a < 2147483648)
    (hb : seqOff U b < 2147483648) : le32 a b = true ↔ seqOff U a ≤ seqOff U b := by
  rw [TcpProtoSpec.SendStream.le32_iff]
  have hA : a.toNat < 4294967296 := a.toBitVec.isLt
  have hB : b.toNat < 4294967296 := b.toBitVec.isLt
  rw [seqOff_eq] at ha hb ⊢
  rw [seqOff_eq]
  rw [UInt32.toNat_sub]
  simp only [Nat.reducePow]
  omega

/-- The block test of `sackIsLost` at base `U` and SND.NXT `M`, for a block
whose right edge lies in `(U, M]`: left in `(U, right)`. -/
theorem sackLost_filter_iff {U M : Nat} (hUM : U ≤ M) (hspan : M - U < 2147483648)
    (blk : SackBlock) (hr : 0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U) :
    (lt32 (UInt32.ofNat U) blk.left && lt32 blk.left blk.right &&
        le32 blk.right (UInt32.ofNat M)) = true ↔
      0 < seqOff U blk.left ∧ seqOff U blk.left < seqOff U blk.right := by
  have hM : seqOff U (UInt32.ofNat M) = M - U := seqOff_ofNat hUM (by omega)
  have hrlt : seqOff U blk.right < 2147483648 := by omega
  have hle : le32 blk.right (UInt32.ofNat M) = true :=
    (le32_seqOff_iff U _ _ hrlt (by omega)).mpr (by omega)
  rw [Bool.and_eq_true, Bool.and_eq_true, lt32_base_iff]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, -⟩
    exact ⟨h0, (lt32_seqOff_iff U _ _ h1 hrlt).mp h2⟩
  · rintro ⟨h0, h1⟩
    have hl : seqOff U blk.left < 2147483648 := by omega
    exact ⟨⟨⟨h0, hl⟩, (lt32_seqOff_iff U _ _ hl hrlt).mpr h1⟩, hle⟩

/-! ## SACK agreement -/

theorem ourSyns_append (p q : List Event) : ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
  unfold ourSyns txs
  rw [List.filterMap_append, List.map_append, List.filter_append]

/-- Once both SYNs permit SACK, they still do on every longer log. -/
theorem sackAgreed_append {p : List Event} (h : sackAgreed p = true) (q : List Event) :
    sackAgreed (p ++ q) = true := by
  unfold sackAgreed at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [ourSyns_append, List.any_append, h1, Bool.true_or]
  · cases hps : peerSyn p with
    | none => rw [hps] at h2; simp at h2
    | some ps =>
      rw [TcpProtoSpec.Handshake.peerSyn_append hps q]
      rw [hps] at h2
      exact h2

/-- A block in the SACK history: SACK is agreed on the log before the entry
that added it, so on the whole log. -/
theorem sackAgreed_of_mem_history {Message : Type} (a : Agreed) :
    ∀ (tr : List (Entry Message)) (blk : SackBlock), blk ∈ sackedBlocksSinceRto a tr →
      sackAgreed (proj tr) = true := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil =>
    intro blk hb
    simp [sackedBlocksSinceRto, prefixes, prefixesAux] at hb
  | append_singleton tr e ih =>
    intro blk hb
    rw [sackedBlocksSinceRto_snoc] at hb
    rw [TcpProtoSpec.SendStream.proj_append]
    have old : blk ∈ sackedBlocksSinceRto a tr → sackAgreed (proj tr ++ proj [e]) = true :=
      fun h => sackAgreed_append (ih blk h) _
    unfold sackHistStep at hb
    cases e with
    | timerExpired t => simp at hb
    | received r m =>
      dsimp only at hb
      split at hb
      · have hb' := (List.mem_filter.mp hb).1
        rcases List.mem_append.mp hb' with h | h
        · exact old h
        · split at h
          · rename_i hag
            exact sackAgreed_append hag _
          · cases h
      · exact old hb
    | _ => exact old hb

end TcpLayerTopRowSackMerge

#print axioms TcpLayerTopRowSackMerge.mergeSackIntervals_cover
#print axioms TcpLayerTopRowSackMerge.three_le_length_of_mem
#print axioms TcpLayerTopRowSackMerge.nodup_cover_length_le
#print axioms TcpLayerTopRowSackMerge.points_nodup
#print axioms TcpLayerTopRowSackMerge.apart_end_not_sacked
#print axioms TcpLayerTopRowSackMerge.seqOff_rebase
#print axioms TcpLayerTopRowSackMerge.sackLost_filter_iff
#print axioms TcpLayerTopRowSackMerge.sackAgreed_of_mem_history

import TcpLayerTopInv
import TcpProtoSpec.SendStream
import TcpProtoSpec.ZeroWindow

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpProtoSpec.SackRecovery (Board Apart)

set_option autoImplicit false

namespace TcpLayerTopRowSackMerge

/-! ## Interval cover -/

/-- Some interval of `l` holds the point `p`. -/
abbrev ivCover (l : List (Nat × Nat)) (p : Nat) : Prop :=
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

/-- On a board in order, two runs holding one octet are the same run. -/
theorem apart_same_run {b : Board} (hap : Apart b) {r s : Nat × Nat} (hr : r ∈ b) (hs : s ∈ b)
    {p : Nat} (h1 : r.1 ≤ p ∧ p < r.2) (h2 : s.1 ≤ p ∧ p < s.2) : r = s := by
  obtain ⟨-, hpw⟩ := (TcpLayerScoreboard.apart_iff b).1 hap
  rcases pairwise_trichotomy b hpw hr hs with h | h | h
  · exact h
  · omega
  · omega

/-- On a board in order, an interval all of whose octets are on the board lies
in one run (the end of a run is on no run). -/
theorem one_run_of_cover {b : Board} (hap : Apart b) {a c : Nat} (hac : a < c)
    (hcov : ∀ p, a ≤ p → p < c → ∃ r ∈ b, r.1 ≤ p ∧ p < r.2) :
    ∃ r ∈ b, r.1 ≤ a ∧ c ≤ r.2 := by
  obtain ⟨r, hr, h1, h2⟩ := hcov a (Nat.le_refl _) hac
  refine ⟨r, hr, h1, ?_⟩
  by_contra hlt
  have hend := hcov r.2 (by omega) (by omega)
  exact apart_end_not_sacked hap hr hend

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

/-- Without SACK agreed on the log the history is empty. -/
theorem sackedBlocks_nil_of_not_agreed {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (h : sackAgreed (proj tr) = false) : sackedBlocksSinceRto a tr = [] := by
  cases hH : sackedBlocksSinceRto a tr with
  | nil => rfl
  | cons blk t =>
    have ha := sackAgreed_of_mem_history a tr blk (by rw [hH]; exact List.mem_cons_self)
    rw [h] at ha
    cases ha

/-- A log of one arrival has sent no SYN, so SACK is not agreed on it. -/
theorem sackAgreed_received (rx : Rx) : sackAgreed [Event.received rx] = false := rfl

/-! ## The history across an arrival -/

/-- A block ending in `(U, M]` does not end past `M`. -/
theorem lt32_ofNat_false_of_off_le {U M : Nat} (v : UInt32) (hUM : U ≤ M)
    (hspan : M - U < 2147483648) (h : seqOff U v ≤ M - U) :
    lt32 (UInt32.ofNat M) v = false := by
  cases hl : lt32 (UInt32.ofNat M) v
  · rfl
  · exfalso
    obtain ⟨h0, h1⟩ := (lt32_base_iff M v).mp hl
    have hv : v.toNat < 4294967296 := v.toBitVec.isLt
    rw [seqOff_eq] at h0 h1 h
    omega

/-- `v ≤ M` in sequence space: `M < v` is false. -/
theorem lt32_ofNat_false_of_le32 {M : Nat} (v : UInt32) (h : le32 v (UInt32.ofNat M) = true) :
    lt32 (UInt32.ofNat M) v = false := by
  cases hl : lt32 (UInt32.ofNat M) v
  · rfl
  · exfalso
    rw [TcpProtoSpec.SendStream.lt32_iff] at hl
    rw [TcpProtoSpec.SendStream.le32_iff] at h
    have hv : v.toNat < 4294967296 := v.toBitVec.isLt
    have hm : (UInt32.ofNat M).toNat < 4294967296 := (UInt32.ofNat M).toBitVec.isLt
    rw [UInt32.toNat_sub] at hl h
    simp only [Nat.reducePow] at hl h
    omega

/-- An arrival that is not a processed ACK leaves SND.UNA. -/
theorem sndState_una_snoc_rx_of_not (a : Agreed) (p : List Event) (x : Rx)
    (hp : ¬ (x.d.action == .process && x.seg.header.flags.ack) = true) :
    (sndState a (p ++ [.received x])).una = (sndState a p).una := by
  rw [TcpProtoSpec.ZeroWindow.sndState_append]
  unfold sndStep
  dsimp only
  have hc : ¬ ((x.d.action == .process && x.seg.header.flags.ack &&
      (sndState a p).iss.isSome) = true) := by
    intro h
    apply hp
    simp only [Bool.and_eq_true] at h ⊢
    exact h.1
  rw [if_neg hc]
  split <;> rfl

/-- An arrival leaves SND.NXT. -/
theorem sndState_nxt_snoc_rx (a : Agreed) (p : List Event) (x : Rx) :
    (sndState a (p ++ [.received x])).nxt = (sndState a p).nxt := by
  rw [TcpProtoSpec.ZeroWindow.sndState_append]
  unfold sndStep
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- **An ACK to SND.MAX empties the history.** Every block of the history
before it ends in `(U, M]`, every block it adds ends at or before SND.NXT =
`M`, and the ACK brings SND.UNA from `U` to `M`: no block ends past the new
SND.UNA (RFC 6675 section 4: the cumulative ACK covers them). -/
theorem sackedBlocks_ack_to_max {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) {U M : Nat} (hUM : U < M) (hspan : M - U < 2147483648)
    (hold : ∀ blk ∈ sackedBlocksSinceRto a tr, seqOff U blk.right ≤ M - U)
    (hu : (sndState a (proj tr)).una = UInt32.ofNat U)
    (hu' : (sndState a (proj tr ++ [.received x])).una = UInt32.ofNat M)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M) :
    sackedBlocksSinceRto a (tr ++ [.received x m]) = [] := by
  rw [sackedBlocksSinceRto_snoc]
  unfold sackHistStep
  dsimp only
  by_cases hp : (x.d.action == .process && x.seg.header.flags.ack) = true
  · rw [if_pos hp]
    apply List.filter_eq_nil_iff.mpr
    intro b hb
    rw [hu']
    rcases List.mem_append.mp hb with hb | hb
    · rw [lt32_ofNat_false_of_off_le b.right (Nat.le_of_lt hUM) hspan (hold b hb)]
      exact Bool.false_ne_true
    · split at hb
      · have hv := (List.mem_filter.mp hb).2
        simp only [Bool.and_eq_true] at hv
        rw [hnxt] at hv
        rw [lt32_ofNat_false_of_le32 b.right hv.2]
        exact Bool.false_ne_true
      · cases hb
  · exfalso
    have hsame := sndState_una_snoc_rx_of_not a (proj tr) x hp
    rw [hu', hu] at hsame
    have h2 := congrArg UInt32.toNat hsame
    rw [TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at h2
    omega

/-! ## `IsLost` from the native edge against the SACK history

The native loss edge (`lost_edge_suffix`) above SND.UNA names a suffix of
the board whose runs all start above SND.UNA, with three runs starting at or
past the dropped marker, or more than two segments of octets. Read against a
SACK history in which

* every block ends in `(SND.UNA, SND.MAX]` (`hright`),
* every octet of a run starting above SND.UNA lies in a block whose left edge
  is at or past the run's start (`habove`), and
* every block starting above SND.UNA is held on the board octet by octet, or
  ends at or below the dropped marker (`hhist`),

the spec's `IsLost (SND.UNA)` holds (RFC 6675 section 4): the three runs'
starts lie in three different merged intervals (the octet after each run is
in no block), and the suffix's octets are among the merged intervals' octets. -/

theorem lost_of_history {U M Dr mss : Nat} {b : Board} {H : List SackBlock}
    (hUM : U ≤ M) (hspan : M - U < 2147483648) (hap : Apart b)
    (hright : ∀ blk ∈ H, 0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U)
    (habove : ∀ r ∈ b, U < r.1 → ∀ p, r.1 ≤ p → p < r.2 →
      ∃ blk ∈ H, r.1 ≤ U + seqOff U blk.left ∧ U + seqOff U blk.left ≤ p ∧
        p < U + seqOff U blk.right)
    (hhist : ∀ blk ∈ H, 0 < seqOff U blk.left → seqOff U blk.left < seqOff U blk.right →
      (∀ p, U + seqOff U blk.left ≤ p → p < U + seqOff U blk.right →
        ∃ r ∈ b, r.1 ≤ p ∧ p < r.2) ∨ U + seqOff U blk.right ≤ Dr)
    (hmss : 0 < mss) {k : Nat} (hk : k < b.length) (hUk : U < (b[k]'hk).1)
    (hev : 3 ≤ ((b.drop k).filter (fun r => decide (Dr ≤ r.1))).length ∨
      2 * mss < ((b.drop k).map fun r => r.2 - r.1).sum)
    (blocks : List (Nat × Nat))
    (hblocks : blocks = H.filterMap fun blk =>
      if lt32 (UInt32.ofNat U) blk.left && lt32 blk.left blk.right &&
          le32 blk.right (UInt32.ofNat M) then
        some ((blk.left - UInt32.ofNat U).toNat, (blk.right - UInt32.ofNat U).toNat)
      else none) :
    (decide (3 ≤ (mergeSackIntervals blocks).length) ||
      (decide (0 < mss) &&
        decide (2 * mss < ((mergeSackIntervals blocks).map fun iv => iv.2 - iv.1).sum))) =
      true := by
  obtain ⟨hw, hpw⟩ := (TcpLayerScoreboard.apart_iff b).1 hap
  -- every interval of `blocks` is a block of the history above SND.UNA
  have hiv : ∀ iv ∈ blocks, ∃ blk ∈ H, 0 < seqOff U blk.left ∧
      seqOff U blk.left < seqOff U blk.right ∧ iv = (seqOff U blk.left, seqOff U blk.right) := by
    intro iv hiv
    rw [hblocks] at hiv
    obtain ⟨blk, hblk, hsome0⟩ := List.mem_filterMap.mp hiv
    have hsome : (if lt32 (UInt32.ofNat U) blk.left && lt32 blk.left blk.right &&
          le32 blk.right (UInt32.ofNat M) then
        some ((blk.left - UInt32.ofNat U).toNat, (blk.right - UInt32.ofNat U).toNat)
      else none) = some iv := hsome0
    split at hsome
    · rename_i hf
      obtain ⟨h0, h1⟩ := (sackLost_filter_iff hUM hspan blk (hright blk hblk)).mp hf
      exact ⟨blk, hblk, h0, h1, (Option.some.inj hsome).symm⟩
    · cases hsome
  have hmk : ∀ blk ∈ H, 0 < seqOff U blk.left → seqOff U blk.left < seqOff U blk.right →
      (seqOff U blk.left, seqOff U blk.right) ∈ blocks := by
    intro blk hblk h0 h1
    rw [hblocks]
    refine List.mem_filterMap.mpr ⟨blk, hblk, ?_⟩
    have hf := (sackLost_filter_iff hUM hspan blk (hright blk hblk)).mpr ⟨h0, h1⟩
    show (if lt32 (UInt32.ofNat U) blk.left && lt32 blk.left blk.right &&
          le32 blk.right (UInt32.ofNat M) then
        some ((blk.left - UInt32.ofNat U).toNat, (blk.right - UInt32.ofNat U).toNat)
      else none) = some (seqOff U blk.left, seqOff U blk.right)
    exact if_pos hf
  -- an octet of a run above SND.UNA is in a merged interval
  have cov : ∀ r ∈ b, U < r.1 → ∀ x, r.1 ≤ x → x < r.2 →
      ivCover (mergeSackIntervals blocks) (x - U) := by
    intro r hr hU x h1 h2
    obtain ⟨blk, hblk, l1, l2, l3⟩ := habove r hr hU x h1 h2
    refine (mergeSackIntervals_cover blocks (x - U)).mpr
      ⟨_, hmk blk hblk (by omega) (by omega), ?_, ?_⟩
    · show seqOff U blk.left ≤ x - U
      omega
    · show x - U < seqOff U blk.right
      omega
  -- an octet above SND.UNA and the dropped marker, on no run, is in no merged interval
  have gap : ∀ x, U < x → Dr ≤ x → ¬ (∃ s ∈ b, s.1 ≤ x ∧ x < s.2) →
      ¬ ivCover (mergeSackIntervals blocks) (x - U) := by
    intro x hx hd hns hc
    obtain ⟨iv, hivm, i1, i2⟩ := (mergeSackIntervals_cover blocks (x - U)).mp hc
    obtain ⟨blk, hblk, h0, h1, rfl⟩ := hiv iv hivm
    dsimp only at i1 i2
    rcases hhist blk hblk h0 h1 with hon | hdr
    · exact hns (hon x (by omega) (by omega))
    · omega
  -- the suffix the edge names: every run of it starts above SND.UNA
  have hdrop : b.drop k = b[k] :: b.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hDpw : (b.drop k).Pairwise (fun r q => r.2 < q.1) := hpw.sublist (List.drop_sublist k b)
  have hDsub : ∀ r ∈ b.drop k, r ∈ b := fun r hr => (List.drop_sublist k b).subset hr
  have hDabove : ∀ r ∈ b.drop k, U < r.1 := by
    intro r hr
    have hDpw' := hDpw
    rw [hdrop] at hr hDpw'
    rcases List.mem_cons.mp hr with h | hr'
    · rw [h]; exact hUk
    · have h1 := (List.pairwise_cons.mp hDpw').1 r hr'
      have h2 := hw b[k] (List.getElem_mem hk)
      omega
  rw [Bool.or_eq_true]
  rcases hev with hruns | hbytes
  · -- three runs at or past the dropped marker: three merged intervals
    left
    obtain ⟨K, hK⟩ : ∃ K, K = (b.drop k).filter (fun r => decide (Dr ≤ r.1)) := ⟨_, rfl⟩
    rw [← hK] at hruns
    have hKsub : K.Sublist (b.drop k) := by rw [hK]; exact List.filter_sublist
    have hKpw : K.Pairwise (fun r q => r.2 < q.1) := hDpw.sublist hKsub
    have hKmem : ∀ r ∈ K, r ∈ b ∧ U < r.1 ∧ Dr ≤ r.1 ∧ r.1 < r.2 := by
      intro r hr
      have hrD := hKsub.subset hr
      rw [hK] at hr
      exact ⟨hDsub r hrD, hDabove r hrD, of_decide_eq_true (List.mem_filter.mp hr).2,
        hw r (hDsub r hrD)⟩
    have h0 : 0 < K.length := by omega
    have h1 : 1 < K.length := by omega
    have h2 : 2 < K.length := by omega
    obtain ⟨inb0, ab0, dr0, w0⟩ := hKmem (K[0]'h0) (List.getElem_mem h0)
    obtain ⟨inb1, ab1, dr1, w1⟩ := hKmem (K[1]'h1) (List.getElem_mem h1)
    obtain ⟨inb2, ab2, dr2, w2⟩ := hKmem (K[2]'h2) (List.getElem_mem h2)
    have p01 : (K[0]'h0).2 < (K[1]'h1).1 :=
      List.pairwise_iff_getElem.1 hKpw 0 1 h0 h1 (by omega)
    have p12 : (K[1]'h1).2 < (K[2]'h2).1 :=
      List.pairwise_iff_getElem.1 hKpw 1 2 h1 h2 (by omega)
    obtain ⟨M0, hM0, a0, b0⟩ := cov _ inb0 ab0 (K[0]'h0).1 (Nat.le_refl _) w0
    obtain ⟨M1, hM1, a1, b1⟩ := cov _ inb1 ab1 (K[1]'h1).1 (Nat.le_refl _) w1
    obtain ⟨M2, hM2, a2, b2⟩ := cov _ inb2 ab2 (K[2]'h2).1 (Nat.le_refl _) w2
    have g0 := gap (K[0]'h0).2 (by omega) (by omega) (apart_end_not_sacked hap inb0)
    have g1 := gap (K[1]'h1).2 (by omega) (by omega) (apart_end_not_sacked hap inb1)
    have d01 : M0 ≠ M1 := by
      intro h
      exact g0 ⟨M0, hM0, by omega, by rw [h]; omega⟩
    have d02 : M0 ≠ M2 := by
      intro h
      exact g0 ⟨M0, hM0, by omega, by rw [h]; omega⟩
    have d12 : M1 ≠ M2 := by
      intro h
      exact g1 ⟨M1, hM1, by omega, by rw [h]; omega⟩
    exact decide_eq_true (three_le_length_of_mem hM0 hM1 hM2 d01 d02 d12)
  · -- more than two segments of octets: the merged intervals hold at least as many
    right
    obtain ⟨P, hP⟩ : ∃ P, P = (points (b.drop k)).map (· - U) := ⟨_, rfl⟩
    have hPnd : P.Nodup := by
      rw [hP]
      refine List.Nodup.map_on ?_ (points_nodup _ (hDpw.imp (fun h => Nat.le_of_lt h)))
      intro x hx y hy hxy
      have hxy' : x - U = y - U := hxy
      obtain ⟨r, hr, hr1, -⟩ := mem_points.mp hx
      obtain ⟨s, hs, hs1, -⟩ := mem_points.mp hy
      have := hDabove r hr
      have := hDabove s hs
      omega
    have hPlen : P.length = ((b.drop k).map fun r => r.2 - r.1).sum := by
      rw [hP, List.length_map, points_length]
    have hPcov : ∀ p ∈ P, ivCover (mergeSackIntervals blocks) p := by
      intro p hp
      rw [hP] at hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨r, hr, hx1, hx2⟩ := mem_points.mp hx
      exact cov r (hDsub r hr) (hDabove r hr) x hx1 hx2
    have hle := nodup_cover_length_le (mergeSackIntervals blocks) P hPnd hPcov
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hmss, decide_eq_true (by omega)⟩

/-- `sackIsLost` (RFC 6675 section 4, `IsLost (SND.UNA)`) from
`lost_of_history`, on a log whose SND.UNA is outstanding, whose SND.NXT is
`M`, and whose congestion record names the SMSS. -/
theorem sackIsLost_of_history {Message : Type} (a : Agreed) (tr : List (Entry Message))
    {U M Dr : Nat} {pc : CongestionVars} {b : Board}
    (hol : outstanding (sndState a (proj tr)) (UInt32.ofNat U) = true)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (hcong : congestionNow tr = some pc)
    (hUM : U ≤ M) (hspan : M - U < 2147483648) (hap : Apart b)
    (hright : ∀ blk ∈ sackedBlocksSinceRto a tr,
      0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U)
    (habove : ∀ r ∈ b, U < r.1 → ∀ p, r.1 ≤ p → p < r.2 →
      ∃ blk ∈ sackedBlocksSinceRto a tr, r.1 ≤ U + seqOff U blk.left ∧
        U + seqOff U blk.left ≤ p ∧ p < U + seqOff U blk.right)
    (hhist : ∀ blk ∈ sackedBlocksSinceRto a tr, 0 < seqOff U blk.left →
      seqOff U blk.left < seqOff U blk.right →
      (∀ p, U + seqOff U blk.left ≤ p → p < U + seqOff U blk.right →
        ∃ r ∈ b, r.1 ≤ p ∧ p < r.2) ∨ U + seqOff U blk.right ≤ Dr)
    (hmss : 0 < pc.smss) {k : Nat} (hk : k < b.length) (hUk : U < (b[k]'hk).1)
    (hev : 3 ≤ ((b.drop k).filter (fun r => decide (Dr ≤ r.1))).length ∨
      2 * pc.smss < ((b.drop k).map fun r => r.2 - r.1).sum) :
    sackIsLost a tr (UInt32.ofNat U) = true := by
  unfold sackIsLost
  simp only [hol, hnxt, hcong, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact lost_of_history hUM hspan hap hright habove hhist hmss hk hUk hev _ rfl

/-- **The native edge against the SACK history.** A native loss edge above
`U` on a scoreboard in order within `[U, M]`, read with the SMSS of the
log's congestion record, against a SACK history with the three properties of
`lost_of_history`: SACK is agreed on the log and `IsLost (U)` holds there. -/
theorem sack_lost_of_edge {Message : Type} {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) {mss edge : U64}
    (hedge : assemble.Runs.lost_edge eR eM r mss = ok edge)
    (a : Agreed) (tr : List (Entry Message)) {U M : Nat} {pc : CongestionVars}
    (hlt : U < edge.val)
    (hinv : TcpLayerSackInv.RunsInv lw r U M)
    (hol : outstanding (sndState a (proj tr)) (UInt32.ofNat U) = true)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (hcong : congestionNow tr = some pc) (hsmss : pc.smss = mss.val)
    (hUM : U ≤ M) (hspan : M - U < 2147483648)
    (hright : ∀ blk ∈ sackedBlocksSinceRto a tr,
      0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U)
    (habove : ∀ q ∈ TcpLayerSackInv.boardOf (lw.view r.rows) r.len, U < q.1 →
      ∀ p, q.1 ≤ p → p < q.2 →
      ∃ blk ∈ sackedBlocksSinceRto a tr, q.1 ≤ U + seqOff U blk.left ∧
        U + seqOff U blk.left ≤ p ∧ p < U + seqOff U blk.right)
    (hhist : ∀ blk ∈ sackedBlocksSinceRto a tr, 0 < seqOff U blk.left →
      seqOff U blk.left < seqOff U blk.right →
      (∀ p, U + seqOff U blk.left ≤ p → p < U + seqOff U blk.right →
        ∃ q ∈ TcpLayerSackInv.boardOf (lw.view r.rows) r.len, q.1 ≤ p ∧ p < q.2) ∨
        U + seqOff U blk.right ≤ r.dropped.val)
    (hmss : 0 < mss.val) :
    sackAgreed (proj tr) = true ∧ sackIsLost a tr (UInt32.ofNat U) = true := by
  rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lw r mss] at hedge
  obtain ⟨k, hk, he, hev⟩ :=
    TcpLayerScoreboard.lost_edge_suffix (lw.view r.rows) r.len mss r.dropped edge hedge
      (by omega)
  have hap := hinv.apart
  have hUk : U < ((TcpLayerSackInv.boardOf (lw.view r.rows) r.len)[k]'hk).1 := by
    have : ((TcpLayerSackInv.boardOf (lw.view r.rows) r.len)[k]'hk).1 = edge.val := he.symm
    omega
  have hwk := ((TcpLayerScoreboard.apart_iff _).1 hap).1 _ (List.getElem_mem hk)
  obtain ⟨blk, hblk, -⟩ := habove _ (List.getElem_mem hk) hUk _ (Nat.le_refl _) hwk
  refine ⟨sackAgreed_of_mem_history a tr blk hblk, ?_⟩
  exact sackIsLost_of_history a tr hol hnxt hcong hUM hspan hap hright habove hhist
    (by rw [hsmss]; exact hmss) hk hUk (by rw [hsmss]; exact hev)

end TcpLayerTopRowSackMerge

#print axioms TcpLayerTopRowSackMerge.mergeSackIntervals_cover
#print axioms TcpLayerTopRowSackMerge.three_le_length_of_mem
#print axioms TcpLayerTopRowSackMerge.nodup_cover_length_le
#print axioms TcpLayerTopRowSackMerge.points_nodup
#print axioms TcpLayerTopRowSackMerge.apart_end_not_sacked
#print axioms TcpLayerTopRowSackMerge.seqOff_rebase
#print axioms TcpLayerTopRowSackMerge.sackLost_filter_iff
#print axioms TcpLayerTopRowSackMerge.sackAgreed_of_mem_history
#print axioms TcpLayerTopRowSackMerge.sackedBlocks_ack_to_max
#print axioms TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed
#print axioms TcpLayerTopRowSackMerge.lost_of_history
#print axioms TcpLayerTopRowSackMerge.sackIsLost_of_history
#print axioms TcpLayerTopRowSackMerge.sack_lost_of_edge

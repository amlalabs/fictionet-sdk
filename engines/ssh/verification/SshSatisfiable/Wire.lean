import SshSatisfiable.Cipher

/-! One direction's wire, packet by packet.

`DirectionWire` states a direction's bytes epoch by epoch: each key epoch's
packets encrypted as one stream, interleaved with their MACs. Under the
example's primitives this is the same as the concatenation, in packet
order, of one piece per packet (`piece`): the packet's part of its epoch's
cipher stream, then its MAC (`formula_eq_pieces`). The reader and the writer
of the example both work with the pieces. -/

namespace SshSpec.Satisfiable

open Ssh

/-! ## Epoch indices -/

theorem epochIdxExcept_take (ig : List Nat) (pay : List Bytes) {i j : Nat} (h : i ≤ j) :
    epochIdxExcept ig (pay.take j) i = epochIdxExcept ig pay i := by
  unfold epochIdxExcept
  have hm : min i (pay.take j).length = min i pay.length := by simp; omega
  rw [hm]
  congr 1
  apply List.filter_congr
  intro x hx
  simp only [List.mem_range] at hx
  rw [List.getElem?_take]
  simp only [show x < j by omega, ite_true]

theorem epochIdxExcept_append (ig : List Nat) (pay q : List Bytes) {i : Nat} (h : i ≤ pay.length) :
    epochIdxExcept ig (pay ++ q) i = epochIdxExcept ig pay i := by
  have := epochIdxExcept_take ig (pay ++ q) (le_refl i)
  rw [← epochIdxExcept_take ig pay (le_refl i), ← this]
  rw [List.take_append_of_le_length h]

theorem epochIdxExcept_mono (ig : List Nat) (pay : List Bytes) {i j : Nat} (h : i ≤ j) :
    epochIdxExcept ig pay i ≤ epochIdxExcept ig pay j := by
  unfold epochIdxExcept
  apply List.Sublist.length_le
  apply List.Sublist.filter
  exact List.range_sublist.mpr (by omega)

theorem epochIdxExcept_ge (ig : List Nat) (pay : List Bytes) {i : Nat} (h : pay.length ≤ i) :
    epochIdxExcept ig pay i = epochIdxExcept ig pay pay.length := by
  unfold epochIdxExcept
  rw [Nat.min_eq_right h, Nat.min_self]

theorem mem_epochIdxsExcept {ig : List Nat} {pay : List Bytes} {e i : Nat} :
    i ∈ epochIdxsExcept ig pay e ↔ i < pay.length ∧ epochIdxExcept ig pay i = e := by
  simp [epochIdxsExcept]

/-- The indices before `i` in `i`'s key epoch. -/
def priorIdx (ig : List Nat) (pay : List Bytes) (i : Nat) : List Nat :=
  (List.range i).filter (fun j => epochIdxExcept ig pay j = epochIdxExcept ig pay i)

theorem mem_priorIdx {ig : List Nat} {pay : List Bytes} {i j : Nat} :
    j ∈ priorIdx ig pay i ↔ j < i ∧ epochIdxExcept ig pay j = epochIdxExcept ig pay i := by
  simp [priorIdx]

theorem priorIdx_take (ig : List Nat) (pay : List Bytes) {i j : Nat} (h : i ≤ j) :
    priorIdx ig (pay.take j) i = priorIdx ig pay i := by
  unfold priorIdx
  rw [epochIdxExcept_take ig pay h]
  apply List.filter_congr
  intro x hx
  simp only [List.mem_range] at hx
  rw [epochIdxExcept_take ig pay (by omega)]

/-- With strict KEX the sequence number of packet i is the number of earlier
packets of its epoch. -/
theorem seqAt_on (ig : List Nat) (pay : List Bytes) (i : Nat) :
    seqAt .on ig pay i = seqNo (priorIdx ig pay i).length := rfl

/-- A packet's sequence number depends only on the payloads before it. -/
theorem seqAt_take (strict : Strict) (ig : List Nat) (pay : List Bytes) {i j : Nat} (h : i ≤ j) :
    seqAt strict ig (pay.take j) i = seqAt strict ig pay i := by
  cases strict
  · rfl
  · rw [seqAt_on, seqAt_on, priorIdx_take ig pay h]

/-! ## Picking -/

theorem pick_congr {l₁ l₂ : List Bytes} {is : List Nat} (h : ∀ i ∈ is, l₁[i]? = l₂[i]?) :
    pick l₁ is = pick l₂ is := by
  unfold pick
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.filterMap_cons]
    rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem pick_take {l : List Bytes} {is : List Nat} {j : Nat} (h : ∀ i ∈ is, i < j) :
    pick (l.take j) is = pick l is :=
  pick_congr (fun i hi => by rw [List.getElem?_take]; simp [h i hi])

theorem pick_append_left {l r : List Bytes} {is : List Nat} (h : ∀ i ∈ is, i < l.length) :
    pick (l ++ r) is = pick l is :=
  pick_congr (fun i hi => List.getElem?_append_left (h i hi))

theorem pick_snoc {l : List Bytes} {is : List Nat} {n : Nat} (h : n < l.length) :
    pick l (is ++ [n]) = pick l is ++ [l.getD n []] := by
  simp [pick, List.filterMap_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem mem_pick {l : List Bytes} {is : List Nat} {x : Bytes} (h : x ∈ pick l is) :
    ∃ i ∈ is, l[i]? = some x := by
  simp only [pick, List.mem_filterMap] at h
  exact h

theorem pick_length {l : List Bytes} {is : List Nat} (h : ∀ i ∈ is, i < l.length) :
    (pick l is).length = is.length := by
  unfold pick
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.filterMap_cons, List.getElem?_eq_getElem (h i (by simp))]
    simp [ih (fun j hj => h j (by simp [hj]))]

/-! ## Interleaving -/

theorem interleave_append_right :
    ∀ (ns : List Nat) (ms : List Bytes) (c d : Bytes), ns.length = ms.length → ns.sum ≤ c.length →
      interleave ns ms (c ++ d) = interleave ns ms c
  | [], [], _, _, _, _ => by simp [interleave]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | n :: ns, m :: ms, c, d, hl, hs => by
    simp only [List.sum_cons] at hs
    simp only [interleave]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      interleave_append_right ns ms (c.drop n) d (by simpa using hl) (by simp; omega)]

theorem interleave_append_one :
    ∀ (ns : List Nat) (ms : List Bytes) (c : Bytes) (k : Nat) (m : Bytes), ns.length = ms.length →
      interleave (ns ++ [k]) (ms ++ [m]) c = interleave ns ms c ++ ((c.drop ns.sum).take k ++ m)
  | [], [], c, k, m, _ => by simp [interleave]
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | n :: ns, x :: ms, c, k, m, hl => by
    simp only [List.cons_append, interleave, List.sum_cons]
    rw [interleave_append_one ns ms (c.drop n) k m (by simpa using hl), List.drop_drop]
    simp [List.append_assoc]

theorem dvd_flatten_length {n : Nat} {U : List Bytes} (h : ∀ x ∈ U, n ∣ x.length) :
    n ∣ U.flatten.length := by
  induction U with
  | nil => simp
  | cons x U ih =>
    simp only [List.flatten_cons, List.length_append]
    exact Nat.dvd_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem enc_split {C : Cipher} {n : Nat} (hC : StreamFacts C n) {X Y : Bytes} (hX : n ∣ X.length) :
    C.encrypt (X ++ Y) = C.encrypt X ++ (C.encrypt (X ++ Y)).drop X.length := by
  obtain ⟨t, ht⟩ := hC.pre X Y hX
  rw [← ht, ← hC.len X hX, List.drop_left]

/-- Appending one packet to an epoch's stream appends its piece. -/
theorem wireOf_snoc {C : Cipher} {n : Nat} (hC : StreamFacts C n) (U M : List Bytes) (u m : Bytes)
    (hUM : U.length = M.length) (hal : ∀ x ∈ U, n ∣ x.length) (hu : n ∣ u.length) :
    wireOf C (U ++ [u]) (M ++ [m]) =
      wireOf C U M ++ ((C.encrypt (U.flatten ++ u)).drop U.flatten.length ++ m) := by
  unfold wireOf
  have hF := dvd_flatten_length hal
  have hsum : (U.map List.length).sum = U.flatten.length := by simp [List.length_flatten]
  have hlen : (C.encrypt (U.flatten ++ u)).length = U.flatten.length + u.length := by
    rw [hC.len _ (by simp only [List.length_append]; exact Nat.dvd_add hF hu)]; simp
  rw [List.map_append, List.flatten_append, List.flatten_singleton, List.map_singleton,
    interleave_append_one _ _ _ _ _ (by simp [hUM]), hsum, enc_split hC hF,
    interleave_append_right _ _ _ _ (by simp [hUM]) (by rw [hsum, hC.len _ hF])]
  congr 2
  rw [← enc_split hC hF, List.take_of_length_le (by simp [hlen])]

/-! ## Pieces -/

/-- Packet `i`'s piece: its part of its epoch's cipher stream, then its MAC. -/
def piece (ES : Nat → Option EpochState) (ig : List Nat) (pay U M : List Bytes) (i : Nat) : Bytes :=
  match ES (epochIdxExcept ig pay i) with
  | some s =>
    ((s.cipherOf toyPrims).encrypt ((pick U (priorIdx ig pay i)).flatten ++ U.getD i [])).drop
      (pick U (priorIdx ig pay i)).flatten.length ++ M.getD i []
  | none => []

/-- The wire of `DirectionWire`, for epoch states `ES`. -/
def formula (ES : Nat → Option EpochState) (ig : List Nat) (pay U M : List Bytes) : Bytes :=
  ((List.range (epochIdxExcept ig pay pay.length + 1)).map (fun e =>
      match ES e with
      | some s => wireOf (s.cipherOf toyPrims) (pick U (epochIdxsExcept ig pay e))
                    (pick M (epochIdxsExcept ig pay e))
      | none => [])).flatten

theorem piece_take (ES : Nat → Option EpochState) (ig : List Nat) (pay U M : List Bytes) {i j : Nat}
    (h : i < j) : piece ES ig (pay.take j) (U.take j) (M.take j) i = piece ES ig pay U M i := by
  unfold piece
  rw [epochIdxExcept_take ig pay (by omega), priorIdx_take ig pay (by omega)]
  rw [pick_take (fun x hx => by rw [mem_priorIdx] at hx; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show i < j from h, ite_true]

/-- Epochs past the last packet's contribute nothing. -/
theorem flatten_range_extend (W : Nat → Bytes) (E : Nat) (hW : ∀ e, E < e → W e = []) :
    ∀ K, E + 1 ≤ K → ((List.range K).map W).flatten = ((List.range (E + 1)).map W).flatten
  | 0, h => absurd h (by omega)
  | K + 1, h => by
    by_cases hk : K = E
    · subst hk; rfl
    · rw [List.range_succ, List.map_append, List.flatten_append,
        flatten_range_extend W E hW K (by omega), List.map_singleton, List.flatten_singleton,
        hW K (by omega), List.append_nil]

/-- Appending one packet appends its piece to `formula`. -/
theorem formula_snoc (ES : Nat → Option EpochState)
    (hES : ∀ e s, ES e = some s → s.iv.length = s.cipher.ivLen)
    (ig : List Nat) (pay U M : List Bytes) (p u m : Bytes)
    (hU : U.length = pay.length) (hM : M.length = pay.length) (s : EpochState)
    (hs : ES (epochIdxExcept ig pay pay.length) = some s)
    (hal : ∀ i < pay.length, epochIdxExcept ig pay i = epochIdxExcept ig pay pay.length →
      cipherBlk s.cipher ∣ (U.getD i []).length)
    (hu : cipherBlk s.cipher ∣ u.length) :
    formula ES ig (pay ++ [p]) (U ++ [u]) (M ++ [m]) =
      formula ES ig pay U M ++ piece ES ig (pay ++ [p]) (U ++ [u]) (M ++ [m]) pay.length := by
  set n := pay.length with hn
  set E := epochIdxExcept ig pay n with hE
  have hep : ∀ i, i ≤ n → epochIdxExcept ig (pay ++ [p]) i = epochIdxExcept ig pay i :=
    fun i hi => epochIdxExcept_append ig pay [p] hi
  have hepn : epochIdxExcept ig (pay ++ [p]) n = E := hep n (le_refl _)
  have hle : ∀ i, i < n → epochIdxExcept ig pay i ≤ E :=
    fun i hi => epochIdxExcept_mono ig pay (by omega)
  -- The new epoch indices.
  have hidx : ∀ e, epochIdxsExcept ig (pay ++ [p]) e =
      epochIdxsExcept ig pay e ++ (if E = e then [n] else []) := by
    intro e
    unfold epochIdxsExcept
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
    congr 1
    · apply List.filter_congr
      intro x hx
      simp only [List.mem_range] at hx
      rw [hep x (by omega)]
    · simp only [List.filter_cons, List.filter_nil]
      split <;> simp_all
  have hidx_lt : ∀ e, ∀ i ∈ epochIdxsExcept ig pay e, i < n :=
    fun e i hi => (mem_epochIdxsExcept.mp hi).1
  let W' : Nat → Bytes := fun e => match ES e with
    | some s => wireOf (s.cipherOf toyPrims) (pick (U ++ [u]) (epochIdxsExcept ig (pay ++ [p]) e))
                  (pick (M ++ [m]) (epochIdxsExcept ig (pay ++ [p]) e))
    | none => []
  let W : Nat → Bytes := fun e => match ES e with
    | some s => wireOf (s.cipherOf toyPrims) (pick U (epochIdxsExcept ig pay e))
                  (pick M (epochIdxsExcept ig pay e))
    | none => []
  have hWlt : ∀ e, e < E → W' e = W e := by
    intro e he
    simp only [W', W, hidx e, ite_eq_right (show ¬ E = e by omega), List.append_nil,
      pick_append_left (fun i hi => by rw [hU]; exact hidx_lt e i hi),
      pick_append_left (fun i hi => by rw [hM]; exact hidx_lt e i hi)]
  have hWgt : ∀ e, E < e → W' e = [] := by
    intro e he
    have hnil : epochIdxsExcept ig pay e = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hi1, hi2⟩ := mem_epochIdxsExcept.mp hi
      have := hle i hi1
      omega
    simp only [W', hidx e, hnil, ite_eq_right (show ¬ E = e by omega), List.append_nil]
    split <;> simp [pick, wireOf, interleave]
  have hprior : priorIdx ig (pay ++ [p]) n = epochIdxsExcept ig pay E := by
    unfold priorIdx epochIdxsExcept
    rw [hepn]
    apply List.filter_congr
    intro x hx
    simp only [List.mem_range] at hx
    rw [hep x (by omega)]
  have hsF := hES _ _ hs
  have hC := epoch_streamFacts s hsF
  have hpickU : ∀ x ∈ pick U (epochIdxsExcept ig pay E), cipherBlk s.cipher ∣ x.length := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_pick hx
    obtain ⟨hi1, hi2⟩ := mem_epochIdxsExcept.mp hi
    have := hal i hi1 hi2
    rwa [List.getD_eq_getElem?_getD, hx] at this
  have hWE : W' E = W E ++ piece ES ig (pay ++ [p]) (U ++ [u]) (M ++ [m]) n := by
    simp only [W', W, hidx E, ite_true, hs, piece, hepn, hprior]
    rw [pick_snoc (by simp [hU]), pick_snoc (by simp [hM]),
      pick_append_left (fun i hi => by rw [hU]; exact hidx_lt E i hi),
      pick_append_left (fun i hi => by rw [hM]; exact hidx_lt E i hi)]
    have hgu : (U ++ [u]).getD n [] = u := by simp [List.getD_eq_getElem?_getD, hU]
    have hgm : (M ++ [m]).getD n [] = m := by simp [List.getD_eq_getElem?_getD, hM]
    rw [hgu, hgm]
    exact wireOf_snoc hC _ _ u m
      (by rw [pick_length (fun i hi => by rw [hU]; exact hidx_lt E i hi),
        pick_length (fun i hi => by rw [hM]; exact hidx_lt E i hi)]) hpickU hu
  -- Assemble.
  unfold formula
  change ((List.range (epochIdxExcept ig (pay ++ [p]) (pay ++ [p]).length + 1)).map W').flatten =
    ((List.range (E + 1)).map W).flatten ++ piece ES ig (pay ++ [p]) (U ++ [u]) (M ++ [m]) n
  have hK : E + 1 ≤ epochIdxExcept ig (pay ++ [p]) (pay ++ [p]).length + 1 := by
    have := epochIdxExcept_mono ig (pay ++ [p]) (show n ≤ (pay ++ [p]).length by simp [hn])
    omega
  rw [flatten_range_extend W' E hWgt _ hK, List.range_succ]
  simp only [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton, hWE,
    List.map_congr_left (fun e he => hWlt e (List.mem_range.mp he)), List.append_assoc]

/-- `DirectionWire`'s wire is the concatenation of the packets' pieces, when
every packet's epoch exists and its unencrypted packet is a whole number of
the epoch cipher's blocks. -/
theorem formula_eq_pieces (ES : Nat → Option EpochState)
    (hES : ∀ e s, ES e = some s → s.iv.length = s.cipher.ivLen)
    (ig : List Nat) (pay U M : List Bytes) (hU : U.length = pay.length) (hM : M.length = pay.length)
    (hpk : ∀ i < pay.length, ∃ s, ES (epochIdxExcept ig pay i) = some s ∧
      cipherBlk s.cipher ∣ (U.getD i []).length) :
    formula ES ig pay U M = ((List.range pay.length).map (piece ES ig pay U M)).flatten := by
  have key : ∀ k, k ≤ pay.length →
      formula ES ig (pay.take k) (U.take k) (M.take k) =
        ((List.range k).map (piece ES ig pay U M)).flatten := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.range_zero, List.map_nil, List.flatten_nil]
      unfold formula
      simp only [List.length_nil, epochIdxExcept, Nat.min_zero, List.range_zero, List.filter_nil,
        List.length_nil, Nat.zero_add, List.range_one, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      split <;> simp [pick, wireOf, interleave]
    | succ k ih =>
      intro hk
      have hkp : k < pay.length := by omega
      have htp : pay.take (k + 1) = pay.take k ++ [pay.getD k []] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hkp]; simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hkp]
      have htU : U.take (k + 1) = U.take k ++ [U.getD k []] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show k < U.length by omega)]
      have htM : M.take (k + 1) = M.take k ++ [M.getD k []] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show k < M.length by omega)]
      have hlk : (pay.take k).length = k := by simp; omega
      obtain ⟨s, hs, hsu⟩ := hpk k hkp
      have hs' : ES (epochIdxExcept ig (pay.take k) (pay.take k).length) = some s := by
        rw [hlk, epochIdxExcept_take ig pay (le_refl k)]; exact hs
      rw [htp, htU, htM, formula_snoc ES hES ig (pay.take k) (U.take k) (M.take k) _ _ _
        (by simp; omega) (by simp; omega) s hs' ?_ hsu, ih (by omega), hlk,
        ← htp, ← htU, ← htM, piece_take ES ig pay U M (by omega : k < k + 1),
        List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton]
      intro i hi hie
      rw [hlk] at hi hie
      rw [epochIdxExcept_take ig pay (by omega), epochIdxExcept_take ig pay (le_refl k)] at hie
      obtain ⟨s', hs'', hsu'⟩ := hpk i (by omega)
      rw [hie, hs] at hs''
      cases hs''
      simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hi] using hsu'
  have := key pay.length (le_refl _)
  rwa [List.take_length, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this

end SshSpec.Satisfiable

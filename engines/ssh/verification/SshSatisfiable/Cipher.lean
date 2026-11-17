import SshSatisfiable.Prims

/-! The ciphers of the example's primitives, as one stream per key epoch.

`DirectionWire` encrypts all packets of a key epoch as one stream. The
facts below are what the reader and the writer use of that stream, for every
cipher of RFC 4253 section 6.3 under `toyPrims`:
* encrypting a whole number of blocks keeps the length;
* the encryption of a block-aligned prefix is a prefix of the encryption of
  the whole stream (CBC chains forward, ARCFOUR's key stream is a prefix);
* encryption of block-aligned streams of equal length is injective.
`cipherBlk` is the block the stream is cut into; it divides the packet
alignment of RFC 4253 section 6. -/

namespace SshSpec.Satisfiable

open Ssh

/-! ## Blocks -/

theorem chunks_fuel {n : Nat} (hn : 0 < n) :
    ∀ (f₁ f₂ : Nat) (d : Bytes), d.length ≤ f₁ → d.length ≤ f₂ → chunks n f₁ d = chunks n f₂ d
  | 0, f₂, d, h₁, _ => by
    have : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    cases f₂ <;> simp [chunks]
  | f₁ + 1, 0, d, _, h₂ => by
    have : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [chunks]
  | f₁ + 1, f₂ + 1, d, h₁, h₂ => by
    simp only [chunks]
    split
    · rfl
    · rename_i hne
      have hpos : 0 < d.length := by
        cases d with
        | nil => simp at hne
        | cons _ _ => simp
      rw [chunks_fuel hn f₁ f₂ (d.drop n) (by simp; omega) (by simp; omega)]

theorem blocksOf_nil (n : Nat) : blocksOf n [] = [] := by simp [blocksOf, chunks]

theorem blocksOf_cons_eq {n : Nat} (hn : 0 < n) {d : Bytes} (hd : d ≠ []) :
    blocksOf n d = d.take n :: blocksOf n (d.drop n) := by
  have hpos : 0 < d.length := List.length_pos_of_ne_nil hd
  unfold blocksOf
  obtain ⟨f, hf⟩ : ∃ f, d.length = f + 1 := ⟨d.length - 1, by omega⟩
  rw [hf]
  simp only [chunks, List.isEmpty_iff, hd, ite_false]
  rw [chunks_fuel hn f (d.drop n).length (d.drop n) (by simp; omega) (le_refl _)]

/-- Cutting a stream whose first part is a whole number of blocks. -/
theorem blocksOf_append {n : Nat} (hn : 0 < n) :
    ∀ (k : Nat) (X Y : Bytes), X.length = n * k → blocksOf n (X ++ Y) = blocksOf n X ++ blocksOf n Y
  | 0, X, Y, h => by
    have : X = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    simp [blocksOf_nil]
  | k + 1, X, Y, h => by
    have hX : X ≠ [] := by
      intro hx; subst hx; simp at h; exact absurd h (by positivity)
    have hlen : n ≤ X.length := by rw [h, Nat.mul_succ]; omega
    rw [blocksOf_cons_eq hn hX, blocksOf_cons_eq hn (by simp [hX])]
    rw [List.take_append_of_le_length hlen, List.drop_append_of_le_length hlen]
    rw [blocksOf_append hn k (X.drop n) Y (by simp [h, Nat.mul_succ])]
    rfl

theorem blocksOf_length_mem {n : Nat} (hn : 0 < n) :
    ∀ (k : Nat) (X : Bytes), X.length = n * k → ∀ b ∈ blocksOf n X, b.length = n
  | 0, X, h, b, hb => by
    have : X = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    simp [blocksOf_nil] at hb
  | k + 1, X, h, b, hb => by
    have hX : X ≠ [] := by
      intro hx; subst hx; simp at h; exact absurd h (by positivity)
    have hlen : n ≤ X.length := by rw [h, Nat.mul_succ]; omega
    rw [blocksOf_cons_eq hn hX] at hb
    rcases List.mem_cons.mp hb with hb | hb
    · subst hb; simp; omega
    · exact blocksOf_length_mem hn k (X.drop n) (by simp [h, Nat.mul_succ]) b hb

theorem flatten_blocksOf {n : Nat} (hn : 0 < n) :
    ∀ (k : Nat) (X : Bytes), X.length ≤ k → (blocksOf n X).flatten = X
  | 0, X, h => by
    have : X = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [blocksOf_nil]
  | k + 1, X, h => by
    by_cases hX : X = []
    · subst hX; simp [blocksOf_nil]
    · rw [blocksOf_cons_eq hn hX, List.flatten_cons,
        flatten_blocksOf hn k (X.drop n) (by simp; have := List.length_pos_of_ne_nil hX; omega)]
      exact List.take_append_drop n X

/-! ## CBC over a length-keeping block function -/

/-- The CBC cipher blocks, before concatenation. -/
def cbcList (E : Bytes → Bytes) : Bytes → List Bytes → List Bytes
  | _, [] => []
  | prev, p :: ps => E (xorBytes p prev) :: cbcList E (E (xorBytes p prev)) ps

theorem cbcEncBlocks_eq (E : Bytes → Bytes) :
    ∀ (iv : Bytes) (bs : List Bytes), cbcEncBlocks E iv bs = (cbcList E iv bs).flatten
  | _, [] => rfl
  | iv, p :: ps => by
    simp only [cbcEncBlocks, cbcList, List.flatten_cons]
    rw [cbcEncBlocks_eq E _ ps]

/-- The last cipher block, which chains into the next. -/
def cbcLast (E : Bytes → Bytes) : Bytes → List Bytes → Bytes
  | prev, [] => prev
  | prev, p :: ps => cbcLast E (E (xorBytes p prev)) ps

theorem cbcList_append (E : Bytes → Bytes) :
    ∀ (iv : Bytes) (bs cs : List Bytes),
      cbcList E iv (bs ++ cs) = cbcList E iv bs ++ cbcList E (cbcLast E iv bs) cs
  | _, [], _ => rfl
  | iv, p :: ps, cs => by
    simp only [List.cons_append, cbcList, cbcLast]
    rw [cbcList_append E _ ps cs]

theorem cbcList_length (E : Bytes → Bytes) :
    ∀ (iv : Bytes) (bs : List Bytes), (cbcList E iv bs).length = bs.length
  | _, [] => rfl
  | iv, p :: ps => by simp [cbcList, cbcList_length E _ ps]

/-- With a length-keeping `E`, an IV of a full block and full blocks, every
cipher block is a full block, and so is the chaining value. -/
theorem cbcList_blocks {E : Bytes → Bytes} (hE : ∀ b, (E b).length = b.length) {n : Nat} :
    ∀ (iv : Bytes) (bs : List Bytes), n ≤ iv.length → (∀ b ∈ bs, b.length = n) →
      (∀ c ∈ cbcList E iv bs, c.length = n) ∧ n ≤ (cbcLast E iv bs).length
  | iv, [], h, _ => ⟨by simp [cbcList], h⟩
  | iv, p :: ps, h, hb => by
    have hp : p.length = n := hb p (by simp)
    have hc : (E (xorBytes p iv)).length = n := by
      rw [hE, length_xorBytes]; omega
    obtain ⟨h1, h2⟩ := cbcList_blocks hE (E (xorBytes p iv)) ps (by omega)
      (fun b hb' => hb b (by simp [hb']))
    refine ⟨?_, h2⟩
    intro c hcm
    simp only [cbcList, List.mem_cons] at hcm
    rcases hcm with hcm | hcm
    · subst hcm; exact hc
    · exact h1 c hcm

/-- With an inverse `D` on full blocks, the cipher blocks determine the plain
blocks. -/
theorem cbcList_inj {E D : Bytes → Bytes} (hE : ∀ b, (E b).length = b.length)
    (hDE : ∀ b, D (E b) = b) {n : Nat} :
    ∀ (iv : Bytes) (bs cs : List Bytes), n ≤ iv.length → (∀ b ∈ bs, b.length = n) →
      (∀ b ∈ cs, b.length = n) → cbcList E iv bs = cbcList E iv cs → bs = cs
  | _, [], [], _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, h => by simp [cbcList] at h
  | _, _ :: _, [], _, _, _, h => by simp [cbcList] at h
  | iv, p :: ps, q :: qs, hiv, hb, hc, h => by
    simp only [cbcList, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hp : p.length = n := hb p (by simp)
    have hq : q.length = n := hc q (by simp)
    have hx : xorBytes p iv = xorBytes q iv := by
      rw [← hDE (xorBytes p iv), ← hDE (xorBytes q iv), h1]
    have hpq : p = q := xorBytes_inj (by omega) (by omega) hx
    subst hpq
    have hlen : n ≤ (E (xorBytes p iv)).length := by rw [hE, length_xorBytes]; omega
    rw [cbcList_inj hE hDE (E (xorBytes p iv)) ps qs hlen (fun b hb' => hb b (by simp [hb']))
      (fun b hb' => hc b (by simp [hb'])) h2]

theorem flatten_inj_of_blocks {n : Nat} :
    ∀ (bs cs : List Bytes), bs.length = cs.length → (∀ b ∈ bs, b.length = n) →
      (∀ b ∈ cs, b.length = n) → bs.flatten = cs.flatten → bs = cs
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | b :: bs, c :: cs, hl, hb, hc, h => by
    simp only [List.flatten_cons] at h
    have hbl : b.length = n := hb b (by simp)
    have hcl : c.length = n := hc c (by simp)
    have h1 : b = c := by
      have := congrArg (List.take n) h
      rwa [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this
    subst h1
    rw [flatten_inj_of_blocks bs cs (by simpa using hl) (fun x hx => hb x (by simp [hx]))
      (fun x hx => hc x (by simp [hx])) (List.append_cancel_left h)]

/-! ## The ciphers of the example -/

/-- The block a cipher's stream is cut into: CBC ciphers cut the stream into
their blocks; "none" and ARCFOUR work on single bytes. -/
def cipherBlk : CipherAlg → Nat
  | .none => 1
  | .des3Cbc => 8
  | .cbc b _ => b.blockLen
  | .arcfour => 1

theorem cipherBlk_pos (c : CipherAlg) : 0 < cipherBlk c := by
  cases c with
  | cbc b _ => cases b <;> simp [cipherBlk, BlockAlg.blockLen]
  | _ => decide

/-- The block divides the packet alignment of RFC 4253 section 6. -/
theorem cipherBlk_dvd_align (c : CipherAlg) : cipherBlk c ∣ max c.framingBlock 8 := by
  cases c with
  | cbc b _ => cases b <;> simp [cipherBlk, BlockAlg.blockLen, CipherAlg.framingBlock]
  | _ => decide

theorem toyDes3_len (key b : Bytes) : (des3Enc toyPrims key b).length = b.length := by
  simp [des3Enc, toyPrims]

theorem toyDes3_inv (key b : Bytes) : des3Dec toyPrims key (des3Enc toyPrims key b) = b := by
  simp [des3Dec, des3Enc, toyPrims, toyBlock_toyBlock]

/-- What the stream facts need of an epoch's IV: a full block for CBC. -/
def IvOk (c : CipherAlg) (iv : Bytes) : Prop := cipherBlk c ≤ iv.length ∨ c = .none ∨ c = .arcfour

theorem ivOk_of_len {c : CipherAlg} {iv : Bytes} (h : iv.length = c.ivLen) : IvOk c iv := by
  cases c with
  | none => exact Or.inr (Or.inl rfl)
  | arcfour => exact Or.inr (Or.inr rfl)
  | des3Cbc => left; simp [cipherBlk, h, CipherAlg.ivLen]
  | cbc b k => left; simp [cipherBlk, h, CipherAlg.ivLen]

theorem xorBytes_take_len (X k : Bytes) (h : X.length ≤ k.length) :
    xorBytes X k = xorBytes X (k.take X.length) := by
  induction X generalizing k with
  | nil => simp
  | cons x X ih =>
    cases k with
    | nil => simp at h
    | cons y k =>
      simp only [List.length_cons, List.take_succ_cons, xorBytes_cons]
      rw [ih k (by simp at h; omega)]

/-- Encryption of a whole number of blocks keeps the length, extends, and is
injective, for one cipher, key and IV. -/
structure StreamFacts (C : Cipher) (n : Nat) : Prop where
  len : ∀ X, n ∣ X.length → (C.encrypt X).length = X.length
  pre : ∀ X Y, n ∣ X.length → C.encrypt X <+: C.encrypt (X ++ Y)
  inj : ∀ X Y, n ∣ X.length → X.length = Y.length → C.encrypt X = C.encrypt Y → X = Y

theorem cbc_streamFacts {E D : Bytes → Bytes} (hE : ∀ b, (E b).length = b.length)
    (hDE : ∀ b, D (E b) = b) {n : Nat} (hn : 0 < n) {iv : Bytes} (hiv : n ≤ iv.length) :
    StreamFacts ⟨fun d => cbcEncBlocks E iv (blocksOf n d), fun d => cbcDecBlocks D iv (blocksOf n d)⟩ n where
  len X hX := by
    obtain ⟨k, hk⟩ := hX
    show (cbcEncBlocks E iv (blocksOf n X)).length = X.length
    rw [cbcEncBlocks_eq, List.length_flatten]
    have hb := blocksOf_length_mem hn k X hk
    obtain ⟨hc, _⟩ := cbcList_blocks hE iv (blocksOf n X) hiv hb
    have : ((cbcList E iv (blocksOf n X)).map List.length) =
        List.replicate (blocksOf n X).length n := by
      rw [List.eq_replicate_iff]
      simp only [List.length_map, cbcList_length, List.mem_map, true_and]
      rintro _ ⟨c, hcm, rfl⟩; exact hc c hcm
    rw [this, List.sum_replicate, smul_eq_mul]
    have hf := flatten_blocksOf hn X.length X (le_refl _)
    have hsum : X.length = (blocksOf n X).length * n := by
      conv_lhs => rw [← hf]
      rw [List.length_flatten]
      have : ((blocksOf n X).map List.length) = List.replicate (blocksOf n X).length n := by
        rw [List.eq_replicate_iff]
        simp only [List.length_map, List.mem_map, true_and]
        rintro _ ⟨c, hcm, rfl⟩; exact hb c hcm
      rw [this, List.sum_replicate, smul_eq_mul]
    exact hsum.symm
  pre X Y hX := by
    obtain ⟨k, hk⟩ := hX
    show cbcEncBlocks E iv (blocksOf n X) <+: cbcEncBlocks E iv (blocksOf n (X ++ Y))
    rw [blocksOf_append hn k X Y hk, cbcEncBlocks_eq, cbcEncBlocks_eq, cbcList_append,
      List.flatten_append]
    exact List.prefix_append _ _
  inj X Y hX hl h := by
    obtain ⟨k, hk⟩ := hX
    have hk' : Y.length = n * k := by rw [← hl, hk]
    change cbcEncBlocks E iv (blocksOf n X) = cbcEncBlocks E iv (blocksOf n Y) at h
    rw [cbcEncBlocks_eq, cbcEncBlocks_eq] at h
    have hbX := blocksOf_length_mem hn k X hk
    have hbY := blocksOf_length_mem hn k Y hk'
    have hcX := (cbcList_blocks hE iv _ hiv hbX).1
    have hcY := (cbcList_blocks hE iv _ hiv hbY).1
    have hlenB : (blocksOf n X).length = (blocksOf n Y).length := by
      have h1 := flatten_blocksOf hn X.length X (le_refl _)
      have h2 := flatten_blocksOf hn Y.length Y (le_refl _)
      have e1 : X.length = (blocksOf n X).length * n := by
        conv_lhs => rw [← h1]
        rw [List.length_flatten]
        have : ((blocksOf n X).map List.length) = List.replicate (blocksOf n X).length n := by
          rw [List.eq_replicate_iff]
          simp only [List.length_map, List.mem_map, true_and]
          rintro _ ⟨c, hcm, rfl⟩; exact hbX c hcm
        rw [this, List.sum_replicate, smul_eq_mul]
      have e2 : Y.length = (blocksOf n Y).length * n := by
        conv_lhs => rw [← h2]
        rw [List.length_flatten]
        have : ((blocksOf n Y).map List.length) = List.replicate (blocksOf n Y).length n := by
          rw [List.eq_replicate_iff]
          simp only [List.length_map, List.mem_map, true_and]
          rintro _ ⟨c, hcm, rfl⟩; exact hbY c hcm
        rw [this, List.sum_replicate, smul_eq_mul]
      have : (blocksOf n X).length * n = (blocksOf n Y).length * n := by rw [← e1, ← e2, hl]
      exact Nat.eq_of_mul_eq_mul_right hn this
    have hcl := flatten_inj_of_blocks _ _ (by simp [cbcList_length, hlenB]) hcX hcY h
    have hbs := cbcList_inj hE hDE iv _ _ hiv hbX hbY hcl
    rw [← flatten_blocksOf hn X.length X (le_refl _), ← flatten_blocksOf hn Y.length Y (le_refl _),
      hbs]

theorem arcfour_streamFacts (key iv : Bytes) :
    StreamFacts ((CipherAlg.arcfour).cipher toyPrims key iv) 1 where
  len X _ := by simp [CipherAlg.cipher, toyPrims]
  pre X Y _ := by
    simp only [CipherAlg.cipher, toyPrims, List.length_append]
    rw [xorBytes_append X Y _ (by simp)]
    have : xorBytes X (toyStream key (X.length + Y.length)) = xorBytes X (toyStream key X.length) := by
      rw [xorBytes_take_len X _ (by simp), toyStream_take key (by omega)]
    rw [this]
    exact List.prefix_append _ _
  inj X Y _ hl h := by
    simp only [CipherAlg.cipher, toyPrims] at h
    rw [hl] at h
    exact xorBytes_inj (by simp [hl]) (by simp) h

theorem none_streamFacts (key iv : Bytes) :
    StreamFacts ((CipherAlg.none).cipher toyPrims key iv) 1 where
  len _ _ := rfl
  pre X Y _ := List.prefix_append X Y
  inj _ _ _ _ h := h

/-- Every RFC 4253 cipher under the example's primitives, with an IV of the
cipher's IV length, has the stream facts for its block. -/
theorem cipher_streamFacts (c : CipherAlg) (key iv : Bytes) (hiv : iv.length = c.ivLen) :
    StreamFacts (c.cipher toyPrims key iv) (cipherBlk c) := by
  cases c with
  | none => exact none_streamFacts key iv
  | arcfour => exact arcfour_streamFacts key iv
  | des3Cbc =>
    exact cbc_streamFacts (toyDes3_len key) (toyDes3_inv key) (by decide)
      (by simp [hiv, CipherAlg.ivLen])
  | cbc b k =>
    exact cbc_streamFacts (fun blk => length_toyBlock key blk)
      (fun blk => toyBlock_toyBlock key blk) (by cases b <;> decide)
      (by simp [hiv, CipherAlg.ivLen])

/-- The stream facts of an epoch's cipher. -/
theorem epoch_streamFacts (s : EpochState) (hiv : s.iv.length = s.cipher.ivLen) :
    StreamFacts (s.cipherOf toyPrims) (cipherBlk s.cipher) :=
  cipher_streamFacts s.cipher s.encKey s.iv hiv

end SshSpec.Satisfiable

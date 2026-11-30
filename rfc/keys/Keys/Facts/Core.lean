import Asn1.Facts.ProtoSpec
import Keys.Spec.ProtoSpec

section

/-!
# Properties of the private key formats, from the specification alone

Proofs about `KeysProtoSpec` by itself: no implementation, no translation.

* One meaning (wire format). A BER encoding has one TLV tree
  (`Keys.berNode_unique`, `Keys.nodeEncodes_unique`), and every
  syntax relation of the spec reads one value from a tree. So each format's
  `denotes` is functional (`Keys.oak_denotes_unique`,
  `Keys.package_denotes_unique`, `Keys.epki_denotes_unique`,
  `Keys.ecKey_denotes_unique`).
* Every input that has no acceptable reading breaks a rule the format names
  (`Keys.oak_error_exists`, `Keys.package_error_exists`,
  `Keys.epki_error_exists`, `Keys.ecKey_error_exists`).
* Satisfiable. From those two facts, every format has a conforming decoder
  (`Keys.oakReceiver_satisfiable`, `Keys.packageReceiver_satisfiable`,
  `Keys.epkiReceiver_satisfiable`, `Keys.ecKeyReceiver_satisfiable`), and the
  RFC 8410 Section 10.3 private key is valid, generated and decoded by every
  conforming receiver; so is a package holding it, a stand-alone P-256
  ECPrivateKey and an EncryptedPrivateKeyInfo. A decoder that rejects
  everything conforms to none of the four receivers
  (`Keys.rejectAll_not_oakReceiver`, `Keys.rejectAll_not_packageReceiver`,
  `Keys.rejectAll_not_ecKeyReceiver`, `Keys.rejectAll_not_epkiReceiver`).
* Agreement with `rfc/asn1`: a DER encoding is a BER encoding
  (`Keys.nodeEncodes_der_ber`), the rule RFC 5958 Section 2 relies on
  ("BER [X.690], which also includes DER").
-/

namespace Keys

open Asn1Spec

/-! ## Base 128 -/

theorem base128_eq (n : Nat) :
    base128 n = if n < 128 then [n] else base128 (n / 128) ++ [n % 128] := by
  rw [base128]

theorem base128_lt : ∀ n, ∀ d ∈ base128 n, d < 128 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [base128_eq]
    split
    · simp; omega
    · intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | hd
      · exact ih (n / 128) (by omega) d hd
      · omega

theorem base128_value : ∀ n acc,
    (base128 n).foldl (fun a d => a * 128 + d) acc = acc * 128 ^ (base128 n).length + n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro acc
    rw [base128_eq]
    split
    · simp
    · rw [List.foldl_append, ih (n / 128) (by omega)]
      simp [List.length_append, Nat.pow_succ]
      have := Nat.div_add_mod n 128
      rw [Nat.add_mul, Nat.mul_assoc]
      omega

theorem base128_head : ∀ n, 1 ≤ n → ∃ d ds, base128 n = d :: ds ∧ 1 ≤ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [base128_eq]
    split
    · exact ⟨n, [], rfl, hn⟩
    · obtain ⟨d, ds, h, hd⟩ := ih (n / 128) (by omega) (by omega)
      exact ⟨d, ds ++ [n % 128], by rw [h]; rfl, hd⟩

theorem readTagNumber_mark : ∀ (ds : List Nat) (acc : Nat) (x : Bytes), ds ≠ [] →
    (∀ d ∈ ds, d < 128) →
    readTagNumber (markContinuation ds ++ x) acc =
      .ok (ds.foldl (fun a d => a * 128 + d) acc, x)
  | [], _, _, h, _ => absurd rfl h
  | [d], acc, x, _, hd => by
    have h1 : d < 128 := hd d (by simp)
    have h2 : (UInt8.ofNat d).toNat = d := by
      simp; omega
    simp only [markContinuation, List.cons_append, List.nil_append, readTagNumber, h2]
    have h3 : ¬ d ≥ 128 := by omega
    simp [h3, Nat.mod_eq_of_lt h1]
  | d :: e :: ds, acc, x, _, hd => by
    have h1 : d < 128 := hd d (by simp)
    have h2 : (UInt8.ofNat (d + 128)).toNat = d + 128 := by
      simp; omega
    simp only [markContinuation, List.cons_append, readTagNumber, h2]
    have h3 : d + 128 ≥ 128 := by omega
    simp only [h3, ite_true]
    have h4 : (d + 128) % 128 = d := by omega
    rw [h4]
    exact readTagNumber_mark (e :: ds) (acc * 128 + d) x (by simp)
      (fun y hy => hd y (List.mem_cons_of_mem _ hy))

/-! ## Identifier octets read back -/

theorem readIdentifier_identifierOctets (t : Tag) (c : Bool) (x : Bytes) :
    readIdentifier (identifierOctets t c ++ x) = .ok (t, c, x) := by
  obtain ⟨cls, n⟩ := t
  have hb : cls.bits < 4 := by cases cls <;> simp [TagClass.bits]
  have hcls : ∀ k, k < 4 → k = cls.bits → TagClass.ofBits k = cls := by
    intro k _ hk; subst hk; cases cls <;> rfl
  unfold identifierOctets
  by_cases hn : n ≤ 30
  · simp only [hn, ite_true, List.cons_append, List.nil_append, readIdentifier]
    have hv : (UInt8.ofNat (cls.bits * 64 + (if c = true then 32 else 0) + n)).toNat =
        cls.bits * 64 + (if c = true then 32 else 0) + n := by
      simp; split <;> omega
    simp only [hv]
    have hlt : (cls.bits * 64 + (if c = true then 32 else 0) + n) % 32 < 31 := by
      split <;> omega
    simp only [hlt, ite_true]
    have hmod : (cls.bits * 64 + (if c = true then 32 else 0) + n) % 32 = n := by
      split <;> omega
    have hdiv : (cls.bits * 64 + (if c = true then 32 else 0) + n) / 64 = cls.bits := by
      split <;> omega
    have hcon : ((cls.bits * 64 + (if c = true then 32 else 0) + n) / 32 % 2 == 1) = c := by
      cases c <;> simp <;> omega
    rw [hmod, hdiv, hcon, hcls cls.bits hb rfl]
  · simp only [hn, ite_false, List.cons_append, readIdentifier]
    have hv : (UInt8.ofNat (cls.bits * 64 + (if c = true then 32 else 0) + 31)).toNat =
        cls.bits * 64 + (if c = true then 32 else 0) + 31 := by
      simp; split <;> omega
    simp only [hv]
    have hlt : ¬ (cls.bits * 64 + (if c = true then 32 else 0) + 31) % 32 < 31 := by
      split <;> omega
    simp only [hlt, ite_false]
    obtain ⟨d, ds, hds, hd⟩ := base128_head n (by omega)
    have hall := base128_lt n
    rw [hds] at hall ⊢
    have hfirst : ∃ s rest, markContinuation (d :: ds) ++ x = s :: rest ∧ s.toNat % 128 = d := by
      cases ds with
      | nil =>
        refine ⟨UInt8.ofNat d, x, rfl, ?_⟩
        have : d < 128 := hall d (by simp)
        simp; omega
      | cons e es =>
        refine ⟨UInt8.ofNat (d + 128), markContinuation (e :: es) ++ x, rfl, ?_⟩
        have : d < 128 := hall d (by simp)
        simp; omega
    obtain ⟨s, rest, hsr, hs⟩ := hfirst
    rw [hsr]
    simp only
    have hne : ¬ s.toNat % 128 = 0 := by omega
    simp only [hne, ite_false]
    rw [← hsr, readTagNumber_mark (d :: ds) 0 x (by simp) hall]
    have hval := base128_value n 0
    rw [hds] at hval
    simp only [Nat.zero_mul, Nat.zero_add] at hval
    rw [hval]
    simp only [hn, ite_false]
    have hdiv : (cls.bits * 64 + (if c = true then 32 else 0) + 31) / 64 = cls.bits := by
      split <;> omega
    have hcon : ((cls.bits * 64 + (if c = true then 32 else 0) + 31) / 32 % 2 == 1) = c := by
      cases c <;> simp <;> omega
    rw [hdiv, hcon, hcls cls.bits hb rfl]

/-- Identifier octets are prefix-free and name one tag and form. -/
theorem identifierOctets_inj {t t' : Tag} {c c' : Bool} {x x' : Bytes}
    (h : identifierOctets t c ++ x = identifierOctets t' c' ++ x') :
    t = t' ∧ c = c' ∧ x = x' := by
  have h1 := readIdentifier_identifierOctets t c x
  rw [h, readIdentifier_identifierOctets] at h1
  cases h1
  exact ⟨rfl, rfl, rfl⟩

theorem identifierOctets_ne_nil (t : Tag) (c : Bool) : identifierOctets t c ≠ [] := by
  unfold identifierOctets; dsimp only; split <;> simp

/-- The first identifier octet is zero only for universal 0, primitive: the
end-of-contents octets of X.690 8.1.5. -/
theorem identifierOctets_head (t : Tag) (c : Bool) :
    ∃ y ys, identifierOctets t c = y :: ys ∧ (y = 0 → t = Tag.univ 0 ∧ c = false) := by
  obtain ⟨cls, n⟩ := t
  have hb : cls.bits < 4 := by cases cls <;> simp [TagClass.bits]
  unfold identifierOctets
  dsimp only
  split
  · refine ⟨_, [], rfl, ?_⟩
    intro h0
    have hv := congrArg UInt8.toNat h0
    have h1 : (UInt8.ofNat (cls.bits * 64 + (if c = true then 32 else 0) + n)).toNat =
        cls.bits * 64 + (if c = true then 32 else 0) + n := by
      simp; split <;> omega
    rw [h1] at hv
    simp only [UInt8.toNat_zero] at hv
    have hc : c = false := by
      cases c with
      | true => simp at hv
      | false => rfl
    subst hc
    have hn : n = 0 := by simp at hv; omega
    have hcls : cls.bits = 0 := by simp at hv; omega
    subst hn
    refine ⟨?_, rfl⟩
    cases cls <;> simp_all [TagClass.bits, Tag.univ]
  · refine ⟨_, _, rfl, ?_⟩
    intro h0
    have hv := congrArg UInt8.toNat h0
    have h1 : (UInt8.ofNat (cls.bits * 64 + (if c = true then 32 else 0) + 31)).toNat =
        cls.bits * 64 + (if c = true then 32 else 0) + 31 := by
      simp; split <;> omega
    rw [h1] at hv
    simp at hv

/-! ## BER: one tree per encoding -/

theorem berLength_unique {n n' : Nat} {l l' x x' : Bytes} (h : BerLength n l)
    (h' : BerLength n' l') (he : l ++ x = l' ++ x') : n = n' ∧ l = l' ∧ x = x' := by
  cases h with
  | short hn =>
    cases h' with
    | short hn' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      have := congrArg UInt8.toNat he.1
      simp at this
      have : n = n' := by omega
      subst this
      exact ⟨rfl, rfl, he.2⟩
    | long h1 h2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      have := congrArg UInt8.toNat he.1
      simp at this
      omega
  | long h1 h2 =>
    cases h' with
    | short hn' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      have := congrArg UInt8.toNat he.1
      simp at this
      omega
    | long h1' h2' =>
      rename_i bs bs'
      simp only [List.cons_append, List.cons.injEq] at he
      have hl := congrArg UInt8.toNat he.1
      simp at hl
      have hlen : bs.length = bs'.length := by omega
      obtain ⟨hb, hx⟩ := List.append_inj he.2 hlen
      subst hb
      exact ⟨rfl, rfl, hx⟩

theorem berLength_head {n : Nat} {l : Bytes} (h : BerLength n l) :
    ∃ y ys, l = y :: ys ∧ y ≠ 0x80 := by
  cases h with
  | short hn =>
    refine ⟨_, [], rfl, ?_⟩
    intro he
    have := congrArg UInt8.toNat he
    simp at this
    omega
  | long h1 h2 =>
    refine ⟨_, _, rfl, ?_⟩
    intro he
    have := congrArg UInt8.toNat he
    simp at this
    omega

theorem berNode_ne_nil {t : Node} {a : Bytes} (h : BerNode t a) : a ≠ [] := by
  cases h <;> simp [identifierOctets_ne_nil]

/-- A BER encoding of a well-formed tree does not start with a zero octet,
so it is never read as end-of-contents. -/
theorem berNode_head {t : Node} {a : Bytes} (h : BerNode t a) (hw : t.wf) :
    ∃ y ys, a = y :: ys ∧ y ≠ 0 := by
  cases h with
  | prim hl =>
    rename_i tg b l
    obtain ⟨y, ys, hy, hz⟩ := identifierOctets_head tg false
    refine ⟨y, ys ++ l ++ b, by simp [hy], ?_⟩
    intro h0
    exact hw (hz h0).1
  | consDefinite hs hl =>
    rename_i tg ch body l
    obtain ⟨y, ys, hy, hz⟩ := identifierOctets_head tg true
    refine ⟨y, ys ++ l ++ body, by simp [hy], ?_⟩
    intro h0
    exact absurd (hz h0).2 (by simp)
  | consIndefinite hs =>
    rename_i tg ch body
    obtain ⟨y, ys, hy, hz⟩ := identifierOctets_head tg true
    refine ⟨y, ys ++ [0x80] ++ body ++ [0, 0], by simp [hy], ?_⟩
    intro h0
    exact absurd (hz h0).2 (by simp)

/-- Uniqueness for encodings shorter than `m`. -/
def UniqBelow (m : Nat) : Prop :=
  ∀ t a t' a' x x', a.length < m → t.wf → t'.wf → BerNode t a → BerNode t' a' →
    a ++ x = a' ++ x' → t = t' ∧ a = a'

theorem berSeq_nil_inv {body : Bytes} (h : BerSeq [] body) : body = [] := by
  cases h; rfl

theorem berSeq_cons_inv {c : Node} {cs : List Node} {body : Bytes} (h : BerSeq (c :: cs) body) :
    ∃ a b, body = a ++ b ∧ BerNode c a ∧ BerSeq cs b := by
  cases h with
  | cons ha hb => exact ⟨_, _, rfl, ha, hb⟩

theorem berSeq_exact {m : Nat} (ih : UniqBelow m) :
    ∀ (ch ch' : List Node) (body : Bytes), body.length < m → Node.wfList ch → Node.wfList ch' →
      BerSeq ch body → BerSeq ch' body → ch = ch'
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h, h' => by
    have := berSeq_nil_inv h
    obtain ⟨a, b, hab, ha, _⟩ := berSeq_cons_inv h'
    subst this
    exact absurd (List.append_eq_nil_iff.mp hab.symm).1 (berNode_ne_nil ha)
  | _ :: _, [], _, _, _, _, h, h' => by
    have := berSeq_nil_inv h'
    obtain ⟨a, b, hab, ha, _⟩ := berSeq_cons_inv h
    subst this
    exact absurd (List.append_eq_nil_iff.mp hab.symm).1 (berNode_ne_nil ha)
  | c :: cs, c' :: cs', body, hlen, hw, hw', h, h' => by
    obtain ⟨a, b, rfl, ha, hb⟩ := berSeq_cons_inv h
    obtain ⟨a', b', he, ha', hb'⟩ := berSeq_cons_inv h'
    simp only [Node.wfList] at hw hw'
    have hlt : a.length < m := by simp at hlen; omega
    obtain ⟨rfl, rfl⟩ := ih c a c' a' b b' hlt hw.1 hw'.1 ha ha' he
    have hbb : b = b' := List.append_cancel_left he
    subst hbb
    rw [berSeq_exact ih cs cs' b (by simp at hlen; omega) hw.2 hw'.2 hb hb']

theorem berSeq_term {m : Nat} (ih : UniqBelow m) :
    ∀ (ch ch' : List Node) (body body' x x' : Bytes), body.length < m →
      Node.wfList ch → Node.wfList ch' → BerSeq ch body → BerSeq ch' body' →
      body ++ (0 :: 0 :: x) = body' ++ (0 :: 0 :: x') → ch = ch' ∧ body = body'
  | [], [], _, _, _, _, _, _, _, h, h', _ => by
    rw [berSeq_nil_inv h, berSeq_nil_inv h']; exact ⟨rfl, rfl⟩
  | [], c' :: cs', _, _, _, _, _, _, hw', h, h', he => by
    rw [berSeq_nil_inv h] at he
    obtain ⟨a, b, rfl, ha, _⟩ := berSeq_cons_inv h'
    simp only [Node.wfList] at hw'
    obtain ⟨y, ys, rfl, hy⟩ := berNode_head ha hw'.1
    simp at he
    exact absurd he.1.symm hy
  | c :: cs, [], _, _, _, _, _, hw, _, h, h', he => by
    rw [berSeq_nil_inv h'] at he
    obtain ⟨a, b, rfl, ha, _⟩ := berSeq_cons_inv h
    simp only [Node.wfList] at hw
    obtain ⟨y, ys, rfl, hy⟩ := berNode_head ha hw.1
    simp at he
    exact absurd he.1 hy
  | c :: cs, c' :: cs', body, body', x, x', hlen, hw, hw', h, h', he => by
    obtain ⟨a, b, rfl, ha, hb⟩ := berSeq_cons_inv h
    obtain ⟨a', b', rfl, ha', hb'⟩ := berSeq_cons_inv h'
    simp only [Node.wfList] at hw hw'
    have hlt : a.length < m := by simp at hlen; omega
    simp only [List.append_assoc] at he
    obtain ⟨rfl, rfl⟩ := ih c a c' a' _ _ hlt hw.1 hw'.1 ha ha' he
    have he2 := List.append_cancel_left he
    obtain ⟨h1, h2⟩ := berSeq_term ih cs cs' b b' x x' (by simp at hlen; omega) hw.2 hw'.2
      hb hb' he2
    subst h1; subst h2
    exact ⟨rfl, rfl⟩

theorem uniqBelow : ∀ m, UniqBelow m
  | 0 => by intro _ _ _ _ _ _ h; simp at h
  | m + 1 => by
    have ih := uniqBelow m
    intro t a t' a' x x' hlen hw hw' h h' he
    cases h with
    | prim hl =>
      rename_i tg b l
      cases h' with
      | prim hl' =>
        rename_i tg' b' l'
        simp only [List.append_assoc] at he
        obtain ⟨rfl, -, he⟩ := identifierOctets_inj he
        obtain ⟨hn, hll, hx⟩ := berLength_unique hl hl' he
        subst hll
        obtain ⟨rfl, -⟩ := List.append_inj hx hn
        exact ⟨rfl, rfl⟩
      | consDefinite _ _ =>
        simp only [List.append_assoc] at he
        exact absurd (identifierOctets_inj he).2.1 (by simp)
      | consIndefinite _ =>
        simp only [List.append_assoc] at he
        exact absurd (identifierOctets_inj he).2.1 (by simp)
    | consDefinite hs hl =>
      rename_i tg ch body l
      cases h' with
      | prim _ =>
        simp only [List.append_assoc] at he
        exact absurd (identifierOctets_inj he).2.1 (by simp)
      | consDefinite hs' hl' =>
        rename_i tg' ch' body' l'
        simp only [List.append_assoc] at he
        obtain ⟨rfl, -, he⟩ := identifierOctets_inj he
        obtain ⟨hn, hll, hx⟩ := berLength_unique hl hl' he
        subst hll
        obtain ⟨rfl, -⟩ := List.append_inj hx hn
        simp only [Node.wf] at hw hw'
        have := berSeq_exact ih ch ch' body (by have := List.length_pos_iff.mpr (identifierOctets_ne_nil tg true); simp at hlen; omega) hw.2 hw'.2 hs hs'
        subst this
        exact ⟨rfl, rfl⟩
      | consIndefinite _ =>
        simp only [List.append_assoc] at he
        obtain ⟨-, -, he⟩ := identifierOctets_inj he
        obtain ⟨y, ys, rfl, hy⟩ := berLength_head hl
        simp at he
        exact absurd he.1 hy
    | consIndefinite hs =>
      rename_i tg ch body
      cases h' with
      | prim _ =>
        simp only [List.append_assoc] at he
        exact absurd (identifierOctets_inj he).2.1 (by simp)
      | consDefinite _ hl' =>
        simp only [List.append_assoc] at he
        obtain ⟨-, -, he⟩ := identifierOctets_inj he
        obtain ⟨y, ys, rfl, hy⟩ := berLength_head hl'
        simp at he
        exact absurd he.1.symm hy
      | consIndefinite hs' =>
        rename_i tg' ch' body'
        simp only [List.append_assoc] at he
        obtain ⟨rfl, -, he⟩ := identifierOctets_inj he
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at he
        simp only [Node.wf] at hw hw'
        obtain ⟨rfl, rfl⟩ := berSeq_term ih ch ch' body body' x x'
          (by have := List.length_pos_iff.mpr (identifierOctets_ne_nil tg true); simp at hlen; omega) hw.2 hw'.2 hs hs' he
        exact ⟨rfl, rfl⟩

/-- X.690 clause 8: a BER encoding of a well-formed tree, followed by any
octets, determines the tree and where its encoding ends. -/
theorem berNode_unique {t t' : Node} {a a' x x' : Bytes} (hw : t.wf) (hw' : t'.wf)
    (h : BerNode t a) (h' : BerNode t' a') (he : a ++ x = a' ++ x') : t = t' ∧ a = a' :=
  uniqBelow (a.length + 1) t a t' a' x x' (by omega) hw hw' h h' he

/-! ## DER is BER -/

theorem base256_eq (n : Nat) :
    base256 n = if n < 256 then [n] else base256 (n / 256) ++ [n % 256] := by
  rw [base256]

theorem base256_lt : ∀ n, ∀ d ∈ base256 n, d < 256 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [base256_eq]
    split
    · simp; omega
    · intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | hd
      · exact ih (n / 256) (by omega) d hd
      · omega

theorem base256_ne_nil (n : Nat) : base256 n ≠ [] := by
  rw [base256_eq]; split <;> simp

theorem bigEndian_base256 : ∀ n, bigEndian ((base256 n).map UInt8.ofNat) = n := by
  have key : ∀ n acc, ((base256 n).map UInt8.ofNat).foldl (fun a b => a * 256 + b.toNat) acc =
      acc * 256 ^ (base256 n).length + n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro acc
      rw [base256_eq]
      split
      · simp; omega
      · rw [List.map_append, List.foldl_append, ih (n / 256) (by omega)]
        simp [List.length_append, Nat.pow_succ]
        have := Nat.div_add_mod n 256
        rw [Nat.add_mul, Nat.mul_assoc]
        omega
  intro n
  simp only [bigEndian]
  rw [key]; simp

theorem berLength_lengthOctets {n : Nat} (h : LengthEncodable n) :
    BerLength n (lengthOctets n) := by
  unfold lengthOctets
  split
  · exact BerLength.short (by omega)
  · have hne := base256_ne_nil n
    have hb := BerLength.long (bs := (base256 n).map UInt8.ofNat)
      (by simp; exact List.length_pos_iff.mpr hne) (by simpa [LengthEncodable] using h)
    rw [bigEndian_base256] at hb
    simpa using hb

mutual
theorem berNode_of_der : ∀ t : Node, LengthsOk t → BerNode t t.encode
  | .prim tg c, h => by
    cases h with
    | prim hl =>
      simp only [Node.encode]
      exact BerNode.prim (berLength_lengthOctets hl)
  | .cons tg cs, h => by
    cases h with
    | cons hl hcs =>
      simp only [Node.encode]
      exact BerNode.consDefinite (berSeq_of_der cs hcs) (berLength_lengthOctets hl)
theorem berSeq_of_der : ∀ cs : List Node, (∀ x ∈ cs, LengthsOk x) → BerSeq cs (Node.encodeAll cs)
  | [], _ => by simp only [Node.encodeAll]; exact BerSeq.nil
  | c :: cs, h => by
    simp only [Node.encodeAll]
    exact BerSeq.cons (berNode_of_der c (h c (by simp)))
      (berSeq_of_der cs (fun x hx => h x (List.mem_cons_of_mem _ hx)))
end

/-- Agreement with `rfc/asn1`: a DER encoding (`Asn1ProtoSpec`'s
`Node.encode` with `LengthsOk`) is a BER encoding (`Asn1Ber`'s `BerNode`).
This is what RFC 5958 Section 2 relies on: receivers "MUST support BER
[X.690], which also includes DER [X.690]". -/
theorem nodeEncodes_der_ber {t : Node} {b : Bytes} (h : NodeEncodes .der t b) :
    NodeEncodes .ber t b := by
  obtain ⟨hw, hl, rfl⟩ := h
  exact ⟨hw, berNode_of_der t hl⟩

/-- One tree per encoding, under either rule set. -/
theorem nodeEncodes_unique {r : Rules} {t t' : Node} {b : Bytes}
    (h : NodeEncodes r t b) (h' : NodeEncodes r t' b) : t = t' := by
  cases r with
  | ber =>
    exact (berNode_unique h.1 h'.1 h.2 h'.2 (x := []) (x' := []) rfl).1
  | der =>
    have h1 := nodeEncodes_der_ber h
    have h2 := nodeEncodes_der_ber h'
    exact (berNode_unique h1.1 h2.1 h1.2 h2.2 (x := []) (x' := []) rfl).1


/-! ## Contents read one way -/

theorem intNode_fun {c : TagClass} {n : Nat} {t : Node} {i i' : Int}
    (h : IntNode c n t i) (h' : IntNode c n t i') : i = i' := by
  obtain ⟨b, rfl, -, rfl⟩ := h
  obtain ⟨b', he, -, rfl⟩ := h'
  cases he; rfl

theorem cont_prefix : ∀ (i i' : Bytes) (l l' : UInt8) (x y : Bytes), l.toNat < 128 →
    l'.toNat < 128 → (∀ z ∈ i, z.toNat ≥ 128) → (∀ z ∈ i', z.toNat ≥ 128) →
    i ++ l :: x = i' ++ l' :: y → i = i' ∧ l = l' ∧ x = y
  | [], [], _, _, _, _, _, _, _, _, he => by
    simp at he; exact ⟨rfl, he.1, he.2⟩
  | [], a :: _, _, _, _, _, hl, _, _, hi', he => by
    simp at he
    have := hi' a (by simp)
    rw [← he.1] at this; omega
  | a :: _, [], _, _, _, _, _, hl', hi, _, he => by
    simp at he
    have := hi a (by simp)
    rw [he.1] at this; omega
  | a :: as, a' :: as', l, l', x, y, hl, hl', hi, hi', he => by
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨h1, h2, h3⟩ := cont_prefix as as' l l' x y hl hl'
      (fun z hz => hi z (List.mem_cons_of_mem _ hz)) (fun z hz => hi' z (List.mem_cons_of_mem _ hz))
      he.2
    rw [he.1, h1]
    exact ⟨rfl, h2, h3⟩

/-- A subidentifier ends at its first octet with bit 8 clear (X.690 8.19.2). -/
theorem subid_prefix {g h x y : Bytes} (hg : SubidGroup g) (hh : SubidGroup h)
    (he : g ++ x = h ++ y) : g = h ∧ x = y := by
  obtain ⟨i, l, rfl, hl, hi, -⟩ := hg
  obtain ⟨i', l', rfl, hl', hi', -⟩ := hh
  simp only [List.append_assoc, List.singleton_append] at he
  obtain ⟨rfl, rfl, rfl⟩ := cont_prefix i i' l l' x y hl hl' hi hi' he
  exact ⟨rfl, rfl⟩

theorem subidGroup_ne_nil {g : Bytes} (h : SubidGroup g) : g ≠ [] := by
  obtain ⟨i, l, rfl, -⟩ := h; simp

theorem subid_split : ∀ (gs hs : List Bytes), (∀ x ∈ gs, SubidGroup x) → (∀ x ∈ hs, SubidGroup x) →
    gs.flatten = hs.flatten → gs = hs
  | [], [], _, _, _ => rfl
  | [], h :: _, _, hh, he => by
    simp at he
    exact absurd he.1 (subidGroup_ne_nil (hh h (by simp)))
  | g :: _, [], hg, _, he => by
    simp at he
    exact absurd he.1 (subidGroup_ne_nil (hg g (by simp)))
  | g :: gs, h :: hs, hg, hh, he => by
    simp only [List.flatten_cons] at he
    obtain ⟨h1, h2⟩ := subid_prefix (hg g (by simp)) (hh h (by simp)) he
    rw [h1, subid_split gs hs (fun x hx => hg x (List.mem_cons_of_mem _ hx))
      (fun x hx => hh x (List.mem_cons_of_mem _ hx)) h2]

theorem oidContent_fun {c : Bytes} {a a' : List Nat} (h : OidContent c a) (h' : OidContent c a') :
    a = a' := by
  obtain ⟨g, gs, rfl, hg, rfl⟩ := h
  obtain ⟨g', gs', he, hg', rfl⟩ := h'
  have := subid_split (g :: gs) (g' :: gs') hg hg' he
  cases this; rfl

theorem oidNode_fun {t : Node} {o o' : Oid} (h : OidNode t o) (h' : OidNode t o') : o = o' := by
  obtain ⟨-, c, rfl, hc⟩ := h
  obtain ⟨-, c', he, hc'⟩ := h'
  cases he
  cases o; cases o'
  simp only [Oid.mk.injEq]
  exact oidContent_fun hc hc'

mutual
theorem octetStr_fun : ∀ (t : Node) {r : Rules} {c : TagClass} {n : Nat} {v v' : Bytes},
    OctetStr r c n t v → OctetStr r c n t v' → v = v'
  | .prim _ _, _, _, _, _, _, h, h' => by cases h; cases h'; rfl
  | .cons _ segs, _, _, _, _, _, h, h' => by
    cases h with
    | cons _ hs =>
      cases h' with
      | cons _ hs' => exact octetSegs_fun segs hs hs'
theorem octetSegs_fun : ∀ (segs : List Node) {v v' : Bytes},
    OctetSegs segs v → OctetSegs segs v' → v = v'
  | [], _, _, h, h' => by cases h; cases h'; rfl
  | t :: ts, _, _, h, h' => by
    cases h with
    | cons ha hb =>
      cases h' with
      | cons ha' hb' =>
        rw [octetStr_fun t ha ha', octetSegs_fun ts hb hb']
end

theorem bitContent_fun {r : Rules} {b : Bytes} {v v' : List Bool}
    (h : BitContent r b v) (h' : BitContent r b v') : v = v' := by
  cases r with
  | der =>
    obtain ⟨u, rest, rfl, -, -, -, rfl, -⟩ := h
    obtain ⟨u', rest', he, -, -, -, rfl, -⟩ := h'
    cases he; rfl
  | ber =>
    obtain ⟨u, rest, rfl, -, -, rfl⟩ := h
    obtain ⟨u', rest', he, -, -, rfl⟩ := h'
    cases he; rfl

mutual
theorem bitStr_fun : ∀ (t : Node) {r : Rules} {c : TagClass} {n : Nat} {v v' : List Bool},
    BitStr r c n t v → BitStr r c n t v' → v = v'
  | .prim _ _, _, _, _, _, _, h, h' => by
    cases h with
    | prim hb => cases h' with
      | prim hb' => exact bitContent_fun hb hb'
  | .cons _ segs, _, _, _, _, _, h, h' => by
    cases h with
    | cons _ hs =>
      cases h' with
      | cons _ hs' => exact bitSegs_fun segs hs hs'
theorem bitSegs_fun : ∀ (segs : List Node) {v v' : List Bool},
    BitSegs segs v → BitSegs segs v' → v = v'
  | [], _, _, h, h' => by cases h; cases h'; rfl
  | [t], _, _, h, h' => by
    cases h with
    | last ha => cases h' with
      | last ha' => exact bitStr_fun t ha ha'
  | t :: t' :: ts, _, _, h, h' => by
    cases h with
    | cons ha _ hb =>
      cases h' with
      | cons ha' _ hb' =>
        rw [bitStr_fun t ha ha', bitSegs_fun (t' :: ts) hb hb']
end

theorem octetStr_tag {r : Rules} {c : TagClass} {n : Nat} {t : Node} {v : Bytes}
    (h : OctetStr r c n t v) : t.tag = ⟨c, n⟩ := by
  cases h <;> rfl

theorem bitStr_tag {r : Rules} {c : TagClass} {n : Nat} {t : Node} {v : List Bool}
    (h : BitStr r c n t v) : t.tag = ⟨c, n⟩ := by
  cases h <;> rfl

/-! ## OBJECT IDENTIFIER contents a sender writes -/

theorem readBack_mark : ∀ (ds : List Nat), (∀ d ∈ ds, d < 128) →
    base128Value (markContinuation ds) = ds.foldl (fun a d => a * 128 + d) 0 := by
  have key : ∀ (ds : List Nat) (acc : Nat), (∀ d ∈ ds, d < 128) →
      (markContinuation ds).foldl (fun acc b => acc * 128 + b.toNat % 128) acc =
        ds.foldl (fun a d => a * 128 + d) acc := by
    intro ds
    induction ds with
    | nil => intro acc _; rfl
    | cons d ds ih =>
      intro acc hd
      have h1 : d < 128 := hd d (by simp)
      cases ds with
      | nil =>
        simp [markContinuation]; omega
      | cons e es =>
        simp only [markContinuation, List.foldl_cons]
        have : (UInt8.ofNat (d + 128)).toNat % 128 = d := by simp; omega
        rw [this]
        exact ih _ (fun y hy => hd y (List.mem_cons_of_mem _ hy))
  intro ds hd
  exact key ds 0 hd

theorem subidGroup_mark (n : Nat) : SubidGroup (markContinuation (base128 n)) := by
  have hlt := base128_lt n
  have hhead : ∃ d ds, base128 n = d :: ds ∧ (ds ≠ [] → 1 ≤ d) := by
    by_cases hn : 1 ≤ n
    · obtain ⟨d, ds, h, hd⟩ := base128_head n hn
      exact ⟨d, ds, h, fun _ => hd⟩
    · have : n = 0 := by omega
      subst this
      exact ⟨0, [], by rw [base128_eq]; simp, fun h => absurd rfl h⟩
  obtain ⟨d, ds, hds, hd⟩ := hhead
  rw [hds] at hlt ⊢
  -- every octet but the last has bit 8 set
  have shape : ∀ (ds : List Nat) (d : Nat), (∀ x ∈ d :: ds, x < 128) →
      ∃ init last, markContinuation (d :: ds) = init ++ [last] ∧ last.toNat < 128 ∧
        (∀ x ∈ init, x.toNat ≥ 128) := by
    intro ds
    induction ds with
    | nil =>
      intro d hd
      refine ⟨[], UInt8.ofNat d, rfl, ?_, by simp⟩
      have := hd d (by simp); simp; omega
    | cons e es ih =>
      intro d hd
      obtain ⟨init, last, h1, h2, h3⟩ := ih e (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      refine ⟨UInt8.ofNat (d + 128) :: init, last, ?_, h2, ?_⟩
      · simp only [markContinuation, h1, List.cons_append]
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · have := hd d (by simp); simp; omega
        · exact h3 x hx
  obtain ⟨init, last, h1, h2, h3⟩ := shape ds d hlt
  refine ⟨init, last, h1, h2, h3, ?_⟩
  intro h hh
  have hd0 := hlt d (by simp)
  cases ds with
  | nil =>
    simp [markContinuation] at hh
    rw [← hh]; simp; omega
  | cons e es =>
    simp [markContinuation] at hh
    have := hd (by simp)
    rw [← hh]; simp; omega

theorem value_mark (n : Nat) : base128Value (markContinuation (base128 n)) = n := by
  rw [readBack_mark _ (base128_lt n), base128_value n 0]; simp

theorem firstArcs_valid {x y : Nat} (hx : x ≤ 2) (hy : x < 2 → y ≤ 39) :
    firstArcs (40 * x + y) = [x, y] := by
  unfold firstArcs
  have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases this with rfl | rfl | rfl
  · have := hy (by omega)
    split_ifs <;> simp_all <;> omega
  · have := hy (by omega)
    split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega

/-- The contents a sender writes for a valid OBJECT IDENTIFIER (`Oid.content`)
are contents of that OBJECT IDENTIFIER (X.690 8.19). -/
theorem oidContent_content (o : Oid) (hv : o.valid) : OidContent o.content o.arcs := by
  obtain ⟨arcs⟩ := o
  unfold Oid.valid at hv
  unfold Oid.content
  simp only at hv ⊢
  match arcs, hv with
  | x :: y :: rest, hv =>
    refine ⟨markContinuation (base128 (40 * x + y)),
      rest.map (fun a => markContinuation (base128 a)), ?_, ?_, ?_⟩
    · simp [List.flatMap_def]
    · intro g hg
      simp only [List.mem_cons, List.mem_map] at hg
      rcases hg with rfl | ⟨a, -, rfl⟩
      · exact subidGroup_mark _
      · exact subidGroup_mark _
    · rw [value_mark, firstArcs_valid hv.1 hv.2]
      simp [Function.comp_def, value_mark]

theorem foldl128_acc : ∀ (ds : List Nat) (acc : Nat),
    ds.foldl (fun a d => a * 128 + d) acc = acc * 128 ^ ds.length + ds.foldl (fun a d => a * 128 + d) 0
  | [], acc => by simp
  | d :: ds, acc => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl128_acc ds (acc * 128 + d), foldl128_acc ds (0 * 128 + d), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul]
    rw [Nat.mul_assoc, Nat.mul_comm 128 (128 ^ ds.length)]
    omega

theorem foldl128_pos {d : Nat} {ds : List Nat} (hd : 1 ≤ d) :
    1 ≤ (d :: ds).foldl (fun a d => a * 128 + d) 0 := by
  simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  rw [foldl128_acc]
  have : 1 ≤ 128 ^ ds.length := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ d * 128 ^ ds.length := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rcases Nat.mul_eq_zero.mp h with h | h <;> omega)
  omega

/-- Base-128 digits with no leading zero digit are the digits of their value. -/
theorem base128_foldl : ∀ (n : Nat) (ds : List Nat), ds.length = n → ds ≠ [] →
    (∀ d ∈ ds, d < 128) → (∀ d e es, ds = d :: e :: es → 1 ≤ d) →
    base128 (ds.foldl (fun a d => a * 128 + d) 0) = ds := by
  intro n
  induction n with
  | zero => intro ds hl hne; exact absurd (List.eq_nil_of_length_eq_zero hl) hne
  | succ n ih =>
    intro ds hl hne hlt hhead
    obtain ⟨ds0, d, rfl⟩ := List.eq_nil_or_concat ds |>.resolve_left hne
    simp only [List.concat_eq_append] at *
    have hd : d < 128 := hlt d (by simp)
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    cases ds0 with
    | nil => rw [base128_eq]; simp; omega
    | cons d0 ds1 =>
      have hd0 : 1 ≤ d0 := by
        cases ds1 with
        | nil => exact hhead d0 d [] (by simp)
        | cons e es => exact hhead d0 e (es ++ [d]) (by simp)
      have hpos := foldl128_pos (ds := ds1) hd0
      rw [base128_eq]
      have hge : ¬ ((d0 :: ds1).foldl (fun a d => a * 128 + d) 0 * 128 + d < 128) := by
        have : 128 ≤ (d0 :: ds1).foldl (fun a d => a * 128 + d) 0 * 128 := by omega
        omega
      simp only [hge, ite_false]
      have h1 : ((d0 :: ds1).foldl (fun a d => a * 128 + d) 0 * 128 + d) / 128 =
          (d0 :: ds1).foldl (fun a d => a * 128 + d) 0 := by omega
      have h2 : ((d0 :: ds1).foldl (fun a d => a * 128 + d) 0 * 128 + d) % 128 = d := by omega
      rw [h1, h2, ih (d0 :: ds1) (by simp at hl ⊢; omega) (by simp)
        (fun x hx => hlt x (by simp at hx ⊢; tauto))
        (fun a e es h => by
          simp only [List.cons.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact hd0)]

/-- X.690 8.19.2: a subidentifier "in the fewest possible octets" is the
sender's coding of its value. -/
theorem subidGroup_canonical {g : Bytes} (h : SubidGroup g) :
    markContinuation (base128 (base128Value g)) = g := by
  obtain ⟨i, l, rfl, hl, hi, hh⟩ := h
  have hmark : ∀ (i : Bytes), (∀ z ∈ i, z.toNat ≥ 128) →
      markContinuation ((i ++ [l]).map (fun b => b.toNat % 128)) = i ++ [l] := by
    intro i
    induction i with
    | nil =>
      intro _
      simp only [List.nil_append, List.map_cons, List.map_nil, markContinuation]
      congr 1
      apply UInt8.toNat.inj
      simp; omega
    | cons a as ih =>
      intro ha
      have h1 := ha a (by simp)
      have h2 := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      cases as with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil,
          markContinuation]
        simp only [List.nil_append, List.map_cons, List.map_nil, markContinuation] at h2
        rw [h2]
        congr 1
        apply UInt8.toNat.inj
        have := a.toNat_lt
        simp; omega
      | cons b bs =>
        simp only [List.cons_append, List.map_cons, markContinuation] at h2 ⊢
        rw [h2]
        congr 1
        apply UInt8.toNat.inj
        have := a.toNat_lt
        simp; omega
  have hval : base128Value (i ++ [l]) =
      ((i ++ [l]).map (fun b => b.toNat % 128)).foldl (fun a d => a * 128 + d) 0 := by
    unfold base128Value
    rw [List.foldl_map]
  rw [hval, base128_foldl _ _ rfl (by simp) (by
      intro d hd
      simp only [List.mem_map] at hd
      obtain ⟨b, -, rfl⟩ := hd
      omega) ?_, hmark i hi]
  intro d e es hds
  cases i with
  | nil => simp at hds
  | cons a as =>
    simp only [List.cons_append, List.map_cons, List.cons.injEq] at hds
    obtain ⟨rfl, -⟩ := hds
    have h1 := hi a (by simp)
    have h2 := hh a (by simp)
    have := a.toNat_lt
    omega

/-- The contents octets of a valid OBJECT IDENTIFIER are the ones the sender
writes: DER and BER admit one coding (X.690 8.19.2 "fewest possible octets"). -/
theorem oidContent_canonical {c : Bytes} {arcs : List Nat} (h : OidContent c arcs) :
    c = Oid.content ⟨arcs⟩ := by
  obtain ⟨g, gs, rfl, hg, rfl⟩ := h
  have hfirst : ∃ x y, firstArcs (base128Value g) = [x, y] ∧ 40 * x + y = base128Value g := by
    unfold firstArcs
    split_ifs
    · exact ⟨0, _, rfl, by omega⟩
    · exact ⟨1, _, rfl, by omega⟩
    · exact ⟨2, _, rfl, by omega⟩
  obtain ⟨x, y, hxy, hv⟩ := hfirst
  unfold Oid.content
  rw [hxy]
  simp only [List.cons_append, List.nil_append]
  rw [hv, subidGroup_canonical (hg g (by simp)), List.flatten_cons]
  congr 1
  rw [List.flatMap_def, List.map_map]
  congr 1
  refine (List.map_id gs).symm.trans ?_
  apply List.map_congr_left
  intro a ha
  exact (subidGroup_canonical (hg a (List.mem_cons_of_mem _ ha))).symm
end Keys

namespace Keys

open Asn1Spec

/-! ## Named curves -/

theorem curve_oid_valid (c : Curve) : c.oid.valid := by
  cases c <;> simp [Curve.oid, Oid.valid]

theorem curveOfParams_content (c : Curve) :
    curveOfParams (some (.prim (Tag.univ 6) c.oid.content)) = some c := by
  cases c <;> decide +kernel

/-- `curveOfParams` names exactly the in-scope curves whose OBJECT IDENTIFIER
the parameters carry (RFC 5480 Section 2.1.1, namedCurve). -/
theorem curveOfParams_of_oid {p : Node} {c : Curve} (h : OidNode p c.oid) :
    curveOfParams (some p) = some c := by
  obtain ⟨-, cc, rfl, hc⟩ := h
  have := oidContent_canonical hc
  rw [this]
  exact curveOfParams_content c

theorem curveOfParams_some {params : Option Node} {c : Curve} (h : curveOfParams params = some c) :
    ∃ p, params = some p ∧ OidNode p c.oid := by
  match params, h with
  | some (.prim ⟨.universal, 6⟩ b), h =>
    simp only [curveOfParams] at h
    have hm := List.find?_some h
    have hb : c.oid.content = b := by simpa using hm
    subst hb
    exact ⟨_, rfl, curve_oid_valid c, _, rfl, oidContent_content c.oid (curve_oid_valid c)⟩

theorem otherNamedCurve_none {params : Option Node} (h : OtherNamedCurve params) :
    curveOfParams params = none := by
  obtain ⟨p, o, rfl, ho, hne⟩ := h
  cases hc : curveOfParams (some p) with
  | none => rfl
  | some c =>
    obtain ⟨p', hp', hc'⟩ := curveOfParams_some hc
    cases hp'
    exact absurd (oidNode_fun ho hc') (hne c)

/-! ## Each syntax relation reads one value from a tree -/

theorem forall2_fun {α β : Type} {R : α → β → Prop} (hR : ∀ a b b', R a b → R a b' → b = b') :
    ∀ {l : List α} {m m' : List β}, List.Forall₂ R l m → List.Forall₂ R l m' → m = m'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 h2, .cons h1' h2' => by
    rw [hR _ _ _ h1 h1', forall2_fun hR h2 h2']

/-- A list of at most one component with property `P`, followed by
components without it, splits one way. -/
theorem opt_unique (P : Node → Prop) {a a' rest rest' : List Node}
    (ha : a.length ≤ 1) (hP : ∀ x ∈ a, P x) (ha' : a'.length ≤ 1) (hP' : ∀ x ∈ a', P x)
    (hr : ∀ y ∈ rest, ¬ P y) (hr' : ∀ y ∈ rest', ¬ P y) (he : a ++ rest = a' ++ rest') :
    a = a' ∧ rest = rest' := by
  match a, a', ha, ha' with
  | [], [], _, _ => exact ⟨rfl, he⟩
  | [], [x'], _, _ =>
    simp at he; subst he
    exact absurd (hP' x' (by simp)) (hr x' (by simp))
  | [x], [], _, _ =>
    simp at he; subst he
    exact absurd (hP x (by simp)) (hr' x (by simp))
  | [x], [x'], _, _ =>
    simp at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, rfl⟩

theorem algIdTlv_fun {t : Node} {a a' : AlgId} (h : AlgIdTlv t a) (h' : AlgIdTlv t a') : a = a' := by
  obtain ⟨alg, params⟩ := a
  obtain ⟨alg', params'⟩ := a'
  obtain ⟨ot, rest, rfl, ho, hp⟩ := h
  obtain ⟨ot', rest', he, ho', hp'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  have := oidNode_fun ho ho'
  subst this
  simp only [AlgId.mk.injEq, true_and]
  rcases hp with ⟨rfl, rfl⟩ | ⟨p, rfl, rfl⟩ <;> rcases hp' with ⟨h1, rfl⟩ | ⟨p', h1, rfl⟩
  · rfl
  · simp at h1
  · simp at h1
  · simp at h1; rw [h1]

theorem attributeTlv_fun {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node}
    {a a' : Attribute} (h : AttributeTlv r reg t a) (h' : AttributeTlv r reg t a') : a = a' := by
  obtain ⟨ty, vs⟩ := a
  obtain ⟨ty', vs'⟩ := a'
  obtain ⟨ot, rfl, ho, -, -⟩ := h
  obtain ⟨ot', he, ho', -, -⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only at ho ho'
  rw [oidNode_fun ho ho']

theorem attributesTlv_fun {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node}
    {as as' : List Attribute} (h : AttributesTlv r reg t as) (h' : AttributesTlv r reg t as') :
    as = as' := by
  obtain ⟨ts, rfl, hf, -⟩ := h
  obtain ⟨ts', he, hf', -⟩ := h'
  simp only [Node.cons.injEq, true_and] at he
  subst he
  exact forall2_fun (R := AttributeTlv r reg) (fun _ _ _ h1 h2 => attributeTlv_fun h1 h2) hf hf'

theorem attributesTlv_tag {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node}
    {as : List Attribute} (h : AttributesTlv r reg t as) : t.tag = ⟨.contextSpecific, 0⟩ := by
  obtain ⟨ts, rfl, -⟩ := h; rfl

theorem attrPart_shape {r : Rules} {reg : Charsets.Iso2022.Register} {part : List Node}
    {atts : Option (List Attribute)}
    (h : match atts with
      | none => part = []
      | some as => ∃ x, part = [x] ∧ AttributesTlv r reg x as) :
    part.length ≤ 1 ∧ ∀ x ∈ part, x.tag = ⟨.contextSpecific, 0⟩ := by
  cases atts with
  | none => simp only at h; subst h; simp
  | some as =>
    simp only at h
    obtain ⟨x, rfl, hx⟩ := h
    simp [attributesTlv_tag hx]

theorem pubPart_shape {r : Rules} {c : TagClass} {n : Nat} {part : List Node}
    {pk : Option (List Bool)}
    (h : match pk with
      | none => part = []
      | some bits => ∃ x, part = [x] ∧ BitStr r c n x bits) :
    part.length ≤ 1 ∧ ∀ x ∈ part, x.tag = ⟨c, n⟩ := by
  cases pk with
  | none => simp only at h; subst h; simp
  | some bits =>
    simp only at h
    obtain ⟨x, rfl, hx⟩ := h
    simp [bitStr_tag hx]

theorem oakTlv_fun {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node} {k k' : RawOak}
    (h : OakTlv r reg t k) (h' : OakTlv r reg t k') : k = k' := by
  obtain ⟨ver, alg, priv, atts, pub, ext⟩ := k
  obtain ⟨ver', alg', priv', atts', pub', ext'⟩ := k'
  obtain ⟨vt, at_, pt, rest, rfl, hv, ha, -, hp, ap, pp, hrest, hatt, hpub, hext⟩ := h
  obtain ⟨vt', at', pt', rest', he, hv', ha', -, hp', ap', pp', hrest', hatt', hpub', hext'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  simp only at hv ha hp hrest hatt hpub hext hv' ha' hp' hrest' hatt' hpub' hext'
  have e1 := intNode_fun hv hv'
  have e2 := algIdTlv_fun ha ha'
  have e3 := octetStr_fun _ hp hp'
  subst e1 e2 e3
  rw [hrest] at hrest'
  obtain ⟨l1, t1⟩ := attrPart_shape hatt
  obtain ⟨l1', t1'⟩ := attrPart_shape hatt'
  obtain ⟨l2, t2⟩ := pubPart_shape hpub
  obtain ⟨l2', t2'⟩ := pubPart_shape hpub'
  have notAttr : ∀ (p e : List Node), (∀ x ∈ p, x.tag = ⟨.contextSpecific, 1⟩) →
      (∀ x ∈ e, ¬ x.HasTag .contextSpecific 0 ∧ ¬ x.HasTag .contextSpecific 1 ∧ x.intrinsic r reg) →
      ∀ y ∈ p ++ e, ¬ y.tag = ⟨.contextSpecific, 0⟩ := by
    intro p e hp he y hy
    rcases List.mem_append.mp hy with hy | hy
    · rw [hp y hy]; simp
    · exact (he y hy).1
  obtain ⟨rfl, hr2⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 0⟩) l1 t1 l1' t1'
    (notAttr pp ext t2 hext) (notAttr pp' ext' t2' hext') (by simpa [List.append_assoc] using hrest')
  obtain ⟨rfl, rfl⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 1⟩) l2 t2 l2' t2'
    (fun y hy => (hext y hy).2.1) (fun y hy => (hext' y hy).2.1) hr2
  have ea : atts = atts' := by
    cases atts <;> cases atts' <;> simp only at hatt hatt'
    · rfl
    · obtain ⟨x, rfl, -⟩ := hatt'; simp at hatt
    · obtain ⟨x, rfl, -⟩ := hatt; simp at hatt'
    · obtain ⟨x, rfl, hx⟩ := hatt
      obtain ⟨x', he, hx'⟩ := hatt'
      simp at he; subst he
      rw [attributesTlv_fun hx hx']
  have ep : pub = pub' := by
    cases pub <;> cases pub' <;> simp only at hpub hpub'
    · rfl
    · obtain ⟨x, rfl, -⟩ := hpub'; simp at hpub
    · obtain ⟨x, rfl, -⟩ := hpub; simp at hpub'
    · obtain ⟨x, rfl, hx⟩ := hpub
      obtain ⟨x', he, hx'⟩ := hpub'
      simp at he; subst he
      rw [bitStr_fun _ hx hx']
  subst ea ep
  rfl

theorem otherPrimeTlv_fun {t : Node} {o o' : OtherPrimeInfo} (h : OtherPrimeTlv t o)
    (h' : OtherPrimeTlv t o') : o = o' := by
  obtain ⟨p, e, c⟩ := o
  obtain ⟨p', e', c'⟩ := o'
  obtain ⟨a, b, cc, rfl, ha, hb, hc⟩ := h
  obtain ⟨a', b', cc', he, ha', hb', hc'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  simp only at ha hb hc ha' hb' hc'
  rw [intNode_fun ha ha', intNode_fun hb hb', intNode_fun hc hc']

theorem rsaPrivateKeyTlv_fun {t : Node} {k k' : RsaPrivateKey} (h : RsaPrivateKeyTlv t k)
    (h' : RsaPrivateKeyTlv t k') : k = k' := by
  obtain ⟨v, n, e, d, p1, p2, e1, e2, co, op⟩ := k
  obtain ⟨v', n', e', d', p1', p2', e1', e2', co', op'⟩ := k'
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, rest, rfl, h0, h1, h2, h3, h4, h5, h6, h7, h8, hr⟩ := h
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, rest', he, g0, g1, g2, g3, g4, g5, g6, g7, g8, hr'⟩ := h'
  simp only [Node.cons.injEq, true_and] at he
  obtain ⟨he1, rfl⟩ := List.append_inj he rfl
  simp only [List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he1
  simp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 g0 g1 g2 g3 g4 g5 g6 g7 g8 hr hr'
  rw [intNode_fun h0 g0, intNode_fun h1 g1, intNode_fun h2 g2, intNode_fun h3 g3,
    intNode_fun h4 g4, intNode_fun h5 g5, intNode_fun h6 g6, intNode_fun h7 g7, intNode_fun h8 g8]
  have : op = op' := by
    cases op <;> cases op' <;> simp only at hr hr'
    · rfl
    · obtain ⟨ys, rfl, -⟩ := hr'; simp at hr
    · obtain ⟨ys, rfl, -⟩ := hr; simp at hr'
    · obtain ⟨ys, rfl, hy⟩ := hr
      obtain ⟨ys', he, hy'⟩ := hr'
      simp at he; subst he
      rw [forall2_fun (R := OtherPrimeTlv) (fun _ _ _ h1 h2 => otherPrimeTlv_fun h1 h2) hy hy']
  rw [this]

theorem rsaPublicKeyTlv_fun {t : Node} {k k' : RsaPublicKey} (h : RsaPublicKeyTlv t k)
    (h' : RsaPublicKeyTlv t k') : k = k' := by
  obtain ⟨n, e⟩ := k
  obtain ⟨n', e'⟩ := k'
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  obtain ⟨a', b', he, ha', hb'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only at ha hb ha' hb'
  rw [intNode_fun ha ha', intNode_fun hb hb']

theorem rsaPubOfBits_fun {bits : List Bool} {k k' : RsaPublicKey} (h : RsaPubOfBits bits k)
    (h' : RsaPubOfBits bits k') : k = k' := by
  obtain ⟨-, t, ht, hk⟩ := h
  obtain ⟨-, t', ht', hk'⟩ := h'
  rw [nodeEncodes_unique ht ht'] at hk
  exact rsaPublicKeyTlv_fun hk hk'

theorem ecPrivateKeyTlv_fun {r : Rules} {t : Node} {k k' : EcPrivateKey}
    (h : EcPrivateKeyTlv r t k) (h' : EcPrivateKeyTlv r t k') : k = k' := by
  obtain ⟨v, priv, params, pub⟩ := k
  obtain ⟨v', priv', params', pub'⟩ := k'
  obtain ⟨vt, pt, rest, rfl, hv, hp, a, b, rfl, ha, hb⟩ := h
  obtain ⟨vt', pt', rest', he, hv', hp', a', b', hrest, ha', hb'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  simp only at hv hp ha hb hv' hp' ha' hb'
  rw [intNode_fun hv hv', octetStr_fun _ hp hp']
  have sa : ∀ (pa : Option Node) (part : List Node),
      (match pa with
        | none => part = []
        | some p => part = [.cons ⟨.contextSpecific, 0⟩ [p]]) →
      part.length ≤ 1 ∧ ∀ x ∈ part, x.tag = ⟨.contextSpecific, 0⟩ := by
    intro pa part hpa
    cases pa <;> simp only at hpa <;> subst hpa <;> simp [Node.tag]
  have sb : ∀ (pk : Option (List Bool)) (part : List Node),
      (match pk with
        | none => part = []
        | some bits => ∃ x, part = [.cons ⟨.contextSpecific, 1⟩ [x]] ∧ BitStr r .universal 3 x bits) →
      ∀ x ∈ part, ¬ x.tag = ⟨.contextSpecific, 0⟩ := by
    intro pk part hpk
    cases pk with
    | none => simp only at hpk; subst hpk; simp
    | some bits =>
      simp only at hpk
      obtain ⟨x, rfl, -⟩ := hpk
      simp [Node.tag]
  obtain ⟨la, ta⟩ := sa params a ha
  obtain ⟨la', ta'⟩ := sa params' a' ha'
  obtain ⟨rfl, rfl⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 0⟩) la ta la' ta'
    (sb pub b hb) (sb pub' b' hb') hrest
  have e1 : params = params' := by
    cases params <;> cases params' <;> simp only at ha ha'
    · rfl
    · subst ha'; simp at ha
    · subst ha; simp at ha'
    · subst ha; simp at ha'; rw [ha']
  have e2 : pub = pub' := by
    cases pub <;> cases pub' <;> simp only at hb hb'
    · rfl
    · obtain ⟨x, rfl, -⟩ := hb'; simp at hb
    · obtain ⟨x, rfl, -⟩ := hb; simp at hb'
    · obtain ⟨x, rfl, hx⟩ := hb
      obtain ⟨x', he, hx'⟩ := hb'
      simp at he; subst he
      rw [bitStr_fun _ hx hx']
  rw [e1, e2]

theorem defaultComp_shape {α : Type} {r : Rules} {n : Nat} {inner : Node → α → Prop} {d : α}
    {part : List Node} {v : α} (h : DefaultComp r n inner d part v) :
    part.length ≤ 1 ∧ ∀ x ∈ part, x.tag = ⟨.contextSpecific, n⟩ := by
  rcases h with ⟨rfl, -⟩ | ⟨x, rfl, -⟩ <;> simp [Node.tag]

theorem defaultComp_fun {α : Type} {r : Rules} {n : Nat} {inner : Node → α → Prop} {d : α}
    (hi : ∀ x v v', inner x v → inner x v' → v = v')
    {part : List Node} {v v' : α} (h : DefaultComp r n inner d part v)
    (h' : DefaultComp r n inner d part v') : v = v' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, rfl, hx, -⟩ <;> rcases h' with ⟨h1, rfl⟩ | ⟨x', h1, hx', -⟩
  · rfl
  · simp at h1
  · simp at h1
  · simp at h1; subst h1; exact hi _ _ _ hx hx'

/-- Components whose context-specific tag numbers are all at least `m`. -/
def Above (m : Nat) (l : List Node) : Prop :=
  ∀ x ∈ l, ∃ i, m ≤ i ∧ x.tag = ⟨.contextSpecific, i⟩

theorem above_of_tag {l : List Node} {j : Nat} (h : ∀ x ∈ l, x.tag = ⟨.contextSpecific, j⟩) :
    Above j l := fun x hx => ⟨j, Nat.le_refl _, h x hx⟩

theorem above_mono {l : List Node} {j m : Nat} (h : Above j l) (hm : m ≤ j) : Above m l := by
  intro x hx; obtain ⟨i, hi, ht⟩ := h x hx; exact ⟨i, by omega, ht⟩

theorem above_append {l l' : List Node} {j : Nat} (h : Above j l) (h' : Above j l') :
    Above j (l ++ l') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem above_not {l : List Node} {m : Nat} (h : Above (m + 1) l) :
    ∀ y ∈ l, ¬ y.tag = ⟨.contextSpecific, m⟩ := by
  intro y hy hyt
  obtain ⟨j, hj, hjt⟩ := h y hy
  rw [hyt] at hjt; simp at hjt; omega

theorem pssParamsTlv_fun {r : Rules} {t : Node} {p p' : PssParams} (h : PssParamsTlv r t p)
    (h' : PssParamsTlv r t p') : p = p' := by
  obtain ⟨ha, mg, sl, tf⟩ := p
  obtain ⟨ha', mg', sl', tf'⟩ := p'
  obtain ⟨a, b, c, d, rfl, h0, h1, h2, h3⟩ := h
  obtain ⟨a', b', c', d', he, g0, g1, g2, g3⟩ := h'
  simp only [Node.cons.injEq, true_and] at he
  simp only at h0 h1 h2 h3 g0 g1 g2 g3
  obtain ⟨l0, t0⟩ := defaultComp_shape h0
  obtain ⟨l1, t1⟩ := defaultComp_shape h1
  obtain ⟨l2, t2⟩ := defaultComp_shape h2
  obtain ⟨l3, t3⟩ := defaultComp_shape h3
  obtain ⟨l0', t0'⟩ := defaultComp_shape g0
  obtain ⟨l1', t1'⟩ := defaultComp_shape g1
  obtain ⟨l2', t2'⟩ := defaultComp_shape g2
  obtain ⟨l3', t3'⟩ := defaultComp_shape g3
  have r3 := above_of_tag t3
  have r3' := above_of_tag t3'
  have r23 := above_append (above_of_tag t2) (above_mono r3 (by omega))
  have r23' := above_append (above_of_tag t2') (above_mono r3' (by omega))
  have r123 := above_append (above_of_tag t1) (above_mono r23 (by omega))
  have r123' := above_append (above_of_tag t1') (above_mono r23' (by omega))
  obtain ⟨rfl, e1⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 0⟩) l0 t0 l0' t0'
    (above_not r123) (above_not r123') (by simpa [List.append_assoc] using he)
  obtain ⟨rfl, e2⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 1⟩) l1 t1 l1' t1'
    (above_not r23) (above_not r23') e1
  obtain ⟨rfl, rfl⟩ := opt_unique (fun x => x.tag = ⟨.contextSpecific, 2⟩) l2 t2 l2' t2'
    (above_not r3) (above_not r3') e2
  have e0 := defaultComp_fun (inner := AlgIdTlv) (fun _ _ _ h1 h2 => algIdTlv_fun h1 h2) h0 g0
  have e1 := defaultComp_fun (inner := AlgIdTlv) (fun _ _ _ h1 h2 => algIdTlv_fun h1 h2) h1 g1
  have e2 := defaultComp_fun (inner := UIntNode) (fun _ _ _ h1 h2 => intNode_fun h1 h2) h2 g2
  have e3 := defaultComp_fun (inner := UIntNode) (fun _ _ _ h1 h2 => intNode_fun h1 h2) h3 g3
  subst e0 e1 e2 e3
  rfl

theorem epkiTlv_fun {r : Rules} {reg : Charsets.Iso2022.Register} {t : Node}
    {v v' : EncryptedPrivateKeyInfo} (h : EpkiTlv r reg t v) (h' : EpkiTlv r reg t v') :
    v = v' := by
  obtain ⟨alg, data⟩ := v
  obtain ⟨alg', data'⟩ := v'
  obtain ⟨at_, dt, rfl, ha, -, hd⟩ := h
  obtain ⟨at', dt', he, ha', -, hd'⟩ := h'
  simp only [Node.cons.injEq, List.cons.injEq, true_and, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only at ha hd ha' hd'
  rw [algIdTlv_fun ha ha', octetStr_fun dt hd hd']

end Keys

namespace Keys

open Asn1Spec

/-! ## The key material is read one way -/

theorem rsaPubField_fun {k : RawOak} {p p' : Option RsaPublicKey} (h : RsaPubField k p)
    (h' : RsaPubField k p') : p = p' := by
  unfold RsaPubField at h h'
  cases hk : k.publicKey <;> cases p <;> cases p' <;> simp only [hk] at h h' <;>
    first | rfl | rw [rsaPubOfBits_fun h h']

theorem materialOf_fun {r : Rules} {k : RawOak} {M M' : KeyMaterial} (h : MaterialOf r k M)
    (h' : MaterialOf r k M') : M = M' := by
  cases M <;> cases M' <;> simp only [MaterialOf] at h h'
  all_goals try first
    | rfl
    | (exfalso; have := h.1.symm.trans h'.1; cases this; done)
    | (exfalso; rcases h' with h' | ⟨⟨x, h'⟩, -⟩ <;> (have := h.1.symm.trans h'; cases this); done)
    | (exfalso; rcases h with h | ⟨⟨x, h⟩, -⟩ <;> (have := h'.1.symm.trans h; cases this); done)
  next key pub key' pub' =>
    obtain ⟨-, ⟨t, ht, hk⟩, hp⟩ := h
    obtain ⟨-, ⟨t', ht', hk'⟩, hp'⟩ := h'
    rw [nodeEncodes_unique ht ht'] at hk
    rw [rsaPrivateKeyTlv_fun hk hk', rsaPubField_fun hp hp']
  next params key pub params' key' pub' =>
    obtain ⟨-, hpp, ⟨t, ht, hk⟩, hp⟩ := h
    obtain ⟨-, hpp', ⟨t', ht', hk'⟩, hp'⟩ := h'
    rw [nodeEncodes_unique ht ht'] at hk
    rw [rsaPrivateKeyTlv_fun hk hk', rsaPubField_fun hp hp']
    have : params = params' := by
      cases params <;> cases params' <;> simp only at hpp hpp'
      · rfl
      · obtain ⟨p, hp, -⟩ := hpp'; rw [hp] at hpp; cases hpp
      · obtain ⟨p, hp, -⟩ := hpp; rw [hp] at hpp'; cases hpp'
      · obtain ⟨p, hp, hq⟩ := hpp
        obtain ⟨p', hp', hq'⟩ := hpp'
        rw [hp] at hp'; cases hp'
        rw [pssParamsTlv_fun hq hq']
    rw [this]
  next alg c key alg' c' key' =>
    obtain ⟨ha, hc, t, ht, hk⟩ := h
    obtain ⟨ha', hc', t', ht', hk'⟩ := h'
    rw [ha] at ha'; cases ha'
    rw [hc] at hc'; cases hc'
    rw [nodeEncodes_unique ht ht'] at hk
    rw [ecPrivateKeyTlv_fun hk hk']
  next alg c key =>
    exfalso
    rcases h' with h' | ⟨-, ho⟩
    · have := h.1.symm.trans h'; cases this
    · have := h.2.1
      unfold oakOuterCurve at this
      rw [otherNamedCurve_none ho] at this; cases this
  next a priv pub a' priv' pub' =>
    obtain ⟨ha, ⟨t, ht, hk⟩, rfl⟩ := h
    obtain ⟨ha', ⟨t', ht', hk'⟩, rfl⟩ := h'
    rw [ha] at ha'; cases ha'
    rw [nodeEncodes_unique ht ht'] at hk
    rw [octetStr_fun t' hk hk']
  next alg c key =>
    exfalso
    rcases h with h | ⟨-, ho⟩
    · have := h'.1.symm.trans h; cases this
    · have := h'.2.1
      unfold oakOuterCurve at this
      rw [otherNamedCurve_none ho] at this; cases this

/-! ## One meaning per message -/

theorem oak_denotes_unique {km : KeyMath} {reg : Charsets.Iso2022.Register} {r : Rules}
    {b : Bytes} {v v' : OneAsymmetricKey} (h : (oneAsymmetricKey km reg).denotes r b v)
    (h' : (oneAsymmetricKey km reg).denotes r b v') : v = v' := by
  obtain ⟨raw, mat⟩ := v
  obtain ⟨raw', mat'⟩ := v'
  obtain ⟨t, ht, hk, hm⟩ := h
  obtain ⟨t', ht', hk', hm'⟩ := h'
  rw [nodeEncodes_unique ht ht'] at hk
  have := oakTlv_fun hk hk'
  simp only at this hm hm'
  subst this
  rw [materialOf_fun hm hm']

/-- The element relation of AsymmetricKeyPackage's `denotes`. -/
theorem packageElem_fun {r : Rules} {reg : Charsets.Iso2022.Register} (x : Node)
    (v v' : OneAsymmetricKey) (h : OakTlv r reg x v.raw ∧ MaterialOf r v.raw v.material)
    (h' : OakTlv r reg x v'.raw ∧ MaterialOf r v'.raw v'.material) : v = v' := by
  obtain ⟨raw, mat⟩ := v
  obtain ⟨raw', mat'⟩ := v'
  have := oakTlv_fun h.1 h'.1
  simp only at this h h'
  subst this
  rw [materialOf_fun h.2 h'.2]

theorem package_denotes_unique {km : KeyMath} {reg : Charsets.Iso2022.Register} {r : Rules}
    {b : Bytes} {vs vs' : List OneAsymmetricKey}
    (h : (asymmetricKeyPackage km reg).denotes r b vs)
    (h' : (asymmetricKeyPackage km reg).denotes r b vs') : vs = vs' := by
  obtain ⟨t, ts, ht, rfl, hf⟩ := h
  obtain ⟨t', ts', ht', rfl, hf'⟩ := h'
  have := nodeEncodes_unique ht ht'
  simp only [Node.cons.injEq, true_and] at this
  subst this
  exact forall2_fun (R := fun x v => OakTlv r reg x v.raw ∧ MaterialOf r v.raw v.material)
    packageElem_fun hf hf'

theorem epki_denotes_unique {reg : Charsets.Iso2022.Register} {r : Rules} {b : Bytes}
    {v v' : EncryptedPrivateKeyInfo} (h : (encryptedPrivateKeyInfo reg).denotes r b v)
    (h' : (encryptedPrivateKeyInfo reg).denotes r b v') : v = v' := by
  obtain ⟨t, ht, hk⟩ := h
  obtain ⟨t', ht', hk'⟩ := h'
  rw [nodeEncodes_unique ht ht'] at hk
  exact epkiTlv_fun hk hk'

theorem ecKey_denotes_unique {km : KeyMath} {r : Rules} {b : Bytes} {v v' : EcKeyValue}
    (h : (ecPrivateKey km).denotes r b v) (h' : (ecPrivateKey km).denotes r b v') : v = v' := by
  obtain ⟨key, c⟩ := v
  obtain ⟨key', c'⟩ := v'
  obtain ⟨t, ht, hk, hc⟩ := h
  obtain ⟨t', ht', hk', hc'⟩ := h'
  rw [nodeEncodes_unique ht ht'] at hk
  have := ecPrivateKeyTlv_fun hk hk'
  simp only at this hc hc'
  subst this
  rw [← hc, ← hc']

end Keys

namespace Keys

open Asn1Spec

/-! ## Input with no reading breaks a named rule -/

theorem layer_parse {α : Type} {r : Rules} {shape : Node → α → Prop} {rules : α → Error → Prop}
    {bytes : Bytes} (h : ∀ e, ¬ LayerMust r shape rules bytes e) :
    ∃ t a, NodeEncodes r t bytes ∧ shape t a := by
  by_contra hno
  by_cases ht : ∃ t, NodeEncodes r t bytes
  · exact h .asn1 (Or.inr (Or.inl ⟨rfl, ht, hno⟩))
  · exact h .tlv (Or.inl ⟨rfl, ht⟩)

/-- The algorithm-specific part of `OakMust`, for a known algorithm class. -/
def oakMustAlg (k : RawOak) (e : Error) : AlgClass → Prop
  | .rsa | .rsaPss =>
      LayerMust .ber RsaPrivateKeyTlv RsaKeyMust k.privateKey e ∨
      (e = .publicKeyFormat ∧ ∃ bits, k.publicKey = some bits ∧ ¬ ∃ pk, RsaPubOfBits bits pk)
  | .ec _ =>
      LayerMust .ber (EcPrivateKeyTlv .ber)
        (EcKeyMust (.inPkcs8 k.privateKeyAlgorithm.parameters)) k.privateKey e ∨
      (∃ bits, k.publicKey = some bits ∧ EcPublicMust (oakOuterCurve k) bits e)
  | .curve a =>
      LayerMust .ber (OctetStr .ber .universal 4) (CurveKeyMust a) k.privateKey e ∨
      (∃ bits, k.publicKey = some bits ∧ CurvePublicMust a bits e)
  | .unknown => False

theorem oakMust_class {r : Rules} {k : RawOak} {e : Error} {c : AlgClass}
    (hc : classify k.privateKeyAlgorithm.algorithm = c) (h : oakMustAlg k e c) :
    OakMust r k e := by
  unfold OakMust; rw [hc]
  cases c <;> exact Or.inr (Or.inr h)

/-- The `.algorithmParameters` case of `AlgMust`, for a known class. -/
def algMustAlg (r : Rules) (a : AlgId) : AlgClass → Prop
  | .rsa => ¬ ∃ p, a.parameters = some p ∧ NullNode p
  | .rsaPss =>
      a.parameters = none ∨
      (∃ p, a.parameters = some p ∧ ¬ ∃ pp, PssParamsTlv r p pp) ∨
      (∃ p pp, a.parameters = some p ∧ PssParamsTlv r p pp ∧ PssMust pp .algorithmParameters)
  | .ec _ => a.parameters = none ∨ ∃ p, a.parameters = some p ∧ ¬ ∃ o, OidNode p o
  | .curve _ => a.parameters ≠ none
  | .unknown => False

theorem algMust_class {r : Rules} {a : AlgId} {c : AlgClass} (hc : classify a.algorithm = c)
    (h : algMustAlg r a c) : AlgMust r a .algorithmParameters := by
  unfold AlgMust; rw [hc]
  cases c <;> exact h

/-- A PrivateKeyInfo whose fields read and that breaks no MUST rule carries
key material: every way the material can fail to read is a MUST rule. -/
theorem material_exists {r : Rules} {k : RawOak} (hno : ∀ e, ¬ OakMust r k e) :
    ∃ M, MaterialOf r k M := by
  have alg : ∀ c, classify k.privateKeyAlgorithm.algorithm = c →
      ¬ AlgMust r k.privateKeyAlgorithm .algorithmParameters := fun _ _ h =>
    hno .algorithmParameters (Or.inr (Or.inl h))
  have rsaKey : (classify k.privateKeyAlgorithm.algorithm = .rsa ∨
      classify k.privateKeyAlgorithm.algorithm = .rsaPss) →
      (∃ t key, NodeEncodes .ber t k.privateKey ∧ RsaPrivateKeyTlv t key) ∧
      ∃ pub, RsaPubField k pub := by
    intro hc
    constructor
    · apply layer_parse (rules := RsaKeyMust)
      intro e he
      rcases hc with hc | hc
      · exact hno e (oakMust_class hc (Or.inl he))
      · exact hno e (oakMust_class hc (Or.inl he))
    · cases hp : k.publicKey with
      | none => exact ⟨none, by simp [RsaPubField, hp]⟩
      | some bits =>
        by_cases hb : ∃ pk, RsaPubOfBits bits pk
        · obtain ⟨pk, hpk⟩ := hb; exact ⟨some pk, by simp [RsaPubField, hp, hpk]⟩
        · exfalso
          rcases hc with hc | hc
          · exact hno .publicKeyFormat (oakMust_class hc (Or.inr ⟨rfl, bits, hp, hb⟩))
          · exact hno .publicKeyFormat (oakMust_class hc (Or.inr ⟨rfl, bits, hp, hb⟩))
  cases hc : classify k.privateKeyAlgorithm.algorithm with
  | rsa =>
    obtain ⟨⟨t, key, ht, hk⟩, pub, hpub⟩ := rsaKey (Or.inl hc)
    exact ⟨.rsa key pub, hc, ⟨t, ht, hk⟩, hpub⟩
  | rsaPss =>
    obtain ⟨⟨t, key, ht, hk⟩, pub, hpub⟩ := rsaKey (Or.inr hc)
    cases hp : k.privateKeyAlgorithm.parameters with
    | none => exact ⟨.rsaPss none key pub, hc, hp, ⟨t, ht, hk⟩, hpub⟩
    | some p =>
      by_cases hpp : ∃ pp, PssParamsTlv r p pp
      · obtain ⟨pp, hpp⟩ := hpp
        exact ⟨.rsaPss (some pp) key pub, hc, ⟨p, hp, hpp⟩, ⟨t, ht, hk⟩, hpub⟩
      · exact absurd (algMust_class hc (Or.inr (Or.inl ⟨p, hp, hpp⟩))) (alg _ hc)
  | ec x =>
    cases hp : k.privateKeyAlgorithm.parameters with
    | none => exact absurd (algMust_class hc (Or.inl hp)) (alg _ hc)
    | some p =>
      by_cases ho : ∃ o, OidNode p o
      · obtain ⟨o, ho⟩ := ho
        by_cases hin : ∃ c : Curve, o = c.oid
        · obtain ⟨c, rfl⟩ := hin
          obtain ⟨t, key, ht, hk⟩ := layer_parse (rules :=
            EcKeyMust (.inPkcs8 k.privateKeyAlgorithm.parameters))
            (fun e he => hno e (oakMust_class hc (Or.inl he)))
          refine ⟨.ec x c key, hc, ?_, t, ht, hk⟩
          unfold oakOuterCurve
          rw [hp]
          exact curveOfParams_of_oid ho
        · refine ⟨.other, Or.inr ⟨⟨x, hc⟩, p, o, hp, ho, ?_⟩⟩
          intro c hoc
          exact hin ⟨c, hoc⟩
      · exact absurd (algMust_class hc (Or.inr ⟨p, hp, ho⟩)) (alg _ hc)
  | curve a =>
    obtain ⟨t, key, ht, hk⟩ := layer_parse (rules := CurveKeyMust a)
      (fun e he => hno e (oakMust_class hc (Or.inl he)))
    exact ⟨.curve a key (k.publicKey.map bitsToBytes), hc, ⟨t, ht, hk⟩, rfl⟩
  | unknown => exact ⟨.other, Or.inl hc⟩

theorem oak_error_exists {km : KeyMath} {reg : Charsets.Iso2022.Register} {r : Rules} {b : Bytes}
    (h : ¬ ∃ v, (oneAsymmetricKey km reg).denotes r b v) :
    ∃ e, (oneAsymmetricKey km reg).must r b e := by
  by_contra hno
  have hl : ∀ e, ¬ LayerMust r (OakTlv r reg) (OakMust r) b e := fun e he => hno ⟨e, he⟩
  obtain ⟨t, k, ht, hk⟩ := layer_parse hl
  have hm : ∀ e, ¬ OakMust r k e := fun e he => hl e (Or.inr (Or.inr ⟨t, k, ht, hk, he⟩))
  obtain ⟨M, hM⟩ := material_exists hm
  exact h ⟨⟨k, M⟩, t, ht, hk, hM⟩

theorem package_error_exists {km : KeyMath} {reg : Charsets.Iso2022.Register} {r : Rules}
    {b : Bytes} (h : ¬ ∃ vs, (asymmetricKeyPackage km reg).denotes r b vs) :
    ∃ e, (asymmetricKeyPackage km reg).must r b e := by
  by_contra hno
  have hl : ∀ e, ¬ LayerMust r (PackageTlv r reg)
      (fun ks e => (e = .emptyPackage ∧ ks = []) ∨ ∃ k ∈ ks, OakMust r k e) b e :=
    fun e he => hno ⟨e, he⟩
  obtain ⟨t, ks, ht, ts, rfl, hf⟩ := layer_parse hl
  have hm : ∀ k ∈ ks, ∀ e, ¬ OakMust r k e := fun k hk e he =>
    hl e (Or.inr (Or.inr ⟨_, ks, ht, ⟨ts, rfl, hf⟩, Or.inr ⟨k, hk, he⟩⟩))
  have build : ∀ (ts : List Node) (ks : List RawOak), List.Forall₂ (OakTlv r reg) ts ks →
      (∀ k ∈ ks, ∀ e, ¬ OakMust r k e) →
      ∃ vs, List.Forall₂ (fun (x : Node) (v : OneAsymmetricKey) =>
        OakTlv r reg x v.raw ∧ MaterialOf r v.raw v.material) ts vs := by
    intro ts ks hf hm
    induction hf with
    | nil => exact ⟨[], .nil⟩
    | @cons x k xs ks' hx _ ih =>
      obtain ⟨M, hM⟩ := material_exists (hm k (by simp))
      obtain ⟨vs, hvs⟩ := ih (fun k' hk' => hm k' (List.mem_cons_of_mem _ hk'))
      exact ⟨⟨k, M⟩ :: vs, .cons ⟨hx, hM⟩ hvs⟩
  obtain ⟨vs, hvs⟩ := build ts ks hf hm
  exact h ⟨vs, _, ts, ht, rfl, hvs⟩

theorem epki_error_exists {reg : Charsets.Iso2022.Register} {r : Rules} {b : Bytes}
    (h : ¬ ∃ v, (encryptedPrivateKeyInfo reg).denotes r b v) :
    ∃ e, (encryptedPrivateKeyInfo reg).must r b e := by
  by_contra hno
  obtain ⟨t, v, ht, hv⟩ := layer_parse (rules := fun _ _ => False)
    (fun e he => hno ⟨e, he⟩)
  exact h ⟨v, t, ht, hv⟩

theorem ecKey_error_exists {km : KeyMath} {r : Rules} {b : Bytes}
    (h : ¬ ∃ v, (ecPrivateKey km).denotes r b v) : ∃ e, (ecPrivateKey km).must r b e := by
  by_contra hno
  obtain ⟨t, key, ht, hk⟩ := layer_parse (rules := EcKeyMust .standalone)
    (fun e he => hno ⟨e, he⟩)
  exact h ⟨⟨key, ecKeyCurve .standalone key⟩, t, ht, hk, rfl⟩

/-! ## A conforming decoder exists -/

/-- If a format's readings are unique and every input without a reading breaks
a MUST rule, a decoder meets `Format.Decoder`: it accepts exactly the valid
inputs, with their one meaning, and rejects every other input with a code
the format permits for it. -/
theorem decoder_of {V : Type} (F : Format V) (r : Rules) (hrefl : ∀ v, F.equiv v v)
    (huniq : ∀ b v v', F.denotes r b v → F.denotes r b v' → v = v')
    (herr : ∀ b, (¬ ∃ v, F.denotes r b v) → ∃ e, F.must r b e) :
    ∃ dec, F.Decoder r dec := by
  classical
  have reject : ∀ b, (¬ ∃ v, F.Valid r b v) → ∃ e, F.must r b e ∨ F.may r b e := by
    intro b hb
    by_cases hd : ∃ v, F.denotes r b v
    · obtain ⟨v, hv⟩ := hd
      by_contra hne
      exact hb ⟨v, ⟨hv, fun e he => hne ⟨e, Or.inl he⟩⟩, fun e he => hne ⟨e, Or.inr he⟩⟩
    · obtain ⟨e, he⟩ := herr b hd
      exact ⟨e, Or.inl he⟩
  refine ⟨fun b => if h : ∃ v, F.Valid r b v then .ok h.choose
    else .error (reject b h).choose, ?_, ?_, ?_⟩
  · intro b v hv
    by_cases h : ∃ v, F.Valid r b v
    · simp only [h, dite_true, Except.ok.injEq] at hv
      subst hv
      exact ⟨_, h.choose_spec.1, hrefl _⟩
    · simp only [h, dite_false] at hv; cases hv
  · intro b e he
    by_cases h : ∃ v, F.Valid r b v
    · simp only [h, dite_true] at he; cases he
    · simp only [h, dite_false, Except.error.injEq] at he
      subst he
      exact (reject b h).choose_spec
  · intro b v hv
    have h : ∃ v, F.Valid r b v := ⟨v, hv⟩
    refine ⟨h.choose, by simp only [h, dite_true], ?_⟩
    rw [huniq b _ _ h.choose_spec.1.1 hv.1.1]
    exact hrefl _

theorem forall2_refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) :
    ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | a :: l => .cons (h a) (forall2_refl h l)

theorem attrsEquiv_refl : ∀ (a : Option (List Attribute)), AttrsEquiv a a
  | none => trivial
  | some xs => ⟨xs, List.Perm.refl _, forall2_refl (fun _ => ⟨rfl, List.Perm.refl _⟩) xs⟩

theorem oakEquiv_refl (v : OneAsymmetricKey) : OneAsymmetricKey.Equiv v v :=
  ⟨rfl, rfl, rfl, attrsEquiv_refl _, rfl, rfl, rfl⟩

theorem oneAsymmetricKey_decoder (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    ∃ dec, (oneAsymmetricKey km reg).Decoder r dec :=
  decoder_of _ r oakEquiv_refl (fun _ _ _ => oak_denotes_unique) (fun _ => oak_error_exists)

theorem asymmetricKeyPackage_decoder (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    ∃ dec, (asymmetricKeyPackage km reg).Decoder r dec :=
  decoder_of _ r (fun _ => forall2_refl oakEquiv_refl _)
    (fun _ _ _ => package_denotes_unique) (fun _ => package_error_exists)

theorem encryptedPrivateKeyInfo_decoder (reg : Charsets.Iso2022.Register) (r : Rules) :
    ∃ dec, (encryptedPrivateKeyInfo reg).Decoder r dec :=
  decoder_of _ r (fun _ => rfl) (fun _ _ _ => epki_denotes_unique) (fun _ => epki_error_exists)

theorem ecPrivateKey_decoder (km : KeyMath) (r : Rules) :
    ∃ dec, (ecPrivateKey km).Decoder r dec :=
  decoder_of _ r (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ => ecKey_denotes_unique)
    (fun _ => ecKey_error_exists)

/-! ## The receivers are satisfiable -/

/-- The register of the entries `Charsets.Iso2022.held` itself meets the
receiver's register conditions. -/
theorem held_extends : Charsets.Iso2022.held.Extends := fun _ _ h => h

/-- RFC 5958 Section 2: for every register a receiver may hold, a conforming
BER receiver of OneAsymmetricKey exists. -/
theorem oakReceiver_satisfiable (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (he : reg.Extends) (hs : reg.Sound) : ∃ dec, OakReceiver km reg dec := by
  obtain ⟨dec, hd⟩ := oneAsymmetricKey_decoder km reg .ber
  exact ⟨dec, he, hs, hd⟩

theorem packageReceiver_satisfiable (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (he : reg.Extends) (hs : reg.Sound) : ∃ dec, PackageReceiver km reg dec := by
  obtain ⟨dec, hd⟩ := asymmetricKeyPackage_decoder km reg .ber
  exact ⟨dec, he, hs, hd⟩

theorem epkiReceiver_satisfiable (reg : Charsets.Iso2022.Register)
    (he : reg.Extends) (hs : reg.Sound) : ∃ dec, EpkiReceiver reg dec := by
  obtain ⟨dec, hd⟩ := encryptedPrivateKeyInfo_decoder reg .ber
  exact ⟨dec, he, hs, .ber, hd⟩

theorem ecKeyReceiver_satisfiable (km : KeyMath) : ∃ dec, EcKeyReceiver km dec := by
  obtain ⟨dec, hd⟩ := ecPrivateKey_decoder km .ber
  exact ⟨dec, .ber, hd⟩

/-- A register meeting the receiver conditions exists: `held`. -/
theorem held_receiver_register :
    Charsets.Iso2022.held.Extends ∧ Charsets.Iso2022.held.Sound :=
  ⟨held_extends, Charsets.Iso2022.held_sound⟩

end Keys

namespace Keys

open Asn1Spec

/-! ## The RFC 8410 Section 10.3 private key

The first example of RFC 8410 Section 10.3: an Ed25519 PrivateKeyInfo with
no attributes and no public key,
`MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC`. -/

/-- The 32 private key octets of RFC 8410 Section 10.3. -/
def rfc8410Seed : Bytes :=
  [0xD4, 0xEE, 0x72, 0xDB, 0xF9, 0x13, 0x58, 0x4A, 0xD5, 0xB6, 0xD8, 0xF1, 0xF7, 0x69, 0xF8, 0xAD,
   0x3A, 0xFE, 0x7C, 0x28, 0xCB, 0xF1, 0xD4, 0xFB, 0xE0, 0x97, 0xA8, 0x8F, 0x44, 0x75, 0x58, 0x42]

/-- The CurvePrivateKey: an OCTET STRING holding the private key. -/
def rfc8410Inner : Bytes := [0x04, 0x20] ++ rfc8410Seed

def rfc8410InnerTree : Node := .prim ⟨.universal, 4⟩ rfc8410Seed

def rfc8410AlgTree : Node := .cons ⟨.universal, 16⟩ [.prim ⟨.universal, 6⟩ oidEd25519.content]

def rfc8410Tree : Node :=
  .cons ⟨.universal, 16⟩ [.prim ⟨.universal, 2⟩ [0], rfc8410AlgTree, .prim ⟨.universal, 4⟩ rfc8410Inner]

/-- The octets of the example. -/
def rfc8410Bytes : Bytes :=
  [0x30, 0x2E, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2B, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20] ++
    rfc8410Seed

def rfc8410Raw : RawOak := ⟨0, ⟨oidEd25519, none⟩, rfc8410Inner, none, none, []⟩

/-- The example's value: an Ed25519 key with these private key octets. -/
def rfc8410Key : OneAsymmetricKey := ⟨rfc8410Raw, .curve .ed25519 rfc8410Seed none⟩

theorem lengthEncodable_small {n : Nat} (h : n < 256) : LengthEncodable n := by
  unfold LengthEncodable; rw [base256_eq]; simp [h]

theorem classify_ed25519 : classify oidEd25519 = .curve .ed25519 := by decide +kernel

theorem oidEd25519_node : OidNode (.prim ⟨.universal, 6⟩ oidEd25519.content) oidEd25519 := by
  have hv : oidEd25519.valid := by simp [oidEd25519, Oid.valid]
  exact ⟨hv, _, rfl, oidContent_content _ hv⟩

theorem rfc8410_der : NodeEncodes .der rfc8410Tree rfc8410Bytes := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · simp [rfc8410Tree, rfc8410AlgTree, Node.wf, Node.wfList, Tag.univ]
  · refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact LengthsOk.prim (lengthEncodable_small (by decide))
    · refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))
    · exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))

theorem rfc8410_encodes (r : Rules) : NodeEncodes r rfc8410Tree rfc8410Bytes := by
  cases r
  · exact rfc8410_der
  · exact nodeEncodes_der_ber rfc8410_der

theorem rfc8410Inner_encodes : NodeEncodes .ber rfc8410InnerTree rfc8410Inner := by
  apply nodeEncodes_der_ber
  refine ⟨by simp [rfc8410InnerTree, Node.wf, Tag.univ], ?_, by decide +kernel⟩
  exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))

theorem rfc8410Alg_intrinsic (r : Rules) (reg : Charsets.Iso2022.Register) :
    rfc8410AlgTree.intrinsic r reg := by
  refine ⟨?_, ?_, trivial⟩
  · simp only [rfc8410AlgTree, UniversalNode, Node.cls, Node.num, Node.tag]
    simp
    rfl
  · refine ⟨?_, trivial⟩
    simp only [UniversalNode, Node.cls, Node.num, Node.tag]
    simp only [ne_eq, not_true_eq_false, ite_false]
    exact ⟨_, oidEd25519_node⟩

theorem rfc8410_oakTlv (r : Rules) (reg : Charsets.Iso2022.Register) :
    OakTlv r reg rfc8410Tree rfc8410Raw := by
  refine ⟨_, _, _, [], rfl, ⟨[0], rfl, by simp [IntegerContentOk], by decide⟩,
    ⟨_, [], rfl, oidEd25519_node, Or.inl ⟨rfl, rfl⟩⟩, rfc8410Alg_intrinsic r reg, OctetStr.prim,
    [], [], rfl, rfl, rfl, by simp [rfc8410Raw]⟩

theorem rfc8410_material (r : Rules) : MaterialOf r rfc8410Raw (.curve .ed25519 rfc8410Seed none) :=
  ⟨classify_ed25519, ⟨_, rfc8410Inner_encodes, OctetStr.prim⟩, rfl⟩

theorem rfc8410_denotes (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    (oneAsymmetricKey km reg).denotes r rfc8410Bytes rfc8410Key :=
  ⟨_, rfc8410_encodes r, rfc8410_oakTlv r reg, rfc8410_material r⟩

theorem rfc8410_oakMust (r : Rules) (e : Error) : ¬ OakMust r rfc8410Raw e := by
  unfold OakMust
  simp only [rfc8410Raw]
  rintro (⟨-, -, hp⟩ | ha | hc)
  · exact hp rfl
  · cases e <;> simp only [AlgMust] at ha
    rw [classify_ed25519] at ha
    exact ha rfl
  · rw [classify_ed25519] at hc
    simp only [LayerMust] at hc
    rcases hc with (⟨-, hno⟩ | ⟨-, -, hno⟩ | ⟨t, key, ht, hk, hm⟩) | ⟨bits, hb, -⟩
    · exact hno ⟨_, rfc8410Inner_encodes⟩
    · exact hno ⟨_, _, rfc8410Inner_encodes, OctetStr.prim⟩
    · have := nodeEncodes_unique ht rfc8410Inner_encodes
      subst this
      have := octetStr_fun _ hk (OctetStr.prim (r := .ber))
      subst this
      cases e <;> simp only [CurveKeyMust] at hm
      exact hm (by decide)
    · cases hb

theorem rfc8410_oakMay (km : KeyMath) (r : Rules) (e : Error) : ¬ OakMay km r rfc8410Raw e := by
  unfold OakMay
  simp only [rfc8410Raw]
  rintro (ha | ⟨-, hv, -⟩ | ⟨-, hx⟩ | hc)
  · cases e <;> simp [AlgMay, classify_ed25519] at ha
  · exact hv rfl
  · exact hx rfl
  · rw [classify_ed25519] at hc
    obtain ⟨bits, t, key, hb, -⟩ := hc
    cases hb

theorem rfc8410_must_none (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) (e : Error) :
    ¬ (oneAsymmetricKey km reg).must r rfc8410Bytes e := by
  rintro (⟨-, hno⟩ | ⟨-, -, hno⟩ | ⟨t, a, ht, ha, hm⟩)
  · exact hno ⟨_, rfc8410_encodes r⟩
  · exact hno ⟨_, _, rfc8410_encodes r, rfc8410_oakTlv r reg⟩
  · rw [nodeEncodes_unique ht (rfc8410_encodes r)] at ha
    rw [oakTlv_fun ha (rfc8410_oakTlv r reg)] at hm
    exact rfc8410_oakMust r e hm

theorem rfc8410_may_none (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) (e : Error) :
    ¬ (oneAsymmetricKey km reg).may r rfc8410Bytes e := by
  rintro ⟨t, a, ht, ha, hm⟩
  rw [nodeEncodes_unique ht (rfc8410_encodes r)] at ha
  rw [oakTlv_fun ha (rfc8410_oakTlv r reg)] at hm
  exact rfc8410_oakMay km r e hm

/-- The RFC 8410 Section 10.3 key passes every check, under DER and BER, for
every register and every presentation of the key mathematics. -/
theorem rfc8410_valid (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    (oneAsymmetricKey km reg).Valid r rfc8410Bytes rfc8410Key :=
  ⟨⟨rfc8410_denotes km reg r, rfc8410_must_none km reg r⟩, rfc8410_may_none km reg r⟩

/-- A generator may write the RFC 8410 key as these octets (RFC 5958
Section 2: generators SHOULD use DER). -/
theorem rfc8410_generated (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    (oneAsymmetricKey km reg).Generated r rfc8410Key rfc8410Bytes :=
  ⟨rfc8410_denotes km reg r, rfc8410_must_none km reg r,
    fun e he => absurd he (rfc8410_may_none km reg r e),
    fun bits _ _ _ _ => by simp [rfc8410Key, rfc8410Raw] at *⟩

/-- Every conforming OneAsymmetricKey receiver decodes the RFC 8410 key to
its value. -/
theorem oakReceiver_decodes_rfc8410 {km : KeyMath} {reg : Charsets.Iso2022.Register}
    {dec : Bytes → Except Error OneAsymmetricKey} (h : OakReceiver km reg dec) :
    ∃ v, dec rfc8410Bytes = .ok v ∧ OneAsymmetricKey.Equiv v rfc8410Key :=
  h.2.2.complete _ _ (rfc8410_valid km reg .ber)

/-- The decoder that rejects everything does not conform: RFC 5958
Section 2, receivers "MUST support BER". -/
theorem rejectAll_not_oakReceiver (km : KeyMath) (reg : Charsets.Iso2022.Register) (e : Error) :
    ¬ OakReceiver km reg (fun _ => .error e) := by
  intro h
  obtain ⟨v, hv, -⟩ := oakReceiver_decodes_rfc8410 h
  cases hv

/-- A generator that writes nothing does not produce a OneAsymmetricKey: no
encoding is empty. -/
theorem empty_not_generated (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules)
    (v : OneAsymmetricKey) : ¬ (oneAsymmetricKey km reg).Generated r v [] := by
  rintro ⟨⟨t, ht, -⟩, -⟩
  cases r with
  | ber => exact berNode_ne_nil ht.2 rfl
  | der => exact berNode_ne_nil (nodeEncodes_der_ber ht).2 rfl

/-- Generated output decodes to its value: any conforming decoder that
accepts it returns an equivalent value, and one with no `may` check failing
must accept it. -/
theorem oak_generated_decodes {km : KeyMath} {reg : Charsets.Iso2022.Register} {r : Rules}
    {v : OneAsymmetricKey} {b : Bytes} {dec : Bytes → Except Error OneAsymmetricKey}
    (hg : (oneAsymmetricKey km reg).Generated r v b) (hd : (oneAsymmetricKey km reg).Decoder r dec) :
    (∀ v', dec b = .ok v' → OneAsymmetricKey.Equiv v' v) ∧
    ((∀ e, ¬ (oneAsymmetricKey km reg).may r b e) →
      ∃ v', dec b = .ok v' ∧ OneAsymmetricKey.Equiv v' v) := by
  refine ⟨fun v' hv' => ?_, fun hmay => hd.complete b v ⟨⟨hg.1, hg.2.1⟩, hmay⟩⟩
  obtain ⟨v'', hacc, heq⟩ := hd.ok_sound b v' hv'
  rw [oak_denotes_unique hacc.1 hg.1] at heq
  exact heq

/-! ## An AsymmetricKeyPackage holding the RFC 8410 key -/

def packageTree : Node := .cons ⟨.universal, 16⟩ [rfc8410Tree]

def packageBytes : Bytes := [0x30, 0x30] ++ rfc8410Bytes

theorem package_encodes (r : Rules) : NodeEncodes r packageTree packageBytes := by
  have hd : NodeEncodes .der packageTree packageBytes := by
    obtain ⟨hw, hl, -⟩ := rfc8410_der
    refine ⟨⟨by simp [Tag.univ], hw, trivial⟩, ?_, by decide +kernel⟩
    refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hl
  cases r
  · exact hd
  · exact nodeEncodes_der_ber hd

theorem package_valid (km : KeyMath) (reg : Charsets.Iso2022.Register) (r : Rules) :
    (asymmetricKeyPackage km reg).Valid r packageBytes [rfc8410Key] := by
  have hpk : PackageTlv r reg packageTree [rfc8410Raw] :=
    ⟨_, rfl, .cons (rfc8410_oakTlv r reg) .nil⟩
  have uniq : ∀ t ks, NodeEncodes r t packageBytes → PackageTlv r reg t ks → ks = [rfc8410Raw] := by
    intro t ks ht hk
    rw [nodeEncodes_unique ht (package_encodes r)] at hk
    obtain ⟨ts, he, hf⟩ := hk
    obtain ⟨ts', he', hf'⟩ := hpk
    rw [he] at he'
    simp only [Node.cons.injEq, true_and] at he'
    subst he'
    exact forall2_fun (R := OakTlv r reg) (fun _ _ _ h1 h2 => oakTlv_fun h1 h2) hf hf'
  refine ⟨⟨⟨_, _, package_encodes r, rfl, .cons ⟨rfc8410_oakTlv r reg, rfc8410_material r⟩ .nil⟩,
    ?_⟩, ?_⟩
  · rintro e (⟨-, hno⟩ | ⟨-, -, hno⟩ | ⟨t, ks, ht, hk, hm⟩)
    · exact hno ⟨_, package_encodes r⟩
    · exact hno ⟨_, _, package_encodes r, hpk⟩
    · rw [uniq t ks ht hk] at hm
      rcases hm with ⟨-, hm⟩ | ⟨k, hk, hm⟩
      · cases hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        subst hk
        exact rfc8410_oakMust r e hm
  · rintro e ⟨t, ks, ht, hk, k, hkm, hm⟩
    rw [uniq t ks ht hk] at hkm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
    subst hkm
    exact rfc8410_oakMay km r e hm

theorem rejectAll_not_packageReceiver (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (e : Error) : ¬ PackageReceiver km reg (fun _ => .error e) := by
  intro h
  obtain ⟨v, hv, -⟩ := h.2.2.complete _ _ (package_valid km reg .ber)
  cases hv

end Keys

namespace Keys

open Asn1Spec

/-! ## A stand-alone ECPrivateKey (RFC 5915)

A P-256 key with private key the integer 1 (in [1, n - 1], SEC 1 3.2.1),
written in the 32 octets RFC 5915 Section 3 requires, with its namedCurve
parameters and no public key. -/

def ecOne : Bytes := List.replicate 31 0 ++ [1]

def p256Params : Node := .prim ⟨.universal, 6⟩ Curve.p256.oid.content

def ecExKey : EcPrivateKey := ⟨1, ecOne, some p256Params, none⟩

def ecExTree : Node :=
  .cons ⟨.universal, 16⟩ [.prim ⟨.universal, 2⟩ [1], .prim ⟨.universal, 4⟩ ecOne,
    .cons ⟨.contextSpecific, 0⟩ [p256Params]]

def ecExBytes : Bytes :=
  [0x30, 0x31, 0x02, 0x01, 0x01, 0x04, 0x20] ++ ecOne ++
    [0xA0, 0x0A, 0x06, 0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]

def ecExValue : EcKeyValue := ⟨ecExKey, some .p256⟩

theorem ecEx_encodes (r : Rules) : NodeEncodes r ecExTree ecExBytes := by
  have hd : NodeEncodes .der ecExTree ecExBytes := by
    refine ⟨by simp [ecExTree, p256Params, Node.wf, Node.wfList, Tag.univ], ?_, by decide +kernel⟩
    refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact LengthsOk.prim (lengthEncodable_small (by decide))
    · exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))
    · refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))
  cases r
  · exact hd
  · exact nodeEncodes_der_ber hd

theorem p256Params_node : OidNode p256Params Curve.p256.oid :=
  ⟨curve_oid_valid _, _, rfl, oidContent_content _ (curve_oid_valid _)⟩

theorem ecEx_tlv (r : Rules) : EcPrivateKeyTlv r ecExTree ecExKey :=
  ⟨_, _, _, rfl, ⟨[1], rfl, by simp [IntegerContentOk], by decide⟩, OctetStr.prim,
    [.cons ⟨.contextSpecific, 0⟩ [p256Params]], [], rfl, rfl, rfl⟩

theorem ecEx_curve : ecKeyCurve .standalone ecExKey = some .p256 := by
  simp only [ecKeyCurve, ecKeyParams, ecExKey, p256Params]
  exact curveOfParams_content .p256

theorem ecEx_denotes (km : KeyMath) (r : Rules) : (ecPrivateKey km).denotes r ecExBytes ecExValue :=
  ⟨_, ecEx_encodes r, ecEx_tlv r, ecEx_curve⟩

theorem ecOne_length : ecOne.length = Curve.p256.privateKeyLength := by decide +kernel

theorem ecOne_range : 1 ≤ bigEndian ecOne ∧ bigEndian ecOne < Curve.p256.order := by
  decide +kernel

theorem ecEx_must (e : Error) : ¬ EcKeyMust .standalone ecExKey e := by
  intro hm
  cases e <;> simp only [EcKeyMust, ecExKey] at hm
  case unsupportedVersion => exact hm rfl
  case algorithmParameters =>
    obtain ⟨p, hp, hno⟩ := hm
    cases hp
    exact hno ⟨_, p256Params_node⟩
  case missingParameters => obtain ⟨hp, -⟩ := hm; cases hp
  case curveMismatch => obtain ⟨o, ho, -⟩ := hm; cases ho
  case privateKeyLength =>
    obtain ⟨c, hc, hl⟩ := hm
    have h2 : some c = some Curve.p256 := hc.symm.trans ecEx_curve
    cases h2
    exact hl ecOne_length
  all_goals (obtain ⟨bits, hb, -⟩ := hm; cases hb)

theorem ecEx_may (km : KeyMath) (e : Error) : ¬ EcKeyMay km .standalone ecExKey e := by
  intro hm
  have h2 := ecEx_curve
  simp only [ecKeyCurve, ecKeyParams, ecExKey] at h2
  cases e <;> simp only [EcKeyMay, ecExKey] at hm
  case missingParameters => obtain ⟨hp, -⟩ := hm; cases hp
  case unsupportedCurve =>
    simp only [ecKeyParams] at hm
    rw [otherNamedCurve_none hm] at h2; cases h2
  case invalidKey =>
    rcases hm with ⟨c, hc, -, hr⟩ | ⟨bits, hb, -⟩
    · simp only [ecKeyCurve, ecKeyParams] at hc
      rw [h2] at hc; cases hc; exact hr ecOne_range
    · cases hb
  all_goals (obtain ⟨bits, hb, -⟩ := hm; cases hb)

theorem ecEx_valid (km : KeyMath) (r : Rules) : (ecPrivateKey km).Valid r ecExBytes ecExValue := by
  have one : ∀ t a, NodeEncodes r t ecExBytes → EcPrivateKeyTlv r t a → a = ecExKey := by
    intro t a ht ha
    rw [nodeEncodes_unique ht (ecEx_encodes r)] at ha
    exact ecPrivateKeyTlv_fun ha (ecEx_tlv r)
  refine ⟨⟨ecEx_denotes km r, ?_⟩, ?_⟩
  · rintro e (⟨-, hno⟩ | ⟨-, -, hno⟩ | ⟨t, a, ht, ha, hm⟩)
    · exact hno ⟨_, ecEx_encodes r⟩
    · exact hno ⟨_, _, ecEx_encodes r, ecEx_tlv r⟩
    · rw [one t a ht ha] at hm
      exact ecEx_must e hm
  · rintro e ⟨t, a, ht, ha, hm⟩
    rw [one t a ht ha] at hm
    exact ecEx_may km e hm

theorem rejectAll_not_ecKeyReceiver (km : KeyMath) (e : Error) :
    ¬ EcKeyReceiver km (fun _ => .error e) := by
  rintro ⟨r, h⟩
  obtain ⟨v, hv, -⟩ := h.complete _ _ (ecEx_valid km r)
  cases hv

/-! ## An EncryptedPrivateKeyInfo

These RFCs state only the syntax of EncryptedPrivateKeyInfo (the encryption
algorithm set is open), so any algorithm identifier and octets will do: here
id-PBES2 (1.2.840.113549.1.5.13) without parameters and the octets 01 02 03
04. -/

def epkiAlg : AlgId := ⟨⟨[1, 2, 840, 113549, 1, 5, 13]⟩, none⟩

def epkiAlgTree : Node := .cons ⟨.universal, 16⟩ [.prim ⟨.universal, 6⟩ epkiAlg.algorithm.content]

def epkiTree : Node := .cons ⟨.universal, 16⟩ [epkiAlgTree, .prim ⟨.universal, 4⟩ [1, 2, 3, 4]]

def epkiBytes : Bytes :=
  [0x30, 0x13, 0x30, 0x0B, 0x06, 0x09, 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x05, 0x0D,
   0x04, 0x04, 0x01, 0x02, 0x03, 0x04]

def epkiValue : EncryptedPrivateKeyInfo := ⟨epkiAlg, [1, 2, 3, 4]⟩

theorem epki_encodes (r : Rules) : NodeEncodes r epkiTree epkiBytes := by
  have hd : NodeEncodes .der epkiTree epkiBytes := by
    refine ⟨by simp [epkiTree, epkiAlgTree, Node.wf, Node.wfList, Tag.univ], ?_, by decide +kernel⟩
    refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine LengthsOk.cons (lengthEncodable_small (by decide +kernel)) ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact LengthsOk.prim (lengthEncodable_small (by decide +kernel))
    · exact LengthsOk.prim (lengthEncodable_small (by decide))
  cases r
  · exact hd
  · exact nodeEncodes_der_ber hd

theorem epki_tlv (r : Rules) (reg : Charsets.Iso2022.Register) : EpkiTlv r reg epkiTree epkiValue := by
  have hv : epkiAlg.algorithm.valid := by simp [epkiAlg, Oid.valid]
  have hn : OidNode (.prim ⟨.universal, 6⟩ epkiAlg.algorithm.content) epkiAlg.algorithm :=
    ⟨hv, _, rfl, oidContent_content _ hv⟩
  refine ⟨_, _, rfl, ⟨_, [], rfl, hn, Or.inl ⟨rfl, rfl⟩⟩, ⟨?_, ⟨?_, trivial⟩, trivial⟩, OctetStr.prim⟩
  · simp only [epkiAlgTree, UniversalNode, Node.cls, Node.num, Node.tag]
    simp
    rfl
  · simp only [UniversalNode, Node.cls, Node.num, Node.tag]
    simp only [ne_eq, not_true_eq_false, ite_false]
    exact ⟨_, hn⟩

theorem epki_valid (reg : Charsets.Iso2022.Register) (r : Rules) :
    (encryptedPrivateKeyInfo reg).Valid r epkiBytes epkiValue := by
  refine ⟨⟨⟨_, epki_encodes r, epki_tlv r reg⟩, ?_⟩, fun _ h => h⟩
  rintro e (⟨-, hno⟩ | ⟨-, -, hno⟩ | ⟨t, a, -, -, hm⟩)
  · exact hno ⟨_, epki_encodes r⟩
  · exact hno ⟨_, _, epki_encodes r, epki_tlv r reg⟩
  · exact hm

theorem rejectAll_not_epkiReceiver (reg : Charsets.Iso2022.Register) (e : Error) :
    ¬ EpkiReceiver reg (fun _ => .error e) := by
  rintro ⟨-, -, r, h⟩
  obtain ⟨v, hv, -⟩ := h.complete _ _ (epki_valid reg r)
  cases hv

end Keys

end

import Asn1.Facts.ProtoSpec
import Keys.Spec.ProtoSpec
import Keys.Spec.ProtoSpec.Tail7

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


end

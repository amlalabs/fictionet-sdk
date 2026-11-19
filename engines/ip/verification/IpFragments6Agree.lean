import IpEngineSpec

/-! # The engine's IPv6 source fragments are the protocol's (RFC 8200 4.5)

`Fragments6` (the engine spec) admits the fragments of a request in any order
and any legal sizes. The protocol's `Ipv6Fragmentation` lists them in offset
order over the original packet's `Ipv6Split`. This file proves that every
`Fragments6` choice, put in offset order, is an `Ipv6Fragmentation` of the
request's original packet. -/

namespace IpSpec.Fragments6Agree

open FictionetSpec.Ip (byteAt be16 be32 slice natBytes overwrite)

/-! ## Fragments that tile `[c, n)` -/

/-- `O` lists fragments that cover `[c, n)` one after another, each starting
where the one before it finished. -/
def Tiles {α : Type} (φ : α → Fragment) : Nat → List α → Nat → Prop
  | c, [], n => c = n
  | c, a :: O, n => (φ a).start = c ∧ Tiles φ (φ a).finish O n

/-- Two fragments that share no octet. -/
def Apart (f g : Fragment) : Prop := f.finish ≤ g.start ∨ g.finish ≤ f.start

theorem apart_symm {f g : Fragment} (h : Apart f g) : Apart g f := h.symm

/-- Nonempty fragments inside `[c, n)` that share no octet and cover every
octet of `[c, n)` tile it in some order. -/
theorem tiles_of_cover {α : Type} [DecidableEq α] (φ : α → Fragment) (n : Nat) :
    ∀ (L : List α) (c : Nat), c ≤ n →
      (∀ a ∈ L, 0 < (φ a).bytes.length ∧ c ≤ (φ a).start ∧ (φ a).finish ≤ n) →
      L.Pairwise (fun a b => Apart (φ a) (φ b)) →
      (∀ pos, c ≤ pos → pos < n → ∃ a ∈ L, (φ a).start ≤ pos ∧ pos < (φ a).finish) →
      ∃ O, L.Perm O ∧ Tiles φ c O n := by
  intro L
  induction h : L.length generalizing L with
  | zero =>
    intro c cn inside _ cover
    have nil : L = [] := List.eq_nil_of_length_eq_zero h
    subst nil
    refine ⟨[], List.Perm.refl _, ?_⟩
    show c = n
    rcases Nat.lt_or_ge c n with lt | ge
    · obtain ⟨a, mem, _⟩ := cover c (Nat.le_refl c) lt
      cases mem
    · omega
  | succ m ih =>
    intro c cn inside apart cover
    have ne : L ≠ [] := by
      intro e
      subst e
      simp at h
    obtain ⟨a0, mem0⟩ := List.exists_mem_of_ne_nil L ne
    have cn' : c < n := by
      have := inside a0 mem0
      simp only [Fragment.finish] at this
      omega
    obtain ⟨a, mem, le, lt⟩ := cover c (Nat.le_refl c) cn'
    have start : (φ a).start = c := by
      have := (inside a mem).2.1
      omega
    have perm : L.Perm (a :: L.erase a) := List.perm_cons_erase mem
    have apart' : (a :: L.erase a).Pairwise (fun a b => Apart (φ a) (φ b)) :=
      (perm.pairwise_iff (fun h => apart_symm h)).mp apart
    have after : ∀ b ∈ L.erase a, (φ a).finish ≤ (φ b).start := by
      intro b hb
      have hab := (List.pairwise_cons.mp apart').1 b hb
      have ib := inside b (List.mem_of_mem_erase hb)
      rcases hab with h1 | h2
      · exact h1
      · simp only [Fragment.finish] at ib h2
        omega
    have len : (L.erase a).length = m := by
      rw [List.length_erase_of_mem mem]
      omega
    obtain ⟨O, permO, tiles⟩ := ih (L.erase a) len (φ a).finish (inside a mem).2.2
      (fun b hb => ⟨(inside b (List.mem_of_mem_erase hb)).1, after b hb,
        (inside b (List.mem_of_mem_erase hb)).2.2⟩)
      (List.pairwise_cons.mp apart').2
      (by
        intro pos lo hi
        obtain ⟨b, hb, l1, l2⟩ := cover pos (by simp only [Fragment.finish] at lo; omega) hi
        have hb' : b ∈ a :: L.erase a := perm.subset hb
        rcases List.mem_cons.mp hb' with e | e
        · subst e
          omega
        · exact ⟨b, e, l1, l2⟩)
    exact ⟨a :: O, perm.trans (List.Perm.cons a permO), start, tiles⟩

/-- The octets of tiling fragments, one after another. -/
def octets {α : Type} (φ : α → Fragment) (O : List α) : List UInt8 :=
  (O.map (fun a => (φ a).bytes)).flatten

theorem tiles_octets {α : Type} (φ : α → Fragment) (n : Nat) :
    ∀ (O : List α) (c : Nat), Tiles φ c O n →
      (octets φ O).length + c = n ∧
      ∀ a ∈ O, ∀ pos b, (φ a).byteAt pos = some b →
        c ≤ pos ∧ (octets φ O)[pos - c]? = some b := by
  intro O
  induction O with
  | nil =>
    intro c t
    have t' : c = n := t
    exact ⟨by simp [octets]; omega, fun a ha => by cases ha⟩
  | cons a O ih =>
    intro c t
    obtain ⟨start, rest⟩ := t
    obtain ⟨len, at_⟩ := ih (φ a).finish rest
    refine ⟨?_, ?_⟩
    · simp only [octets, List.map_cons, List.flatten_cons, List.length_append] at len ⊢
      simp only [Fragment.finish] at len
      omega
    · intro b hb pos x hx
      rcases List.mem_cons.mp hb with e | e
      · subst e
        simp only [Fragment.byteAt] at hx
        split at hx
        · rename_i le
          have lt : pos - (φ b).start < (φ b).bytes.length := by
            rcases List.getElem?_eq_some_iff.mp hx with ⟨h, _⟩
            exact h
          refine ⟨by omega, ?_⟩
          simp only [octets, List.map_cons, List.flatten_cons]
          rw [List.getElem?_append_left (by rw [← start]; exact lt), ← start]
          exact hx
        · cases hx
      · obtain ⟨le, got⟩ := at_ b e pos x hx
        simp only [Fragment.finish] at le
        refine ⟨by omega, ?_⟩
        simp only [octets, List.map_cons, List.flatten_cons]
        rw [List.getElem?_append_right (by omega)]
        have : pos - c - (φ a).bytes.length = pos - ((φ a).start + (φ a).bytes.length) := by
          omega
        rw [this]
        exact got

/-- Tiling fragments that `Reassembles` takes `out` from spell `out`. -/
theorem tiles_reassembles {α : Type} (φ : α → Fragment) (n : Nat) (L O : List α)
    (perm : L.Perm O) (tiles : Tiles φ 0 O n) (out : List UInt8)
    (re : Reassembles (L.map φ) n out) : octets φ O = out := by
  obtain ⟨len, at_⟩ := tiles_octets φ n O 0 tiles
  obtain ⟨outLen, from_⟩ := re
  apply List.ext_getElem?
  intro pos
  rcases Nat.lt_or_ge pos n with lt | ge
  · have some : out[pos]? = some out[pos] := List.getElem?_eq_getElem (by omega)
    obtain ⟨f, hf, got⟩ := from_ pos out[pos] some
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hf
    subst e
    have := (at_ a (perm.subset ha) pos out[pos] got).2
    rw [Nat.sub_zero] at this
    rw [this, some]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Where the `i`-th tiling fragment starts: after the octets of those before it. -/
theorem tiles_start {α : Type} (φ : α → Fragment) (n : Nat) :
    ∀ (O : List α) (c : Nat), Tiles φ c O n → ∀ i a, O[i]? = some a →
      (φ a).start = c + (octets φ (O.take i)).length := by
  intro O
  induction O with
  | nil => intro c _ i a h; simp at h
  | cons b O ih =>
    intro c t i a h
    obtain ⟨start, rest⟩ := t
    cases i with
    | zero =>
      simp at h
      subst h
      simp [octets, start]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      rw [ih (φ b).finish rest i a h]
      simp only [octets, List.take_succ_cons, List.map_cons, List.flatten_cons,
        List.length_append, Fragment.finish, start]
      omega

/-- The `i`-th of nonempty tiling fragments finishes at `n` exactly when it is
the last. -/
theorem tiles_last {α : Type} (φ : α → Fragment) (n : Nat) :
    ∀ (O : List α) (c : Nat), Tiles φ c O n → (∀ a ∈ O, 0 < (φ a).bytes.length) →
      ∀ i a, O[i]? = some a → ((φ a).finish = n ↔ i + 1 = O.length) := by
  intro O
  induction O with
  | nil => intro c _ _ i a h; simp at h
  | cons b O ih =>
    intro c t pos i a h
    obtain ⟨start, rest⟩ := t
    have len := (tiles_octets φ n O (φ b).finish rest).1
    cases i with
    | zero =>
      simp at h
      subst h
      constructor
      · intro e
        have : (octets φ O).length = 0 := by omega
        cases O with
        | nil => rfl
        | cons d O =>
          have pd := pos d (by simp)
          have hl : (octets φ (d :: O)).length =
              (φ d).bytes.length + (octets φ O).length := by simp [octets]
          omega
      · intro e
        simp at e
        subst e
        exact rest
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      rw [ih (φ b).finish rest (fun d hd => pos d (List.mem_cons_of_mem b hd)) i a h]
      simp

/-! ## Octets -/

theorem iteT {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem iteF {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem diteT {α : Sort _} {c : Prop} [Decidable c] (h : c) (a : c → α) (b : ¬ c → α) :
    (if h' : c then a h' else b h') = a h := by simp [h]

theorem diteF {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a : c → α) (b : ¬ c → α) :
    (if h' : c then a h' else b h') = b h := by simp [h]

theorem byteAt_take_lt (l : List UInt8) (t i : Nat) (h : i < t) :
    byteAt (l.take t) i = byteAt l i := by
  simp only [byteAt]
  rw [List.getElem?_take_of_lt h]

theorem byteAt_take_ge (l : List UInt8) (t i : Nat) (h : t ≤ i) :
    byteAt (l.take t) i = 0 := by
  simp only [byteAt]
  rw [List.getElem?_eq_none (by simp; omega)]
  rfl

theorem byteAt_drop' (l : List UInt8) (n i : Nat) : byteAt (l.drop n) i = byteAt l (n + i) := by
  simp only [byteAt, List.getElem?_drop]

/-! ## The first fragment's headers: the engine's walk is the protocol's -/

/-- An upper-layer header that fits in the first `t` octets has the size the
protocol reads from the whole packet: every size `upperHeaderSize` reads
from an octet is at least one past that octet. -/
theorem upperHeaderSize_take (pc : FictionetSpec.Ip.Ipv6Config) (nh : Nat) (l : List UInt8)
    (t : Nat) (fits : FictionetSpec.Ip.upperHeaderSize pc nh (l.take t) ≤ t) :
    FictionetSpec.Ip.upperHeaderSize pc nh (l.take t) = FictionetSpec.Ip.upperHeaderSize pc nh l := by
  unfold FictionetSpec.Ip.upperHeaderSize at fits ⊢
  by_cases h6 : nh = 6
  · simp only [h6, ↓reduceIte] at fits ⊢
    by_cases lt : 12 < t
    · rw [byteAt_take_lt l t 12 lt]
    · rw [byteAt_take_ge l t 12 (by omega)] at fits
      omega
  · simp only [h6, ↓reduceIte] at fits ⊢
    by_cases h17 : nh = 17 ∨ nh = 50
    · simp only [h17, ↓reduceIte]
    · simp only [h17, ↓reduceIte] at fits ⊢
      by_cases h58 : nh = 58
      · simp only [h58, ↓reduceIte] at fits ⊢
        by_cases lt : 0 < t
        · rw [byteAt_take_lt l t 0 lt]
        · rw [byteAt_take_ge l t 0 (by omega)] at fits
          simp at fits
          omega
      · simp only [h58, ↓reduceIte] at fits ⊢
        by_cases h4 : nh = 4
        · simp only [h4, ↓reduceIte] at fits ⊢
          by_cases lt : 0 < t
          · rw [byteAt_take_lt l t 0 lt]
          · rw [byteAt_take_ge l t 0 (by omega)] at fits
            omega
        · simp only [h4, ↓reduceIte]

/-- The engine's first-fragment header sizes are the protocol's `extSize`. -/
theorem engine_ext_size (nh len : Nat) :
    (if nh = 44 then 8 else if nh = 51 then 4 * (len + 2) else 8 * (len + 1)) =
      FictionetSpec.Ip.extSize nh len := by
  unfold FictionetSpec.Ip.extSize
  simp only [FictionetSpec.Ip.nhFragment, FictionetSpec.Ip.nhAuth]
  by_cases a : nh = 44 <;> by_cases c : nh = 51 <;> simp_all <;> omega

/-- The engine's first-fragment walk (`firstHeaderEnd`), over a packet whose
octets from `b` are the first octets of `Q`, ends where the protocol's
`chainHeaderSize` over `Q` says the headers end. -/
theorem firstHeaderEnd_chain (cfg : Config) (p Q : List UInt8) (b : Nat)
    (copy : p.drop b = Q.take (p.length - b)) :
    ∀ fuel nh i e, firstHeaderEnd cfg p p.length fuel nh (b + i) = some e →
      b + i ≤ e ∧ e ≤ p.length ∧
      FictionetSpec.Ip.chainHeaderSize (Interface.protocolConfig6 cfg) nh (Q.drop i) =
        some (e - (b + i)) := by
  have read : ∀ j, b + j < p.length → byteAt p (b + j) = byteAt Q j := by
    intro j hj
    have h1 : byteAt (p.drop b) j = byteAt (Q.take (p.length - b)) j := by rw [copy]
    rw [byteAt_drop', byteAt_take_lt Q _ j (by omega)] at h1
    exact h1
  have qlen : p.length - b ≤ Q.length := by
    have h1 : (p.drop b).length = (Q.take (p.length - b)).length := by rw [copy]
    rw [List.length_drop, List.length_take] at h1
    omega
  have dlen : ∀ i, (Q.drop i).length = Q.length - i := fun i => List.length_drop
  intro fuel
  induction fuel with
  | zero => intro nh i e h; simp [firstHeaderEnd] at h
  | succ fuel ih =>
    intro nh i e h
    simp only [firstHeaderEnd] at h
    by_cases inside : b + i > p.length
    · rw [iteT inside] at h
      cases h
    rw [iteF inside] at h
    by_cases h59 : nh = 59
    · rw [iteT h59] at h
      cases h
      subst h59
      refine ⟨Nat.le_refl _, by omega, ?_⟩
      rw [FictionetSpec.Ip.chainHeaderSize]
      simp [FictionetSpec.Ip.nhNoNext]
    rw [iteF h59] at h
    have nn : ¬ nh = FictionetSpec.Ip.nhNoNext := by
      simpa [FictionetSpec.Ip.nhNoNext] using h59
    by_cases ext : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51
    · rw [iteT ext, engine_ext_size] at h
      have isExt : nh = FictionetSpec.Ip.nhHopByHop ∨ nh = FictionetSpec.Ip.nhRouting ∨
          nh = FictionetSpec.Ip.nhDestination ∨ nh = FictionetSpec.Ip.nhFragment ∨
          nh = FictionetSpec.Ip.nhAuth := by
        simp only [FictionetSpec.Ip.nhHopByHop, FictionetSpec.Ip.nhRouting,
          FictionetSpec.Ip.nhDestination, FictionetSpec.Ip.nhFragment, FictionetSpec.Ip.nhAuth]
        omega
      by_cases room : b + i + 2 > p.length ∨
          b + i + FictionetSpec.Ip.extSize nh (byteAt p (b + i + 1)) > p.length
      · rw [iteT room] at h
        cases h
      rw [iteF room] at h
      have r1 : byteAt p (b + i + 1) = byteAt Q (i + 1) := by
        rw [show b + i + 1 = b + (i + 1) by omega]
        exact read (i + 1) (by omega)
      have r0 : byteAt p (b + i) = byteAt Q i := read i (by omega)
      rw [r1] at h room
      by_cases ah : nh = 51 ∧ (FictionetSpec.Ip.extSize nh (byteAt Q (i + 1)) < 12 ∨
          FictionetSpec.Ip.extSize nh (byteAt Q (i + 1)) % 8 ≠ 0)
      · rw [iteT ah] at h
        cases h
      rw [iteF ah, r0] at h
      obtain ⟨lo, hi, got⟩ := ih _ (i + FictionetSpec.Ip.extSize nh (byteAt Q (i + 1))) e
        (by rw [← Nat.add_assoc]; exact h)
      refine ⟨by omega, hi, ?_⟩
      rw [FictionetSpec.Ip.chainHeaderSize]
      have b1 : byteAt (Q.drop i) 1 = byteAt Q (i + 1) := by rw [byteAt_drop']
      have b0 : byteAt (Q.drop i) 0 = byteAt Q i := by rw [byteAt_drop']; rfl
      rw [iteF nn, iteT isExt, iteF (by rw [dlen]; omega), b1,
        iteF (by simpa [FictionetSpec.Ip.nhAuth] using ah),
        diteT (by rw [dlen]; omega), b0, List.drop_drop, Nat.add_comm _ i, got]
      simp only [Option.map_some]
      congr 1
      omega
    · rw [iteF ext] at h
      by_cases fits : b + i + FictionetSpec.Ip.upperHeaderSize (Interface.protocolConfig6 cfg) nh
          (slice p (b + i) (p.length - (b + i))) ≤ p.length
      · rw [iteT fits] at h
        cases h
        have sl : slice p (b + i) (p.length - (b + i)) =
            (Q.drop i).take (p.length - (b + i)) := by
          simp only [slice]
          rw [← List.drop_drop, copy, List.drop_take, List.take_take]
          congr 1
          omega
        rw [sl] at fits ⊢
        have eq := upperHeaderSize_take (Interface.protocolConfig6 cfg) nh (Q.drop i)
          (p.length - (b + i)) (by omega)
        refine ⟨by omega, fits, ?_⟩
        have notExt : ¬ (nh = FictionetSpec.Ip.nhHopByHop ∨ nh = FictionetSpec.Ip.nhRouting ∨
            nh = FictionetSpec.Ip.nhDestination ∨ nh = FictionetSpec.Ip.nhFragment ∨
            nh = FictionetSpec.Ip.nhAuth) := by
          simp only [FictionetSpec.Ip.nhHopByHop, FictionetSpec.Ip.nhRouting,
            FictionetSpec.Ip.nhDestination, FictionetSpec.Ip.nhFragment,
            FictionetSpec.Ip.nhAuth]
          omega
        rw [eq] at fits
        rw [FictionetSpec.Ip.chainHeaderSize, iteF nn, iteF notExt,
          iteT (by rw [dlen]; omega), eq]
        congr 1
        omega
      · rw [iteF fits] at h
        cases h

/-! ## The protocol's walk after the Per-Fragment headers -/

section Walk

open FictionetSpec.Ip (walkChain chainHeaderSize chainHasFragment upperHeaderSize extSize
  extSize_pos Ipv6Tail Ipv6Config nhNoNext nhHopByHop nhRouting nhDestination nhFragment nhAuth
  nhIcmpv6)

/-- `Ipv6Split`'s conditions on the chain's end and the upper-layer header. -/
def TailFits (pc : Ipv6Config) (orig : List UInt8) : Ipv6Tail → Nat → Prop
  | .upper nh o, upperLen =>
    upperLen = upperHeaderSize pc nh (orig.drop o) ∧ o + upperLen ≤ orig.length
  | .ipsec nh o, upperLen =>
    chainHeaderSize pc nh (orig.drop o) = some upperLen ∧ o + upperLen ≤ orig.length
  | .noNext _, upperLen => upperLen = 0
  | .fragmentData _, _ => False

/-- `Ipv6Split`'s start of the Fragmentable Part. -/
def tailEnd : Ipv6Tail → Nat → Nat
  | .upper _ o, upperLen => o + upperLen
  | .ipsec _ o, upperLen => o + upperLen
  | .noNext o, _ => o
  | .fragmentData o, _ => o

theorem upperHeaderSize_pos (pc : Ipv6Config) (nh : Nat) (l : List UInt8) :
    0 < upperHeaderSize pc nh l := by
  unfold upperHeaderSize
  repeat' split
  all_goals omega

theorem chainHeaderSize_le (pc : Ipv6Config) :
    ∀ m (l : List UInt8), l.length < m → ∀ nh L, chainHeaderSize pc nh l = some L → L ≤ l.length := by
  intro m
  induction m with
  | zero => intro l h; omega
  | succ m ih =>
    intro l hl nh L h
    rw [chainHeaderSize] at h
    by_cases h59 : nh = nhNoNext
    · rw [iteT h59] at h
      cases h
      omega
    rw [iteF h59] at h
    by_cases ext : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨
        nh = nhAuth
    · rw [iteT ext] at h
      by_cases short : l.length < 2
      · rw [iteT short] at h
        cases h
      rw [iteF short] at h
      by_cases ah : nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)
      · rw [iteT ah] at h
        cases h
      rw [iteF ah] at h
      by_cases fits : extSize nh (byteAt l 1) ≤ l.length
      · rw [diteT fits] at h
        cases h' : chainHeaderSize pc (byteAt l 0) (l.drop (extSize nh (byteAt l 1))) with
        | none => rw [h'] at h; cases h
        | some L' =>
          rw [h'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have pos := extSize_pos nh (byteAt l 1)
          have := ih (l.drop (extSize nh (byteAt l 1))) (by simp only [List.length_drop]; omega)
            _ L' h'
          simp only [List.length_drop] at this
          omega
      · rw [diteF fits] at h
        cases h
    · rw [iteF ext] at h
      by_cases fits : upperHeaderSize pc nh l ≤ l.length
      · rw [iteT fits] at h
        cases h
        exact fits
      · rw [iteF fits] at h
        cases h

/-- After the Per-Fragment headers, the protocol's walk ends where
`chainHeaderSize` says, with `Ipv6Split`'s conditions on the tail. -/
theorem walk_tail (pc : Ipv6Config) (pl bpl : Nat) (orig : List UInt8) :
    ∀ m pos, orig.length - pos < m → ∀ nh nhPos fh tail L,
      (walkChain pc pl nh nhPos fh pos (orig.drop pos) bpl).result = .ok tail →
      chainHasFragment nh (orig.drop pos) = false →
      chainHeaderSize pc nh (orig.drop pos) = some L →
      ∃ upperLen, TailFits pc orig tail upperLen ∧ tailEnd tail upperLen = pos + L ∧
        pos ≤ tail.offset := by
  intro m
  induction m with
  | zero => intro pos h; omega
  | succ m ih =>
    intro pos hm nh nhPos fh tail L hw hf hc
    have dl : (orig.drop pos).length = orig.length - pos := List.length_drop
    rw [walkChain] at hw
    rw [chainHeaderSize] at hc
    by_cases h59 : nh = nhNoNext
    · rw [iteT h59] at hw hc
      simp only [Except.ok.injEq] at hw
      cases hc
      subst hw
      exact ⟨0, rfl, by simp [tailEnd], by simp [Ipv6Tail.offset]⟩
    rw [iteF h59] at hw hc
    by_cases misplaced : nh = nhHopByHop ∧ ¬ fh
    · rw [iteT misplaced] at hw
      cases hw
    rw [iteF misplaced] at hw
    by_cases opt : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · rw [iteT opt] at hw
      have ext : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨
          nh = nhAuth := by
        rcases opt with o | o | o <;> simp [o]
      rw [iteT ext] at hc
      rw [chainHasFragment] at hf
      have nf : ¬ nh = nhFragment := by
        intro e; rw [e] at opt; simp [nhFragment, nhHopByHop, nhDestination, nhRouting] at opt
      have na : ¬ nh = nhAuth := by
        intro e; rw [e] at opt; simp [nhAuth, nhHopByHop, nhDestination, nhRouting] at opt
      have size : extSize nh (byteAt (orig.drop pos) 1) = 8 + 8 * byteAt (orig.drop pos) 1 := by
        simp [extSize, nf, na]
      by_cases short : (orig.drop pos).length < 2
      · rw [iteT short] at hw
        cases hw
      rw [iteF short] at hw hc
      by_cases fits : 8 + 8 * byteAt (orig.drop pos) 1 ≤ (orig.drop pos).length
      · rw [diteT fits] at hw
        rw [iteF (by simp [na]), size, diteT fits] at hc
        rw [iteF nf, iteT (by rcases opt with o | o | o <;> simp [o]), iteF short, size,
          diteT fits] at hf
        dsimp only at hw
        rw [List.drop_drop] at hw hc hf
        cases hn : chainHeaderSize pc (byteAt (orig.drop pos) 0)
            (orig.drop (pos + (8 + 8 * byteAt (orig.drop pos) 1))) with
        | none => rw [hn] at hc; cases hc
        | some L' =>
          rw [hn] at hc
          simp only [Option.map_some, Option.some.injEq] at hc
          subst hc
          have next : (walkChain pc pl (byteAt (orig.drop pos) 0) pos false
              (pos + (8 + 8 * byteAt (orig.drop pos) 1))
              (orig.drop (pos + (8 + 8 * byteAt (orig.drop pos) 1))) bpl).result = .ok tail := by

            split at hw
            · split at hw
              · cases hw
              · exact hw
            · split at hw
              · cases hw
              · exact hw
          obtain ⟨u, fitsT, endT, offT⟩ := ih (pos + (8 + 8 * byteAt (orig.drop pos) 1)) (by omega)
            _ _ _ tail L' next hf hn
          exact ⟨u, fitsT, by rw [endT]; omega, by omega⟩
      · rw [diteF fits] at hw
        cases hw
    rw [iteF opt] at hw
    have notHbh : ¬ nh = nhHopByHop := fun e => opt (Or.inl e)
    by_cases frag : nh = nhFragment
    · rw [chainHasFragment, iteT frag] at hf
      cases hf
    rw [iteF frag] at hw
    have notExt : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨
        nh = nhAuth) ∨ nh = nhAuth := by
      by_cases a : nh = nhAuth
      · exact Or.inr a
      · left
        rintro (e | e | e | e | e)
        · exact notHbh e
        · exact opt (Or.inr (Or.inr e))
        · exact opt (Or.inr (Or.inl e))
        · exact frag e
        · exact a e
    by_cases ah : nh = nhAuth
    · rw [iteT ah] at hw
      split at hw
      · simp only [Except.ok.injEq] at hw
        subst hw
        have isExt : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨
            nh = nhAuth := Or.inr (Or.inr (Or.inr (Or.inr ah)))
        have two : 2 ≤ (orig.drop pos).length := by
          by_cases short : (orig.drop pos).length < 2
          · rw [iteT isExt, iteT short] at hc
            cases hc
          · omega
        have le := chainHeaderSize_le pc ((orig.drop pos).length + 1) (orig.drop pos) (by omega)
          nh L (by rw [chainHeaderSize, iteF h59]; exact hc)
        rw [dl] at le two
        exact ⟨L, ⟨by rw [chainHeaderSize, iteF h59]; exact hc, by omega⟩, by simp [tailEnd],
          by simp [Ipv6Tail.offset]⟩
      · cases hw
    rw [iteF ah] at hw
    have ext : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨
        nh = nhAuth) := by
      rcases notExt with n | n
      · exact n
      · exact absurd n ah
    rw [iteF ext] at hc
    by_cases fitsU : upperHeaderSize pc nh (orig.drop pos) ≤ (orig.drop pos).length
    · rw [iteT fitsU] at hc
      cases hc
      by_cases esp : nh = 50
      · rw [iteT esp] at hw
        split at hw
        · simp only [Except.ok.injEq] at hw
          subst hw
          have u1 := upperHeaderSize_pos pc nh (orig.drop pos)
          have fitsU' := fitsU
          rw [dl] at fitsU'
          refine ⟨upperHeaderSize pc nh (orig.drop pos), ⟨?_, by omega⟩,
            by simp [tailEnd], by simp [Ipv6Tail.offset]⟩
          rw [chainHeaderSize, iteF h59, iteF ext, iteT fitsU]
        · cases hw
      rw [iteF esp] at hw
      split at hw
      · simp only [Except.ok.injEq] at hw
        subst hw
        have u1 := upperHeaderSize_pos pc nh (orig.drop pos)
        rw [dl] at fitsU
        exact ⟨upperHeaderSize pc nh (orig.drop pos), ⟨rfl, by omega⟩,
          by simp [tailEnd], by simp [Ipv6Tail.offset]⟩
      · cases hw
    · rw [iteF fitsU] at hc
      cases hc

end Walk


/-! ## The Per-Fragment headers: the engine's `perFragment6` is the protocol's split -/

section PerFragment

open FictionetSpec.Ip (walkChain chainHasFragment extSize Ipv6Tail Ipv6Config Ipv6ExtEntry
  Ipv6Ext nhNoNext nhHopByHop nhRouting nhDestination nhFragment nhAuth)

def IsDest (e : Ipv6ExtEntry) : Prop := ∃ o, e.ext = .destination o
def IsHbh (e : Ipv6ExtEntry) : Prop := ∃ o, e.ext = .hopByHop o
def IsRouting (e : Ipv6ExtEntry) : Prop := ∃ a b c, e.ext = .routing a b c

/-- One Hop-by-Hop, Destination Options or Routing header of a walk that
succeeds: its entry, then the walk from the header after it. -/
theorem walk_step (pc : Ipv6Config) (pl bpl nh nhPos pos : Nat) (fh : Bool) (l : List UInt8)
    (tail : Ipv6Tail) (opt : nh = 0 ∨ nh = 60 ∨ nh = 43)
    (ok : (walkChain pc pl nh nhPos fh pos l bpl).result = .ok tail) :
    (nh = 0 → fh = true) ∧ 2 ≤ l.length ∧ 8 + 8 * byteAt l 1 ≤ l.length ∧
    (walkChain pc pl (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1))
      (l.drop (8 + 8 * byteAt l 1)) bpl).result = .ok tail ∧
    ∃ e : Ipv6ExtEntry, e.pos = pos ∧
      (walkChain pc pl nh nhPos fh pos l bpl).exts = e ::
        (walkChain pc pl (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1))
          (l.drop (8 + 8 * byteAt l 1)) bpl).exts ∧
      (nh = 0 → IsHbh e) ∧ (nh = 60 → IsDest e) ∧ (nh = 43 → IsRouting e) := by
  generalize hN : walkChain pc pl (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1))
    (l.drop (8 + 8 * byteAt l 1)) bpl = N
  rw [walkChain] at ok ⊢
  have n59 : ¬ nh = nhNoNext := by
    simp only [nhNoNext]; omega
  have opt' : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting := by
    simp only [nhHopByHop, nhDestination, nhRouting]; omega
  rw [iteF n59] at ok ⊢
  by_cases misplaced : nh = nhHopByHop ∧ ¬ fh
  · rw [iteT misplaced] at ok
    cases ok
  rw [iteF misplaced] at ok ⊢
  rw [iteT opt'] at ok ⊢
  have hbh : nh = 0 → fh = true := by
    intro e
    by_contra n
    exact misplaced ⟨by simp [nhHopByHop, e], by simpa using n⟩
  by_cases short : l.length < 2
  · rw [iteT short] at ok
    cases ok
  rw [iteF short] at ok ⊢
  by_cases fits : 8 + 8 * byteAt l 1 ≤ l.length
  · rw [diteT fits] at ok ⊢
    dsimp only at ok ⊢
    rw [hN] at ok ⊢
    refine ⟨hbh, by omega, fits, ?_⟩
    by_cases rt : nh = nhRouting
    · rw [iteT rt] at ok ⊢
      by_cases seg : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
      · rw [iteT seg] at ok
        cases ok
      rw [iteF seg] at ok ⊢
      refine ⟨ok, _, rfl, rfl, ?_, ?_, ?_⟩
      · intro e; simp [rt, nhRouting] at e
      · intro e; simp [rt, nhRouting] at e
      · intro _; exact ⟨_, _, _, rfl⟩
    · rw [iteF rt] at ok ⊢
      split at ok
      · cases ok
      · refine ⟨ok, _, rfl, rfl, ?_, ?_, ?_⟩
        · intro e
          have : nh = nhHopByHop := by simp [nhHopByHop, e]
          exact ⟨_, by rw [iteT this]⟩
        · intro e
          have : ¬ nh = nhHopByHop := by simp [nhHopByHop, e]
          exact ⟨_, by rw [iteF this]⟩
        · intro e; exact absurd e rt
  · rw [diteF fits] at ok
    cases ok

/-- A walk at a header that is neither an extension header
nor a Fragment header records no extension header. -/
theorem walk_stop (pc : Ipv6Config) (pl bpl nh nhPos pos : Nat) (fh : Bool) (l : List UInt8)
    (notOpt : ¬ (nh = 0 ∨ nh = 60 ∨ nh = 43)) (nf : nh ≠ 44) :
    (walkChain pc pl nh nhPos fh pos l bpl).exts = [] := by
  rw [walkChain]
  by_cases h59 : nh = nhNoNext
  · rw [iteT h59]
  rw [iteF h59]
  have nm : ¬ (nh = nhHopByHop ∧ ¬ fh) := by
    simp only [nhHopByHop]; omega
  have no : ¬ (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) := by
    simp only [nhHopByHop, nhDestination, nhRouting]; omega
  have nfr : ¬ nh = nhFragment := by simp only [nhFragment]; omega
  rw [iteF nm, iteF no, iteF nfr]
  repeat' split
  all_goals rfl


/-- The walk after the Per-Fragment headers that end at `k`, the last of them
at `f`: it starts at the header the last one names and records `B`. -/
def Later (pc : Ipv6Config) (pl bpl : Nat) (P : List UInt8) (tail : Ipv6Tail) (k f : Nat)
    (B : List Ipv6ExtEntry) : Prop :=
  ∃ nhPos fh, (walkChain pc pl (byteAt P f) nhPos fh (40 + k) (P.drop k) bpl).result = .ok tail ∧
    chainHasFragment (byteAt P f) (P.drop k) = false ∧
    (walkChain pc pl (byteAt P f) nhPos fh (40 + k) (P.drop k) bpl).exts = B

/-- What `perFragment6` from `(finish, field)` returns, read off the
protocol's extension headers `exts` of the same walk: either no Hop-by-Hop
or Routing header is left and the result is `(finish, field)`, or the last
one, `e` at `40 + f`, ends at `40 + k`, and after it come only Destination
Options headers. -/
def PerOut (pc : Ipv6Config) (pl bpl : Nat) (P : List UInt8) (tail : Ipv6Tail)
    (exts : List Ipv6ExtEntry) (r : Option (Nat × Nat)) (finish field : Nat) : Prop :=
  (r = some (finish, field) ∧ ∀ e ∈ exts, IsDest e) ∨
  ∃ k f A e B, r = some (k, f) ∧ exts = A ++ e :: B ∧ (IsHbh e ∨ IsRouting e) ∧
    e.pos = 40 + f ∧ k = f + (8 + 8 * byteAt P (f + 1)) ∧
    (∀ a ∈ A, a.pos + 1 ≤ 40 + f ∧ (IsHbh a ∨ IsDest a ∨ IsRouting a)) ∧
    (∀ b ∈ B, IsDest b ∧ 40 + k ≤ b.pos) ∧ (IsHbh e → A = [] ∧ f = 0) ∧
    Later pc pl bpl P tail k f B

theorem hbh_not_routing {e : Ipv6ExtEntry} (h : IsHbh e) (r : IsRouting e) : False := by
  obtain ⟨o, ho⟩ := h
  obtain ⟨a, b, c, hr⟩ := r
  rw [ho] at hr
  cases hr

theorem hbh_not_dest {e : Ipv6ExtEntry} (h : IsHbh e) (r : IsDest e) : False := by
  obtain ⟨o, ho⟩ := h
  obtain ⟨a, hr⟩ := r
  rw [ho] at hr
  cases hr

/-- `perFragment6` walks the request's payload in step with the protocol's
`walkChain` over the original packet. -/
theorem walk_per (pc : Ipv6Config) (pl bpl : Nat) (P : List UInt8) (tail : Ipv6Tail) :
    ∀ fuel j nh nhPos fh finish field,
      P.length - j < fuel → (fh = true ↔ j = 0) → finish ≤ j →
      (walkChain pc pl nh nhPos fh (40 + j) (P.drop j) bpl).result = .ok tail →
      chainHasFragment nh (P.drop j) = false →
      (∀ e ∈ (walkChain pc pl nh nhPos fh (40 + j) (P.drop j) bpl).exts, 40 + j ≤ e.pos) ∧
      PerOut pc pl bpl P tail (walkChain pc pl nh nhPos fh (40 + j) (P.drop j) bpl).exts
        (perFragment6 P fuel nh j finish field) finish field := by
  intro fuel
  induction fuel with
  | zero => intro j nh nhPos fh finish field h; omega
  | succ fuel ih =>
    intro j nh nhPos fh finish field hf fhj fin ok noFrag
    have dl : (P.drop j).length = P.length - j := List.length_drop
    by_cases opt : nh = 0 ∨ nh = 60 ∨ nh = 43
    · obtain ⟨hbh, two, fits, nextOk, e, epos, exts, isH, isD, isR⟩ :=
        walk_step pc pl bpl nh nhPos (40 + j) fh (P.drop j) tail opt ok
      simp only [byteAt_drop', Nat.add_zero] at fits nextOk exts
      rw [List.drop_drop] at nextOk exts
      have S1 : 8 + 8 * byteAt P (j + 1) ≥ 8 := by omega
      rw [dl] at two fits
      have j0 : nh = 0 → j = 0 := fun h => fhj.mp (hbh h)
      have nf : chainHasFragment (byteAt P j) (P.drop (j + (8 + 8 * byteAt P (j + 1)))) = false := by
        rw [chainHasFragment] at noFrag
        have nfr : ¬ nh = nhFragment := by simp only [nhFragment]; omega
        have isExt : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhAuth := by
          simp only [nhHopByHop, nhRouting, nhDestination, nhAuth]; omega
        have na : ¬ nh = nhAuth := by simp only [nhAuth]; omega
        rw [iteF nfr, iteT isExt, iteF (by rw [dl]; omega)] at noFrag
        have size : extSize nh (byteAt (P.drop j) 1) = 8 + 8 * byteAt P (j + 1) := by
          simp only [extSize, iteF nfr, iteF na, byteAt_drop']
        rw [diteT (by rw [size, dl]; omega), size, byteAt_drop', Nat.add_zero, List.drop_drop]
          at noFrag
        exact noFrag
      have step : perFragment6 P (fuel + 1) nh j finish field =
          perFragment6 P fuel (byteAt P j) (j + (8 + 8 * byteAt P (j + 1)))
            (if nh = 60 then finish else j + (8 + 8 * byteAt P (j + 1)))
            (if nh = 60 then field else j) := by
        rw [perFragment6, iteF (by omega), iteF (by omega), iteF (by omega), iteF (by omega)]
      rw [step, exts]
      have next := ih (j + (8 + 8 * byteAt P (j + 1))) (byteAt P j) (40 + j) false
        (if nh = 60 then finish else j + (8 + 8 * byteAt P (j + 1)))
        (if nh = 60 then field else j) (by omega) (by simp)
        (by split <;> omega) (by rw [← Nat.add_assoc]; exact nextOk) nf
      rw [← Nat.add_assoc] at next
      obtain ⟨posN, outN⟩ := next
      unfold PerOut at outN ⊢
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with h | h
        · rw [h, epos]
        · have := posN a h; omega
      rcases outN with ⟨r, dests⟩ | ⟨k, f, A, e', B, r, split, kind, e'pos, kf, before, after, hbhE, later⟩
      · by_cases d : nh = 60
        · left
          simp only [d, ↓reduceIte] at r ⊢
          refine ⟨r, ?_⟩
          intro a ha
          rcases List.mem_cons.mp ha with h | h
          · rw [h]; exact isD d
          · exact dests a h
        · right
          simp only [d, ↓reduceIte] at r ⊢
          have kindE : IsHbh e ∨ IsRouting e := by
            rcases opt with o | o | o
            · exact Or.inl (isH o)
            · exact absurd o d
            · exact Or.inr (isR o)
          refine ⟨j + (8 + 8 * byteAt P (j + 1)), j, [], e, _, r, rfl, kindE, by rw [epos],
            rfl, by simp, ?_, ?_, ⟨40 + j, false, by rw [← Nat.add_assoc]; exact nextOk, nf,
              by rw [← Nat.add_assoc]⟩⟩
          · intro b hb
            exact ⟨dests b hb, by have := posN b hb; omega⟩
          · intro h
            refine ⟨rfl, ?_⟩
            rcases opt with o | o | o
            · exact j0 o
            · exact absurd o d
            · exact (hbh_not_routing h (isR o)).elim
      · right
        have fj : j + (8 + 8 * byteAt P (j + 1)) ≤ f := by
          have := posN e' (by rw [split]; simp)
          omega
        refine ⟨k, f, e :: A, e', B, r, by rw [split]; rfl, kind, e'pos, kf, ?_, after, ?_, later⟩
        · intro a ha
          rcases List.mem_cons.mp ha with h | h
          · rw [h, epos]
            refine ⟨by omega, ?_⟩
            rcases opt with o | o | o
            · exact Or.inl (isH o)
            · exact Or.inr (Or.inl (isD o))
            · exact Or.inr (Or.inr (isR o))
          · exact before a h
        · intro h
          have := (hbhE h).2
          omega
    · have nf : nh ≠ 44 := by
        intro e
        rw [chainHasFragment, iteT (by simp [nhFragment, e])] at noFrag
        cases noFrag
      have stop : perFragment6 P (fuel + 1) nh j finish field = some (finish, field) := by
        rw [perFragment6, iteF (by omega), iteT (by omega)]
      rw [stop, walk_stop pc pl bpl nh nhPos (40 + j) fh (P.drop j) opt nf]
      refine ⟨fun a ha => by simp at ha, ?_⟩
      unfold PerOut
      exact Or.inl ⟨rfl, fun a ha => by simp at ha⟩

end PerFragment


/-! ## Octet lemmas for the packet layout -/

theorem byteAt_lt' (b : List UInt8) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases b[i]? with
  | none => simp
  | some v => have := v.toNat_lt; simpa using this

theorem byteAt_get (b : List UInt8) (i : Nat) (h : i < b.length) : byteAt b i = b[i].toNat := by
  simp [byteAt, List.getElem?_eq_getElem h]

/-- Two lists of octets with the same length and the same octets are equal. -/
theorem eq_of_byteAt {a b : List UInt8} (len : a.length = b.length)
    (same : ∀ i, i < a.length → byteAt a i = byteAt b i) : a = b := by
  apply List.ext_getElem len
  intro i ha hb
  have := same i ha
  rw [byteAt_get a i ha, byteAt_get b i hb] at this
  exact UInt8.toNat_inj.mp this

theorem byteAt_overwrite (b v : List UInt8) (off i : Nat) (room : off + v.length ≤ b.length) :
    byteAt (overwrite b off v) i =
      if off ≤ i ∧ i < off + v.length then byteAt v (i - off) else byteAt b i := by
  unfold overwrite
  by_cases lo : i < off
  · rw [iteF (by omega), Interface.byteAt_append_left _ _ _ (by simp; omega),
      Interface.byteAt_append_left _ _ _ (by simp; omega), byteAt_take_lt _ _ _ lo]
  by_cases hi : i < off + v.length
  · rw [iteT ⟨by omega, hi⟩, Interface.byteAt_append_left _ _ _ (by simp; omega),
      Interface.byteAt_append_right _ _ _ (by simp; omega)]
    congr 1
    simp; omega
  · rw [iteF (by omega), Interface.byteAt_append_right _ _ _ (by simp; omega), byteAt_drop']
    congr 1
    simp; omega

theorem overwrite_length' (b v : List UInt8) (off : Nat) (room : off + v.length ≤ b.length) :
    (overwrite b off v).length = b.length := by
  simp [overwrite]; omega

theorem natBytes_length' (n x : Nat) : (natBytes n x).length = n := by
  simp [natBytes]

theorem byteAt_natBytes2 (x : Nat) :
    byteAt (natBytes 2 x) 0 = x / 256 % 256 ∧ byteAt (natBytes 2 x) 1 = x % 256 := by
  simp [natBytes, byteAt, List.range_succ]

theorem byteAt_natBytes4 (x : Nat) :
    byteAt (natBytes 4 x) 0 = x / 16777216 % 256 ∧ byteAt (natBytes 4 x) 1 = x / 65536 % 256 ∧
    byteAt (natBytes 4 x) 2 = x / 256 % 256 ∧ byteAt (natBytes 4 x) 3 = x % 256 := by
  simp [natBytes, byteAt, List.range_succ]

/-- The first four octets of an IPv6 header are its Version, Traffic Class and
Flow Label. -/
theorem head4 (p q : List UInt8)
    (version : byteAt p 0 / 16 = byteAt q 0 / 16)
    (tc : byteAt p 0 % 16 * 16 + byteAt p 1 / 16 = byteAt q 0 % 16 * 16 + byteAt q 1 / 16)
    (flow : FictionetSpec.Ip.v6FlowLabel p = FictionetSpec.Ip.v6FlowLabel q) :
    ∀ i, i < 4 → byteAt p i = byteAt q i := by
  unfold FictionetSpec.Ip.v6FlowLabel at flow
  rw [Interface.be32_eq, Interface.be32_eq] at flow
  have p0 := byteAt_lt' p 0
  have p1 := byteAt_lt' p 1
  have p2 := byteAt_lt' p 2
  have p3 := byteAt_lt' p 3
  have q0 := byteAt_lt' q 0
  have q1 := byteAt_lt' q 1
  have q2 := byteAt_lt' q 2
  have q3 := byteAt_lt' q 3
  intro i hi
  simp only [Nat.zero_add] at flow
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with h | h | h | h <;> subst h <;> omega

/-- No Jumbo option among a Hop-by-Hop header's options for the engine
(`jumboFieldFrom`) is none for the protocol's `findJumboPayload`. -/
theorem findJumbo_none (p : List UInt8) :
    ∀ fuel position finish, finish ≤ p.length → finish - position < fuel →
      jumboFieldFrom p fuel position finish = none →
      ∀ x, FictionetSpec.Ip.findJumboPayload x (slice p position (finish - position)) = none := by
  intro fuel
  induction fuel with
  | zero => intro position finish _ h; omega
  | succ fuel ih =>
    intro position finish fin hf h x
    rw [jumboFieldFrom] at h
    by_cases done : finish ≤ position
    · rw [show finish - position = 0 by omega]
      simp [slice, FictionetSpec.Ip.findJumboPayload]
    rw [iteF done] at h
    have cons := (show slice p position (finish - position) =
        p[position]'(by omega) :: slice p (position + 1) (finish - position - 1) by
      obtain ⟨m, hm⟩ : ∃ m, finish - position = m + 1 := ⟨finish - position - 1, by omega⟩
      rw [hm]
      unfold slice
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, Nat.add_sub_cancel])
    have t : (p[position]'(by omega)).toNat = byteAt p position := (byteAt_get p position (by omega)).symm
    rw [cons, FictionetSpec.Ip.findJumboPayload.eq_def]
    dsimp only
    rw [t]
    by_cases zero : byteAt p position = 0
    · rw [iteT zero] at h ⊢
      have := ih (position + 1) finish fin (by omega) h (x + 1)
      rw [show finish - (position + 1) = finish - position - 1 by omega] at this
      exact this
    rw [iteF zero] at h ⊢
    by_cases one : finish - position - 1 = 0
    · rw [one]
      simp [slice]
    have cons2 := (show slice p (position + 1) (finish - position - 1) =
        p[position + 1]'(by omega) :: slice p (position + 2) (finish - position - 2) by
      obtain ⟨m, hm⟩ : ∃ m, finish - position - 1 = m + 1 := ⟨finish - position - 2, by omega⟩
      rw [hm]
      unfold slice
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
      congr 2; omega)
    have t2 : (p[position + 1]'(by omega)).toNat = byteAt p (position + 1) :=
      (byteAt_get p (position + 1) (by omega)).symm
    rw [cons2]
    dsimp only
    simp only [t2]
    have dl : (slice p (position + 2) (finish - position - 2)).length = finish - position - 2 := by
      simp only [slice, List.length_take, List.length_drop]; omega
    by_cases over : position + 2 + byteAt p (position + 1) > finish
    · rw [iteT over] at h
      rw [iteT (by rw [dl]; omega)]
    rw [iteF over] at h
    rw [iteF (by rw [dl]; omega)]
    by_cases jumbo : byteAt p position = 194
    · rw [iteT jumbo] at h
      cases h
    rw [iteF jumbo] at h
    rw [iteF jumbo]
    have := ih (position + 2 + byteAt p (position + 1)) finish fin (by omega) h
      (x + 2 + byteAt p (position + 1))
    rw [show (slice p (position + 2) (finish - position - 2)).drop (byteAt p (position + 1)) =
      slice p (position + 2 + byteAt p (position + 1))
        (finish - (position + 2 + byteAt p (position + 1))) by
      simp only [slice, List.drop_take, List.drop_drop]
      rw [show finish - position - 2 - byteAt p (position + 1) =
        finish - (position + 2 + byteAt p (position + 1)) by omega]]
    exact this


/-! ## One fragment packet, octet by octet -/

theorem byteAt_set' (l : List UInt8) (j i : Nat) (v : UInt8) :
    byteAt (l.set j v) i = if i = j ∧ j < l.length then v.toNat else byteAt l i := by
  unfold byteAt
  by_cases e : i = j
  · subst e
    by_cases lt : i < l.length
    · rw [iteT ⟨rfl, lt⟩, List.getElem?_set_self lt]; rfl
    · rw [iteF (by omega)]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · rw [iteF (by omega), List.getElem?_set_ne (Ne.symm e)]

theorem byteAt_slice' (p : List UInt8) (a n i : Nat) (h : i < n) :
    byteAt (slice p a n) i = byteAt p (a + i) := by
  simp [byteAt, slice, h, List.getElem?_drop]

theorem be16_lt (p : List UInt8) (i : Nat) : be16 p i < 65536 := by
  rw [Interface.be16_eq]
  have := byteAt_lt' p i
  have := byteAt_lt' p (i + 1)
  omega

/-- The Per-Fragment headers a fragment packet starts with are the original
packet's first `40 + k` octets with the Payload Length and the last Next
Header rewritten (RFC 8200 4.5). -/
theorem per_layout (P orig p : List UInt8) (k f proto hop : Nat) (src dst : List UInt8)
    (origLen : orig.length = 40 + P.length) (origPay : orig.drop 40 = P)
    (head : ∀ i, i < 4 → byteAt p i = byteAt orig i)
    (o6 : byteAt orig 6 = proto) (o7 : byteAt orig 7 = hop)
    (osrc : source6 orig = src) (odst : destination6 orig = dst)
    (kn : k ≤ P.length) (fk : k ≠ 0 → f < k)
    (long : 48 + k ≤ p.length) (p6 : byteAt p 6 = (if k = 0 then 44 else proto))
    (p7 : byteAt p 7 = hop) (psrc : source6 p = src) (pdst : destination6 p = dst)
    (per : slice p 40 k = (P.take k).set f 44)
    (plen : be16 p 4 = p.length - 40) :
    p.take (40 + k) =
      overwrite (overwrite (orig.take (40 + k)) (if k = 0 then 6 else 40 + f) [44]) 4
        (natBytes 2 (p.length - 40)) := by
  have tl : (orig.take (40 + k)).length = 40 + k := by simp; omega
  have nf : (if k = 0 then 6 else 40 + f) + ([44] : List UInt8).length ≤ (orig.take (40 + k)).length := by
    rw [tl]; split <;> simp <;> omega
  have l1 := overwrite_length' _ _ _ nf
  have nb : 4 + (natBytes 2 (p.length - 40)).length ≤
      (overwrite (orig.take (40 + k)) (if k = 0 then 6 else 40 + f) [44]).length := by
    rw [l1, tl, natBytes_length']; omega
  apply eq_of_byteAt
  · rw [overwrite_length' _ _ _ nb, l1, tl]; simp; omega
  intro i hi
  simp only [List.length_take] at hi
  rw [byteAt_take_lt _ _ _ (by omega), byteAt_overwrite _ _ _ _ nb, natBytes_length',
    byteAt_overwrite _ _ _ _ nf, byteAt_take_lt _ _ _ (by omega)]
  have b4 := byteAt_lt' p 4
  have b5 := byteAt_lt' p 5
  have be : be16 p 4 = byteAt p 4 * 256 + byteAt p 5 := Interface.be16_eq p 4
  obtain ⟨n0, n1⟩ := byteAt_natBytes2 (p.length - 40)
  by_cases i45 : 4 ≤ i ∧ i < 4 + 2
  · rw [iteT i45]
    rcases (by omega : i = 4 ∨ i = 5) with h | h <;> subst h
    · simp only [Nat.sub_self, n0]; omega
    · simp only [show 5 - 4 = 1 by rfl, n1]; omega
  rw [iteF i45]
  by_cases nh : (if k = 0 then 6 else 40 + f) ≤ i ∧
      i < (if k = 0 then 6 else 40 + f) + ([44] : List UInt8).length
  · rw [iteT nh]
    have hi6 : i = (if k = 0 then 6 else 40 + f) := by simp at nh; omega
    have r : byteAt ([44] : List UInt8) (i - (if k = 0 then 6 else 40 + f)) = 44 := by
      rw [← hi6, Nat.sub_self]; rfl
    rw [r]
    by_cases k0 : k = 0
    · simp only [k0, ↓reduceIte] at p6 hi6
      rw [hi6]; exact p6
    · simp only [k0, ↓reduceIte] at hi6
      have fl := fk k0
      have := congrArg (fun l => byteAt l f) per
      rw [byteAt_slice' p 40 k f fl, byteAt_set' _ f f, iteT ⟨rfl, by simp; omega⟩] at this
      rw [hi6]; exact this
  rw [iteF nh]
  by_cases lo : i < 4
  · exact head i lo
  by_cases six : i = 6
  · subst six
    by_cases k0 : k = 0
    · simp [k0] at nh
    · rw [p6, iteF k0, o6]
  by_cases seven : i = 7
  · subst seven
    rw [p7, o7]
  by_cases s : i < 24
  · have a := congrArg (fun l => byteAt l (i - 8)) (psrc.trans osrc.symm)
    simp only [source6] at a
    rw [byteAt_slice' _ _ _ _ (by omega), byteAt_slice' _ _ _ _ (by omega)] at a
    rw [show 8 + (i - 8) = i by omega] at a
    exact a
  by_cases d : i < 40
  · have a := congrArg (fun l => byteAt l (i - 24)) (pdst.trans odst.symm)
    simp only [destination6] at a
    rw [byteAt_slice' _ _ _ _ (by omega), byteAt_slice' _ _ _ _ (by omega)] at a
    rw [show 24 + (i - 24) = i by omega] at a
    exact a
  have a := congrArg (fun l => byteAt l (i - 40)) per
  rw [byteAt_slice' _ _ _ _ (by omega), show 40 + (i - 40) = i by omega, byteAt_set'] at a
  rw [a]
  have ne : ¬ (i - 40 = f ∧ f < (P.take k).length) := by
    intro ⟨e, lt⟩
    apply nh
    by_cases k0 : k = 0
    · simp [k0] at lt
    · simp only [k0, ↓reduceIte]; simp; omega
  rw [iteF ne, byteAt_take_lt _ _ _ (by omega), ← origPay, byteAt_drop']
  congr 1
  omega


/-- A fragment packet's Fragment header, as `Ipv6Fragmentation` writes it. -/
theorem frag_layout (p : List UInt8) (k nhK id : Nat) (long : 48 + k ≤ p.length)
    (nhKlt : nhK < 256) (fn : fragNext p (40 + k) = nhK) (r : byteAt p (41 + k) = 0)
    (fid : fragId p (40 + k) = id) :
    (p.drop (40 + k)).take 8 =
      [UInt8.ofNat nhK, 0] ++ natBytes 2 (be16 p (42 + k)) ++ natBytes 4 id := by
  have b16 : be16 p (42 + k) = byteAt p (42 + k) * 256 + byteAt p (43 + k) :=
    by rw [Interface.be16_eq, show 42 + k + 1 = 43 + k by omega]
  have b32 : be32 p (44 + k) = ((byteAt p (44 + k) * 256 + byteAt p (45 + k)) * 256 +
      byteAt p (46 + k)) * 256 + byteAt p (47 + k) := by
    rw [Interface.be32_eq, show 44 + k + 1 = 45 + k by omega, show 44 + k + 2 = 46 + k by omega,
      show 44 + k + 3 = 47 + k by omega]
  have l2 := byteAt_lt' p (42 + k)
  have l3 := byteAt_lt' p (43 + k)
  have l4 := byteAt_lt' p (44 + k)
  have l5 := byteAt_lt' p (45 + k)
  have l6 := byteAt_lt' p (46 + k)
  have l7 := byteAt_lt' p (47 + k)
  simp only [fragNext] at fn
  simp only [fragId, show 40 + k + 4 = 44 + k by omega] at fid
  obtain ⟨n0, n1⟩ := byteAt_natBytes2 (be16 p (42 + k))
  obtain ⟨m0, m1, m2, m3⟩ := byteAt_natBytes4 id
  apply eq_of_byteAt
  · simp [natBytes_length']; omega
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  rw [byteAt_take_lt _ _ _ (by omega), byteAt_drop']
  have two : ([UInt8.ofNat nhK, 0] : List UInt8).length = 2 := rfl
  have n2 : (natBytes 2 (be16 p (42 + k))).length = 2 := natBytes_length' 2 _
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    h | h | h | h | h | h | h | h <;> subst h
  · rw [Nat.add_zero, fn, List.append_assoc, Interface.byteAt_append_left _ _ _ (by simp)]
    simp [byteAt, Nat.mod_eq_of_lt nhKlt]
  · rw [show 40 + k + 1 = 41 + k by omega, r, List.append_assoc,
      Interface.byteAt_append_left _ _ _ (by simp)]
    simp [byteAt]
  · rw [List.append_assoc, Interface.byteAt_append_right _ _ _ (by simp), two,
      Interface.byteAt_append_left _ _ _ (by rw [n2]; omega), show 40 + k + 2 = 42 + k by omega]
    simp only [Nat.sub_self, n0]; omega
  · rw [List.append_assoc, Interface.byteAt_append_right _ _ _ (by simp), two,
      Interface.byteAt_append_left _ _ _ (by rw [n2]; omega), show 40 + k + 3 = 43 + k by omega]
    simp only [show 3 - 2 = 1 by rfl, n1]; omega
  · rw [Interface.byteAt_append_right _ _ _ (by simp [n2]), show 40 + k + 4 = 44 + k by omega]
    simp only [List.length_append, two, n2, show 4 - (2 + 2) = 0 by rfl, m0]; omega
  · rw [Interface.byteAt_append_right _ _ _ (by simp [n2]), show 40 + k + 5 = 45 + k by omega]
    simp only [List.length_append, two, n2, show 5 - (2 + 2) = 1 by rfl, m1]; omega
  · rw [Interface.byteAt_append_right _ _ _ (by simp [n2]), show 40 + k + 6 = 46 + k by omega]
    simp only [List.length_append, two, n2, show 6 - (2 + 2) = 2 by rfl, m2]; omega
  · rw [Interface.byteAt_append_right _ _ _ (by simp [n2]), show 40 + k + 7 = 47 + k by omega]
    simp only [List.length_append, two, n2, show 7 - (2 + 2) = 3 by rfl, m3]; omega


/-! ## The Flow Label does not change what a packet means past its header -/

section Head

open FictionetSpec.Ip (Ipv6Config Ipv6Encodes Ipv6Valid Ipv6HasError ipv6Meaning ipv6Walk
  v6PayloadLength v6NextHeader v6Version v6JumboField v6ValidJumboField v6PacketPayloadLength
  v6Payload Ipv6Packet)

theorem drop4_byteAt {a b : List UInt8} (rest : a.drop 4 = b.drop 4) (i : Nat) (h : 4 ≤ i) :
    byteAt a i = byteAt b i := by
  have := congrArg (fun l => byteAt l (i - 4)) rest
  simp only [byteAt_drop', show 4 + (i - 4) = i by omega] at this
  exact this

theorem drop4_slice {a b : List UInt8} (rest : a.drop 4 = b.drop 4) (o n : Nat) (h : 4 ≤ o) :
    slice a o n = slice b o n := by
  simp only [slice]
  rw [show o = 4 + (o - 4) by omega, ← List.drop_drop, ← List.drop_drop, rest]

/-- Two packets that differ only in their first four octets (Version kept)
are equally valid and mean the same extension headers and tail. -/
theorem encodes_head (pc : Ipv6Config) (a b : List UInt8) (len : a.length = b.length)
    (rest : a.drop 4 = b.drop 4) (ver : byteAt a 0 / 16 = byteAt b 0 / 16) (q : Ipv6Packet)
    (enc : Ipv6Encodes pc q a) (off : 4 ≤ q.tail.offset)
    (noFrag : ∀ e ∈ q.exts, ∀ o m i, e.ext ≠ .fragment o m i) :
    ∃ q', Ipv6Encodes pc q' b ∧ q'.exts = q.exts ∧ q'.tail = q.tail := by
  have bi := drop4_byteAt rest
  have sl := drop4_slice rest
  have hpl : v6PayloadLength a = v6PayloadLength b := by
    simp only [v6PayloadLength, Interface.be16_eq, bi 4 (by omega), bi 5 (by omega)]
  have hnh : v6NextHeader a = v6NextHeader b := by
    simp only [v6NextHeader, bi 6 (by omega)]
  have hver : v6Version a = v6Version b := by simp only [v6Version, ver]
  have hj : v6JumboField a = v6JumboField b := by
    simp only [v6JumboField, hnh, len, bi 41 (by omega), sl 42 _ (by omega)]
  have hvj : v6ValidJumboField a = v6ValidJumboField b := by
    simp only [v6ValidJumboField, hj]
  have hppl : v6PacketPayloadLength a = v6PacketPayloadLength b := by
    simp only [v6PacketPayloadLength, hpl, hj]
  have hpay : v6Payload a = v6Payload b := by
    simp only [v6Payload, hppl, sl 40 _ (by omega)]
  have hw : ipv6Walk pc a = ipv6Walk pc b := by
    unfold ipv6Walk
    rw [hpl, hnh, hvj, len, bi 41 (by omega), sl 42 _ (by omega), hppl, hpay]
  have herr : ∀ e, Ipv6HasError pc a e ↔ Ipv6HasError pc b e := by
    intro e
    cases e <;> simp only [Ipv6HasError, len, hppl, hver, hw]
  obtain ⟨valid, lenEq, meaning, jumbo, alert, opts, ah, esp, frag⟩ := enc
  unfold ipv6Meaning at meaning
  split at meaning
  · rename_i guard
    split at meaning
    · rename_i tail hres
      simp only [Option.some.injEq] at meaning
      subst meaning
      refine ⟨{
          header := {
            trafficClass := BitVec.ofNat 8 (FictionetSpec.Ip.v6TrafficClass b),
            flowLabel := BitVec.ofNat 20 (FictionetSpec.Ip.v6FlowLabel b),
            payloadLength := BitVec.ofNat 16 (v6PayloadLength b),
            nextHeader := BitVec.ofNat 8 (v6NextHeader b),
            hopLimit := BitVec.ofNat 8 (FictionetSpec.Ip.v6HopLimit b),
            src := BitVec.ofNat 128 (FictionetSpec.Ip.v6Src b),
            dst := BitVec.ofNat 128 (FictionetSpec.Ip.v6Dst b) },
          exts := (ipv6Walk pc b).exts,
          tail := tail,
          body := slice b tail.offset (40 + v6PacketPayloadLength b - tail.offset) },
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [hw], rfl⟩
      · intro e h
        exact valid e ((herr e).mpr h)
      · rw [← len, ← hppl]; exact lenEq
      · unfold ipv6Meaning
        rw [← len, ← hppl, ← hver, iteT guard, ← hw, hres]
      · intro h
        rw [← hj] at h
        rw [← hnh, ← hpay]
        exact jumbo h
      · intro o h
        rw [← hw]
        exact alert o h
      · rw [← hw]; exact opts
      · intro o h
        have := ah o h
        simp only at this ⊢
        rw [← sl _ _ off, ← hppl]
        exact this
      · intro o h
        have := esp o h
        simp only at this ⊢
        rw [← sl _ _ off, ← hppl]
        exact this
      · intro e he o m i h
        rw [← hw] at he
        exact absurd h (noFrag e he o m i)
    · cases meaning
  · cases meaning

end Head


/-! ## Where the Per-Fragment headers end, and the fragments' Payload Length -/

/-- `perFragment6` only moves its end forward, and the last header it names
is the one it started with or one at or after its start. -/
theorem perFragment6_mono (P : List UInt8) :
    ∀ fuel nh pos finish field k f, perFragment6 P fuel nh pos finish field = some (k, f) →
      finish ≤ pos → finish ≤ k ∧ (f = field ∨ pos ≤ f) := by
  intro fuel
  induction fuel with
  | zero => intro nh pos finish field k f h; simp [perFragment6] at h
  | succ fuel ih =>
    intro nh pos finish field k f h fin
    rw [perFragment6] at h
    by_cases a : nh = 0 ∧ pos ≠ 0
    · rw [iteT a] at h; cases h
    rw [iteF a] at h
    by_cases b : ¬ (nh = 0 ∨ nh = 43 ∨ nh = 60)
    · rw [iteT b] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    rw [iteF b] at h
    by_cases c : P.length < pos + 2
    · rw [iteT c] at h; cases h
    rw [iteF c] at h
    by_cases d : P.length < pos + (8 + 8 * byteAt P (pos + 1))
    · rw [iteT d] at h; cases h
    rw [iteF d] at h
    have := ih _ _ _ _ _ _ h (by split <;> omega)
    by_cases e : nh = 60
    · simp only [e, ↓reduceIte] at this; omega
    · simp only [e, ↓reduceIte] at this; omega

/-- A request that starts with its own Hop-by-Hop header (protocol 0) has
that header among its Per-Fragment headers, and the last of them is it or
after it. -/
theorem split6_hbh (req : Send) (k f : Nat) (split : split6 req = some (k, f))
    (hbh : req.protocol = 0) :
    8 + 8 * byteAt req.payload 1 ≤ k ∧ (f = 0 ∨ 8 + 8 * byteAt req.payload 1 ≤ f) := by
  unfold split6 at split
  rw [hbh, perFragment6, iteF (by omega), iteF (by omega)] at split
  by_cases c : req.payload.length < 0 + 2
  · rw [iteT c] at split; cases split
  rw [iteF c] at split
  by_cases d : req.payload.length < 0 + (8 + 8 * byteAt req.payload (0 + 1))
  · rw [iteT d] at split; cases split
  rw [iteF d] at split
  simp only [show (0 : Nat) ≠ 60 by decide, ↓reduceIte, Nat.zero_add] at split
  have := perFragment6_mono req.payload _ _ _ _ _ k f split (Nat.le_refl _)
  omega

/-- A fragment packet carries no Jumbo option the protocol would read: its
base Next Header is 44 or the request's protocol, and a Hop-by-Hop header
it repeats is the request's own, which has none (`Fragments6`). -/
theorem fragment_noJumbo (P p : List UInt8) (k f proto : Nat)
    (long : 48 + k ≤ p.length) (p6 : byteAt p 6 = (if k = 0 then 44 else proto))
    (per : slice p 40 k = (P.take k).set f 44) (kn : k ≤ P.length)
    (hbh : proto = 0 → k ≠ 0 → 8 + 8 * byteAt P 1 ≤ k ∧ (f = 0 ∨ 8 + 8 * byteAt P 1 ≤ f))
    (noField : proto = 0 → jumboFieldFrom P P.length 2 (8 + 8 * byteAt P 1) = none) :
    FictionetSpec.Ip.v6JumboField p = none := by
  unfold FictionetSpec.Ip.v6JumboField
  by_cases zero : FictionetSpec.Ip.v6NextHeader p = 0 ∧ p.length ≥ 48 + 8 * byteAt p 41
  · rw [iteT zero]
    have six := zero.1
    simp only [FictionetSpec.Ip.v6NextHeader, p6] at six
    by_cases k0 : k = 0
    · simp [k0] at six
    rw [iteF k0] at six
    obtain ⟨S, fS⟩ := hbh six k0
    have at_ : ∀ j, j < k → j ≠ f → byteAt p (40 + j) = byteAt P j := by
      intro j hj ne
      have := congrArg (fun l => byteAt l j) per
      rw [byteAt_slice' _ _ _ _ hj, byteAt_set', iteF (by omega), byteAt_take_lt _ _ _ hj] at this
      exact this
    have b41 : byteAt p 41 = byteAt P 1 := at_ 1 (by omega) (by omega)
    have sl : slice p 42 (6 + 8 * byteAt p 41) = slice P 2 (8 + 8 * byteAt P 1 - 2) := by
      rw [b41]
      apply eq_of_byteAt
      · simp only [slice, List.length_take, List.length_drop]; omega
      intro j hj
      simp only [slice, List.length_take, List.length_drop] at hj
      rw [byteAt_slice' _ _ _ _ (by omega), byteAt_slice' _ _ _ _ (by omega),
        show 42 + j = 40 + (2 + j) by omega]
      exact at_ (2 + j) (by omega) (by omega)
    rw [sl]
    exact findJumbo_none P P.length 2 (8 + 8 * byteAt P 1) (by omega) (by omega) (noField six) 42
  · rw [iteF zero]

/-- The base Payload Length of a fragment packet without a Jumbo option. -/
theorem fragment_plen (p : List UInt8) (long : 48 ≤ p.length)
    (pl : payloadLength6 p = p.length - 40) (noJumbo : FictionetSpec.Ip.v6JumboField p = none) :
    be16 p 4 = p.length - 40 := by
  unfold payloadLength6 FictionetSpec.Ip.v6PacketPayloadLength at pl
  rw [noJumbo] at pl
  by_cases z : FictionetSpec.Ip.v6PayloadLength p = 0
  · rw [iteT z] at pl
    simp at pl
    omega
  · rw [iteF z] at pl
    exact pl


/-! ## `Fragments6`, read field by field -/

/-- What `Fragments6` says of each fragment packet. -/
structure PacketFacts (cfg : Config) (s : Machine) (req : Send) (id k f : Nat) (p : List UInt8) :
    Prop where
  long : 48 + k ≤ p.length
  short : p.length ≤ emtuS6 cfg s req.source req.destination
  version : byteAt p 0 / 16 = 6
  tos : byteAt p 0 % 16 * 16 + byteAt p 1 / 16 = req.tos
  src : source6 p = req.source
  dst : destination6 p = req.destination
  six : byteAt p 6 = (if k = 0 then 44 else req.protocol)
  seven : byteAt p 7 = req.hopLimit.getD s.hopLimit
  per : slice p 40 k = (req.payload.take k).set f 44
  plen : payloadLength6 p = p.length - 40
  next : fragNext p (40 + k) = (if k = 0 then req.protocol else byteAt req.payload f)
  reserved : byteAt p (41 + k) = 0
  res : be16 p (42 + k) % 8 / 2 = 0
  ident : fragId p (40 + k) = id
  finish : (piece6 p p.length (40 + k)).finish ≤ req.payload.length - k
  more : (piece6 p p.length (40 + k)).more = true ↔
    (piece6 p p.length (40 + k)).finish < req.payload.length - k
  align : (piece6 p p.length (40 + k)).more = true →
    (piece6 p p.length (40 + k)).bytes.length % 8 = 0
  nonempty : 0 < (piece6 p p.length (40 + k)).bytes.length
  included : (piece6 p p.length (40 + k)).start = 0 →
    headersIncluded cfg p p.length (40 + k) = true

theorem fragments6_facts {cfg : Config} {s : Machine} {req : Send} {id : Nat}
    {packets : List (List UInt8)} (fragments : Fragments6 cfg s req id packets) :
    req.payload.length ≤ 65535 ∧
    (req.protocol = 0 → jumboFieldFrom req.payload req.payload.length 2
      (8 + 8 * byteAt req.payload 1) = none) ∧
    id < 2 ^ 32 ∧ packets ≠ [] ∧
    (∀ p ∈ packets, ∀ q ∈ packets,
      FictionetSpec.Ip.v6FlowLabel p = FictionetSpec.Ip.v6FlowLabel q) ∧
    FictionetSpec.Ip.chainHasFragment req.protocol req.payload = false ∧
    ∃ k f, split6 req = some (k, f) ∧ (∀ p ∈ packets, PacketFacts cfg s req id k f p) ∧
      packets.Pairwise (fun a b =>
        Apart (piece6 a a.length (40 + k)) (piece6 b b.length (40 + k))) ∧
      Reassembles (packets.map (fun p => piece6 p p.length (40 + k)))
        (req.payload.length - k) (req.payload.drop k) := by
  obtain ⟨plen, jumbo, idlt, ne, flow, _, chf, k, f, split, each, apart, re⟩ := fragments
  refine ⟨plen, jumbo, idlt, ne, flow, chf, k, f, split, ?_, apart, re⟩
  intro p hp
  obtain ⟨long, short, version, tos, src, dst, six, seven, per, pl, next, reserved, res, ident,
    fin, more, align, nonempty, included⟩ := each p hp
  exact ⟨long, short, version, tos, src, dst, six, seven, per, pl, next, reserved, res, ident,
    fin, more, align, nonempty, included⟩

/-- The protocol's reading of a valid packet: its walk ends at the tail and
records its extension headers. -/
theorem encodes_walk (pc : FictionetSpec.Ip.Ipv6Config) (q : FictionetSpec.Ip.Ipv6Packet)
    (b : List UInt8) (enc : FictionetSpec.Ip.Ipv6Encodes pc q b) :
    (FictionetSpec.Ip.ipv6Walk pc b).result = .ok q.tail ∧
      q.exts = (FictionetSpec.Ip.ipv6Walk pc b).exts := by
  have meaning := enc.2.2.1
  unfold FictionetSpec.Ip.ipv6Meaning at meaning
  split at meaning
  · split at meaning
    · rename_i tail hres
      simp only [Option.some.injEq] at meaning
      subst meaning
      exact ⟨hres, rfl⟩
    · cases meaning
  · cases meaning

theorem foldl_add_length (l : List (List UInt8)) :
    (l.map List.length).foldl (· + ·) 0 = l.flatten.length := by
  have gen : ∀ (l : List (List UInt8)) a,
      (l.map List.length).foldl (· + ·) a = a + l.flatten.length := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih => intro a; simp only [List.map_cons, List.foldl_cons, ih, List.flatten_cons,
        List.length_append]; omega
  rw [gen]; simp


theorem drop4_plen (a b : List UInt8) (len : a.length = b.length) (rest : a.drop 4 = b.drop 4) :
    FictionetSpec.Ip.v6PacketPayloadLength a = FictionetSpec.Ip.v6PacketPayloadLength b ∧
      FictionetSpec.Ip.v6PayloadLength a = FictionetSpec.Ip.v6PayloadLength b := by
  have bi := drop4_byteAt rest
  have sl := drop4_slice rest
  have hpl : FictionetSpec.Ip.v6PayloadLength a = FictionetSpec.Ip.v6PayloadLength b := by
    simp only [FictionetSpec.Ip.v6PayloadLength, Interface.be16_eq, bi 4 (by omega),
      bi 5 (by omega)]
  have hnh : FictionetSpec.Ip.v6NextHeader a = FictionetSpec.Ip.v6NextHeader b := by
    simp only [FictionetSpec.Ip.v6NextHeader, bi 6 (by omega)]
  have hj : FictionetSpec.Ip.v6JumboField a = FictionetSpec.Ip.v6JumboField b := by
    simp only [FictionetSpec.Ip.v6JumboField, hnh, len, bi 41 (by omega), sl 42 _ (by omega)]
  exact ⟨by simp only [FictionetSpec.Ip.v6PacketPayloadLength, hpl, hj], hpl⟩

end IpSpec.Fragments6Agree

namespace IpSpec

open Fragments6Agree
open FictionetSpec.Ip (walkChain chainHasFragment chainHeaderSize Ipv6Tail byteAt be16 be32 slice
  natBytes overwrite)

/-- RFC 8200 4.5: every choice `Fragments6` admits, put in offset order, is
the protocol's `Ipv6Fragmentation` of the request's original packet, split
by the protocol's `Ipv6Split`.

`large` is `Fragmentable6`'s size test, the premise of
`Transition.sendFragments6` (without it `Fragments6` also admits a single
fragment, and `Ipv6Fragmentation` has two or more). `link` is RFC 8200 5's
minimum link MTU; on a reachable machine it holds by `Config.Valid.mtu6` and
`PathMtuValid` of every stored estimate (`emtuS6` is one of them, the first-hop
MTU or 1280). `valid` is the protocol relation's own domain: `Ipv6Split`
splits an original that the protocol encodes. The original the theorem names
is the request's packet (`Emits6`) with the fragments' Flow Label. -/
theorem fragments6_ipv6Fragmentation {cfg : Config} {s : Machine} {req : Send} {id : Nat}
    {packets : List (List UInt8)} (fragments : Fragments6 cfg s req id packets)
    (large : emtuS6 cfg s req.source req.destination < 40 + req.payload.length)
    (link : 1280 ≤ emtuS6 cfg s req.source req.destination)
    (valid : ∃ orig q, Emits6 s req orig ∧
      FictionetSpec.Ip.Ipv6Encodes (Interface.protocolConfig6 cfg) q orig) :
    ∃ orig upperLen parts ordered, Emits6 s req orig ∧
      FictionetSpec.Ip.Ipv6Split (Interface.protocolConfig6 cfg) upperLen orig parts ∧
      FictionetSpec.Ip.Ipv6Fragmentation (emtuS6 cfg s req.source req.destination)
        (BitVec.ofNat 32 id) parts ordered ∧ packets.Perm ordered := by
  obtain ⟨plen, jumboNo, idlt, ne, flow, chf, k, f, split, facts, apart, re⟩ :=
    fragments6_facts fragments
  obtain ⟨orig0, q, emits0, enc0⟩ := valid
  have sp : sendPayloadLength6 req = req.payload.length := by
    simp only [sendPayloadLength6]; rw [iteF (by omega)]; rfl
  obtain ⟨olen, over, otc, opl, ov6, ohop, osrc, odst, orest⟩ := emits0
  rw [iteF (by omega)] at orest ov6
  obtain ⟨o6, opay⟩ := orest
  rw [sp] at olen opl
  -- The fragments in offset order
  have dataEq : ∀ p ∈ packets, (piece6 p p.length (40 + k)).bytes = p.drop (48 + k) := by
    intro p hp
    simp only [piece6, slice, show 40 + k + 8 = 48 + k by omega]
    exact List.take_of_length_le (by simp)
  have dataLen : ∀ p ∈ packets, (piece6 p p.length (40 + k)).bytes.length = p.length - (48 + k) := by
    intro p hp; rw [dataEq p hp]; simp
  have kn : k ≤ req.payload.length := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil packets ne
    have := congrArg List.length (facts p hp).per
    have long := (facts p hp).long
    simp only [slice, List.length_take, List.length_drop, List.length_set] at this
    omega
  obtain ⟨O, perm, tiles⟩ := tiles_of_cover (fun p => piece6 p p.length (40 + k))
    (req.payload.length - k) packets 0 (Nat.zero_le _)
    (fun a ha => ⟨(facts a ha).nonempty, Nat.zero_le _, (facts a ha).finish⟩) apart
    (by
      intro pos _ lt
      have some : (req.payload.drop k)[pos]? = some ((req.payload.drop k)[pos]'(by simp; omega)) :=
        List.getElem?_eq_getElem _
      obtain ⟨fr, hfr, got⟩ := re.2 pos _ some
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hfr
      refine ⟨a, ha, ?_⟩
      simp only [Fragment.byteAt] at got
      split at got
      · rename_i le
        obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp got
        simp only [Fragment.finish]
        omega
      · cases got)
  have oct := tiles_reassembles (fun p => piece6 p p.length (40 + k)) _ packets O perm tiles _ re
  have memO : ∀ a ∈ O, a ∈ packets := fun a h => perm.mem_iff.mpr h
  have Oné : O ≠ [] := by
    intro h; subst h; exact ne (List.Perm.eq_nil perm)
  obtain ⟨p0, Ot, rfl⟩ := List.exists_cons_of_ne_nil Oné
  have p0m : p0 ∈ packets := memO p0 (List.mem_cons_self ..)
  have F0 := facts p0 p0m
  obtain ⟨st0, tilesT⟩ := tiles
  have two : Ot ≠ [] := by
    intro h
    subst h
    have fin : (piece6 p0 p0.length (40 + k)).finish = req.payload.length - k := tilesT
    simp only [Fragment.finish, st0, Nat.zero_add, dataLen p0 p0m] at fin
    have := F0.short
    have := F0.long
    omega
  -- The protocol's walk over the original
  have npos : FictionetSpec.Ip.v6PayloadLength orig0 ≠ 0 := by rw [ov6]; omega
  have ppl0 : FictionetSpec.Ip.v6PacketPayloadLength orig0 = req.payload.length := by
    unfold FictionetSpec.Ip.v6PacketPayloadLength; rw [iteF npos, ov6]
  have pay0 : FictionetSpec.Ip.v6Payload orig0 = req.payload := by
    unfold FictionetSpec.Ip.v6Payload; rw [ppl0]; simp only [slice, opay]
    exact List.take_of_length_le (Nat.le_refl _)
  have encW := encodes_walk _ q orig0 enc0
  have walkEq : FictionetSpec.Ip.ipv6Walk (Interface.protocolConfig6 cfg) orig0 =
      walkChain (Interface.protocolConfig6 cfg) req.payload.length req.protocol 6 true (40 + 0)
        (req.payload.drop 0) req.payload.length := by
    unfold FictionetSpec.Ip.ipv6Walk
    rw [iteF (fun h => npos h.1), ppl0, pay0, ov6]
    simp only [FictionetSpec.Ip.v6NextHeader, o6, Nat.add_zero, List.drop_zero]
  rw [walkEq] at encW
  obtain ⟨wok, qexts⟩ := encW
  obtain ⟨posW, out⟩ := walk_per (Interface.protocolConfig6 cfg) req.payload.length
    req.payload.length req.payload q.tail (req.payload.length + 1) 0 req.protocol 6 true 0 0
    (by omega) (by simp) (Nat.le_refl 0) wok (by simpa using chf)
  have sp6 : perFragment6 req.payload (req.payload.length + 1) req.protocol 0 0 0 = some (k, f) :=
    split
  rw [sp6] at out
  unfold PerOut at out
  -- What the Per-Fragment headers give: no Fragment header, the walk after them, and
  -- where the last of them is
  have shape : (k = 0 ∧ f = 0 ∧ ∀ e ∈ q.exts, IsDest e) ∨
      (∃ A e B, q.exts = A ++ e :: B ∧ (IsHbh e ∨ IsRouting e) ∧ e.pos = 40 + f ∧
        k = f + (8 + 8 * byteAt req.payload (f + 1)) ∧
        (∀ a ∈ A, a.pos + 1 ≤ 40 + f ∧ (IsHbh a ∨ IsDest a ∨ IsRouting a)) ∧
        (∀ b ∈ B, IsDest b ∧ 40 + k ≤ b.pos) ∧ (IsHbh e → A = [] ∧ f = 0) ∧
        Later (Interface.protocolConfig6 cfg) req.payload.length req.payload.length req.payload
          q.tail k f B) := by
    rcases out with ⟨r, dests⟩ | ⟨k', f', A, e, B, r, ex, kind, epos, kf, before, after, hbhE, later⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at r
      exact Or.inl ⟨r.1, r.2, by rw [qexts]; exact dests⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at r
      obtain ⟨rk, rf⟩ := r
      subst rk rf
      exact Or.inr ⟨A, e, B, by rw [qexts]; exact ex, kind, epos, kf, before, after, hbhE, later⟩
  have notFrag : ∀ {e : FictionetSpec.Ip.Ipv6ExtEntry}, (IsHbh e ∨ IsDest e ∨ IsRouting e) →
      ∀ o m i, e.ext ≠ .fragment o m i := by
    intro e kind o m i h
    rcases kind with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, y, z, hx⟩ <;> rw [hx] at h <;> cases h
  have noFragQ : ∀ e ∈ q.exts, ∀ o m i, e.ext ≠ .fragment o m i := by
    rcases shape with ⟨_, _, dests⟩ | ⟨A, e, B, ex, kind, _, _, before, after, _, _⟩
    · intro e he; exact notFrag (Or.inr (Or.inl (dests e he)))
    · intro x hx
      rw [ex] at hx
      rcases List.mem_append.mp hx with h | h
      · exact notFrag (before x h).2
      · rcases List.mem_cons.mp h with h | h
        · subst h; rcases kind with k1 | k1
          · exact notFrag (Or.inl k1)
          · exact notFrag (Or.inr (Or.inr k1))
        · exact notFrag (Or.inr (Or.inl (after x h).1))
  have fk : k ≠ 0 → f < k ∧ k = f + (8 + 8 * byteAt req.payload (f + 1)) := by
    intro k0
    rcases shape with ⟨h, _, _⟩ | ⟨_, _, _, _, _, _, kf, _⟩
    · exact absurd h k0
    · exact ⟨by omega, kf⟩
  have laterW : ∃ nhPos fh, (walkChain (Interface.protocolConfig6 cfg) req.payload.length
        (if k = 0 then req.protocol else byteAt req.payload f) nhPos fh (40 + k)
        (req.payload.drop k) req.payload.length).result = .ok q.tail ∧
      chainHasFragment (if k = 0 then req.protocol else byteAt req.payload f)
        (req.payload.drop k) = false := by
    rcases shape with ⟨k0, _, _⟩ | ⟨_, _, _, _, _, _, kf, _, _, _, ⟨nhPos, fh, lok, lchf, _⟩⟩
    · subst k0
      exact ⟨6, true, by simpa using wok, by simpa using chf⟩
    · have k0 : k ≠ 0 := by omega
      rw [iteF k0]
      exact ⟨nhPos, fh, lok, lchf⟩
  obtain ⟨nhPos, fh, lok, lchf⟩ := laterW
  -- The first fragment holds every header through the upper-layer header
  have d0 : (piece6 p0 p0.length (40 + k)).bytes = p0.drop (48 + k) := dataEq p0 p0m
  have octSplit : req.payload.drop k = p0.drop (48 + k) ++
      octets (fun p => piece6 p p.length (40 + k)) Ot := by
    rw [← oct]; simp only [octets, List.map_cons, List.flatten_cons, d0]
  have copy : p0.drop (48 + k) = (req.payload.drop k).take (p0.length - (48 + k)) := by
    rw [octSplit, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have incl := F0.included st0
  unfold headersIncluded at incl
  rw [F0.next, show 40 + k + 8 = 48 + k + 0 by omega] at incl
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp incl
  obtain ⟨lo, hi, chs⟩ := firstHeaderEnd_chain cfg p0 (req.payload.drop k) (48 + k) copy _ _ 0 e0 he0
  rw [List.drop_zero, Nat.add_zero] at chs
  have od : orig0.drop (40 + k) = req.payload.drop k := by rw [← opay, List.drop_drop]
  obtain ⟨upperLen, tfits, tend, toff⟩ := walk_tail (Interface.protocolConfig6 cfg)
    req.payload.length req.payload.length orig0 (orig0.length - (40 + k) + 1) (40 + k) (by omega)
    _ nhPos fh q.tail (e0 - (48 + k)) (by rw [od]; exact lok) (by rw [od]; exact lchf)
    (by rw [od]; exact chs)
  -- The original packet, with the fragments' Flow Label
  have p0len := F0.long
  have olen4 : 4 ≤ orig0.length := by omega
  have t4 : (p0.take 4).length = 4 := by simp; omega
  have orest : (p0.take 4 ++ orig0.drop 4).drop 4 = orig0.drop 4 := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
    simp
  have olenE : (p0.take 4 ++ orig0.drop 4).length = orig0.length := by
    simp only [List.length_append, t4, List.length_drop]; omega
  have ohead : ∀ i, i < 4 → byteAt (p0.take 4 ++ orig0.drop 4) i = byteAt p0 i := by
    intro i hi
    rw [Interface.byteAt_append_left _ _ _ (by omega), byteAt_take_lt _ _ _ hi]
  have obyte : ∀ i, 4 ≤ i → byteAt (p0.take 4 ++ orig0.drop 4) i = byteAt orig0 i :=
    drop4_byteAt (orest.trans rfl)
  have oslice : ∀ o n, 4 ≤ o → slice (p0.take 4 ++ orig0.drop 4) o n = slice orig0 o n :=
    drop4_slice orest
  obtain ⟨q', enc', qe, qt⟩ := encodes_head (Interface.protocolConfig6 cfg) orig0
    (p0.take 4 ++ orig0.drop 4) olenE.symm orest.symm
    (by rw [ohead 0 (by omega), F0.version, over]) q enc0 (by omega) noFragQ
  obtain ⟨pplE, plE⟩ := drop4_plen _ _ olenE orest
  have emits : Emits6 s req (p0.take 4 ++ orig0.drop 4) := by
    refine ⟨by rw [olenE, olen, sp], by rw [ohead 0 (by omega)]; exact F0.version,
      by rw [ohead 0 (by omega), ohead 1 (by omega)]; exact F0.tos,
      by unfold payloadLength6; rw [pplE, ppl0, sp],
      by rw [plE, ov6, iteF (by omega)],
      by rw [obyte 7 (by omega)]; exact ohop,
      by unfold source6; rw [oslice 8 16 (by omega)]; exact osrc,
      by unfold destination6; rw [oslice 24 16 (by omega)]; exact odst, ?_⟩
    rw [iteF (by omega)]
    refine ⟨by rw [obyte 6 (by omega)]; exact o6, ?_⟩
    rw [show 40 = 4 + 36 by rfl, ← List.drop_drop, orest, List.drop_drop]
    exact opay
  have odrop : ∀ o, 4 ≤ o → (p0.take 4 ++ orig0.drop 4).drop o = orig0.drop o := by
    intro o ho
    rw [show o = 4 + (o - 4) by omega, ← List.drop_drop, ← List.drop_drop, orest]
  have opayB : ∀ j, byteAt (p0.take 4 ++ orig0.drop 4) (40 + j) = byteAt req.payload j := by
    intro j
    rw [obyte _ (by omega), ← opay, byteAt_drop']
  refine ⟨p0.take 4 ++ orig0.drop 4, upperLen,
    ⟨(p0.take 4 ++ orig0.drop 4).take (40 + k), if k = 0 then 6 else 40 + f,
      slice (p0.take 4 ++ orig0.drop 4) (40 + k) (e0 - (48 + k)),
      slice (p0.take 4 ++ orig0.drop 4) (40 + k + (e0 - (48 + k)))
        ((p0.take 4 ++ orig0.drop 4).length - (40 + k + (e0 - (48 + k))))⟩,
    p0 :: Ot, emits, ?_, ?_, perm⟩
  · -- Ipv6Split
    refine ⟨q', enc', by rw [pplE, ppl0]; exact plen, by rw [qe]; exact noFragQ, ?_, ?_⟩
    · rw [qt]
      cases ht : q.tail with
      | upper nh o =>
        rw [ht] at tfits toff
        simp only [TailFits] at tfits
        simp only [Ipv6Tail.offset] at toff
        dsimp only
        rw [odrop o (by omega), olenE]
        exact tfits
      | ipsec nh o =>
        rw [ht] at tfits toff
        simp only [TailFits] at tfits
        simp only [Ipv6Tail.offset] at toff
        dsimp only
        rw [odrop o (by omega), olenE]
        exact tfits
      | noNext o =>
        rw [ht] at tfits
        exact tfits
      | fragmentData o =>
        rw [ht] at tfits
        exact tfits.elim
    · intro perEnd nhF fso
      have hFS : fso = 40 + k + (e0 - (48 + k)) := by
        rw [← tend]
        simp only [fso, qt]
        cases q.tail <;> rfl
      have hPE : perEnd = 40 + k := by
        simp only [perEnd, qe]
        rcases shape with ⟨k0, f0, dests⟩ | ⟨A, e, B, ex, kind, epos, kf, before, after, hbhE, _⟩
        · have nil : q.exts.filter (fun e => FictionetSpec.Ip.extRank e.ext = 2) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he
            obtain ⟨o, ho⟩ := dests e he
            simp [ho, FictionetSpec.Ip.extRank]
          rw [nil, k0]
          simp only [List.getLast?_nil]
          cases hq : q.exts with
          | nil => rfl
          | cons h t =>
            obtain ⟨o, ho⟩ := dests h (by rw [hq]; simp)
            simp [ho, FictionetSpec.Ip.extRank]
        · have fB : B.filter (fun e => FictionetSpec.Ip.extRank e.ext = 2) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb
            obtain ⟨o, ho⟩ := (after b hb).1
            simp [ho, FictionetSpec.Ip.extRank]
          rw [ex]
          rcases kind with ⟨o, ho⟩ | ⟨x, y, z, ho⟩
          · obtain ⟨A0, f0⟩ := hbhE ⟨o, ho⟩
            subst A0 f0
            rw [List.nil_append, List.filter_cons, fB]
            simp only [FictionetSpec.Ip.extRank, ho, List.head?_cons]
            simp only [show ¬ ((0 : Nat) = 2) by decide, decide_false, Bool.false_eq_true,
              ↓reduceIte, List.getLast?_nil]
            rw [epos, show 40 + 0 + 1 = 40 + 1 by rfl, opayB]
            simp only [Nat.zero_add] at kf
            generalize byteAt req.payload 1 = X at kf ⊢
            exact (show 8 + 8 * X + 40 = 40 + k by omega)
          · rw [List.filter_append, List.filter_cons, fB]
            simp only [FictionetSpec.Ip.extRank, ho]
            simp only [decide_true, ↓reduceIte, List.getLast?_append, List.getLast?_singleton,
              Option.some_or]
            rw [epos, show 40 + f + 1 = 40 + (f + 1) by omega, opayB]
            exact (show 40 + f + 8 + 8 * byteAt req.payload (f + 1) = 40 + k by omega)
      have hNF : nhF = if k = 0 then 6 else 40 + f := by
        simp only [nhF, hPE, qe]
        rcases shape with ⟨k0, f0, dests⟩ | ⟨A, e, B, ex, kind, epos, kf, before, after, hbhE, _⟩
        · have nil : q.exts.filter (fun e => e.pos + 1 ≤ 40 + k ∧ e.pos ≥ 40) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he
            have := posW e (by rw [← qexts]; exact he)
            simp only [decide_eq_true_eq]
            omega
          rw [nil, iteT k0]
          rfl
        · have k0 : k ≠ 0 := by omega
          rw [iteF k0, ex, List.filter_append, List.filter_cons]
          have fA : A.filter (fun e => e.pos + 1 ≤ 40 + k ∧ e.pos ≥ 40) = A := by
            rw [List.filter_eq_self]
            intro a ha
            have := (before a ha).1
            have := posW a (by rw [← qexts, ex]; simp [ha])
            simp only [decide_eq_true_eq]
            omega
          have fB : B.filter (fun e => e.pos + 1 ≤ 40 + k ∧ e.pos ≥ 40) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb
            have := (after b hb).2
            simp only [decide_eq_true_eq]
            omega
          rw [fA, fB, iteT (by simp only [decide_eq_true_eq]; omega)]
          simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
          exact epos
      rw [hPE, hNF, hFS]
      refine ⟨rfl, rfl, ?_, rfl⟩
      rw [show 40 + k + (e0 - (48 + k)) - (40 + k) = e0 - (48 + k) by omega]
  · -- Ipv6Fragmentation
    have hL : e0 - (48 + k) ≤ (piece6 p0 p0.length (40 + k)).bytes.length := by
      rw [dataLen p0 p0m]; omega
    have origLen : (p0.take 4 ++ orig0.drop 4).length = 40 + req.payload.length := by
      rw [olenE, olen]
    have origPay : (p0.take 4 ++ orig0.drop 4).drop 40 = req.payload := by
      rw [odrop 40 (by omega), opay]
    have extEq : slice (p0.take 4 ++ orig0.drop 4) (40 + k) (e0 - (48 + k)) =
        (piece6 p0 p0.length (40 + k)).bytes.take (e0 - (48 + k)) := by
      simp only [slice]
      rw [odrop _ (by omega), od, d0, copy, List.take_take]
      congr 1
      rw [d0] at hL
      simp only [List.length_drop] at hL
      omega
    have nhK : byteAt ((p0.take 4 ++ orig0.drop 4).take (40 + k)) (if k = 0 then 6 else 40 + f) =
        (if k = 0 then req.protocol else byteAt req.payload f) := by
      by_cases k0 : k = 0
      · rw [iteT k0, iteT k0, byteAt_take_lt _ _ _ (by omega), obyte 6 (by omega), o6]
      · rw [iteF k0, iteF k0, byteAt_take_lt _ _ _ (by have := (fk k0).1; omega), opayB]
    have flat : ∀ l : List (List UInt8), l.foldr (· ++ ·) [] = l.flatten := by
      intro l; induction l with
      | nil => rfl
      | cons x l ih => simp [List.foldr_cons, ih]
    have tilesAll : Tiles (fun p => piece6 p p.length (40 + k)) 0 (p0 :: Ot)
        (req.payload.length - k) := ⟨st0, tilesT⟩
    have finLe : (piece6 p0 p0.length (40 + k)).bytes.length ≤ req.payload.length - k := by
      have := F0.finish
      simp only [Fragment.finish, st0, Nat.zero_add] at this
      exact this
    unfold FictionetSpec.Ip.Ipv6Fragmentation
    intro firstNh
    have hFirst : firstNh = (if k = 0 then req.protocol else byteAt req.payload f) := nhK
    refine ⟨((piece6 p0 p0.length (40 + k)).bytes.drop (e0 - (48 + k))) ::
        Ot.map (fun p => (piece6 p p.length (40 + k)).bytes), ?_, by simp, link, ?_, ?_, ?_, ?_,
        ?_⟩
    · have : Ot.length ≠ 0 := fun h => two (List.eq_nil_of_length_eq_zero h)
      simp; omega
    · show 40 ≤ ((p0.take 4 ++ orig0.drop 4).take (40 + k)).length
      simp only [List.length_take, origLen]; omega
    · show (if k = 0 then 6 else 40 + f) < ((p0.take 4 ++ orig0.drop 4).take (40 + k)).length
      simp only [List.length_take, origLen]
      by_cases k0 : k = 0
      · rw [iteT k0]; omega
      · rw [iteF k0]; have := (fk k0).1; omega
    · show ((p0.take 4 ++ orig0.drop 4).take (40 + k)).length +
          (slice (p0.take 4 ++ orig0.drop 4) (40 + k) (e0 - (48 + k))).length +
          (slice (p0.take 4 ++ orig0.drop 4) (40 + k + (e0 - (48 + k)))
            ((p0.take 4 ++ orig0.drop 4).length - (40 + k + (e0 - (48 + k))))).length ≤ 65575
      simp only [slice, List.length_take, List.length_drop, origLen]
      omega
    · show _ = slice (p0.take 4 ++ orig0.drop 4) (40 + k + (e0 - (48 + k)))
          ((p0.take 4 ++ orig0.drop 4).length - (40 + k + (e0 - (48 + k))))
      rw [flat, List.flatten_cons]
      have rest : (Ot.map (fun p => (piece6 p p.length (40 + k)).bytes)).flatten =
          octets (fun p => piece6 p p.length (40 + k)) Ot := rfl
      rw [rest, ← List.drop_append_of_le_length hL, d0, ← octSplit]
      simp only [slice]
      rw [List.take_of_length_le (by simp), ← origPay, List.drop_drop, List.drop_drop]
      congr 1
      omega
    · intro i piece pkt hpiece hpkt
      have pm : pkt ∈ packets := memO pkt (List.mem_of_getElem? hpkt)
      have Fp := facts pkt pm
      have data : (if i = 0 then slice (p0.take 4 ++ orig0.drop 4) (40 + k) (e0 - (48 + k))
          else []) ++ piece = (piece6 pkt pkt.length (40 + k)).bytes := by
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hpkt hpiece
          subst hpkt hpiece
          rw [iteT rfl, extEq, List.take_append_drop]
        | succ j =>
          simp only [List.getElem?_cons_succ, List.getElem?_map] at hpkt hpiece
          rw [hpkt] at hpiece
          simp only [Option.map_some, Option.some.injEq] at hpiece
          subst hpiece
          rw [iteF (by omega), List.nil_append]
      have hstart : (if i = 0 then 0 else
          (slice (p0.take 4 ++ orig0.drop 4) (40 + k) (e0 - (48 + k))).length +
            (((((piece6 p0 p0.length (40 + k)).bytes.drop (e0 - (48 + k))) ::
              Ot.map (fun p => (piece6 p p.length (40 + k)).bytes)).take i).map
                List.length).foldl (· + ·) 0) = (piece6 pkt pkt.length (40 + k)).start := by
        have ts := tiles_start (fun p => piece6 p p.length (40 + k)) _ (p0 :: Ot) 0 tilesAll i pkt
          hpkt
        cases i with
        | zero => rw [iteT rfl, ts]; simp [octets]
        | succ j =>
          rw [iteF (by omega), ts, foldl_add_length, extEq]
          simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.length_take,
            List.length_drop, octets, List.map_cons, List.map_take]
          omega
      have hlast := tiles_last (fun p => piece6 p p.length (40 + k)) _ (p0 :: Ot) 0 tilesAll
        (fun a ha => (facts a (memO a ha)).nonempty) i pkt hpkt
      have plenP : be16 pkt 4 = pkt.length - 40 :=
        fragment_plen pkt (by have := Fp.long; omega) Fp.plen
          (fragment_noJumbo req.payload pkt k f req.protocol Fp.long Fp.six Fp.per kn
            (fun h0 _ => split6_hbh req k f split h0) jumboNo)
      have dEq := dataEq pkt pm
      intro before last ext start fragHdr per
      have hext : ext = (if i = 0 then slice (p0.take 4 ++ orig0.drop 4) (40 + k) (e0 - (48 + k))
          else []) := rfl
      have hst : start = (piece6 pkt pkt.length (40 + k)).start := hstart
      have hl : last ↔ (piece6 pkt pkt.length (40 + k)).finish = req.payload.length - k := by
        rw [hlast]; simp [last]
      have extPiece : ext ++ piece = pkt.drop (48 + k) := by rw [hext, data, dEq]
      have extLen : ext.length + piece.length = pkt.length - (48 + k) := by
        rw [← List.length_append, extPiece]; simp
      have plong := Fp.long
      have gstart : (piece6 pkt pkt.length (40 + k)).start = 8 * (be16 pkt (40 + k + 2) / 8) := rfl
      have gmore : (piece6 pkt pkt.length (40 + k)).more = (be16 pkt (40 + k + 2) % 2 == 1) := rfl
      have b16 := be16_lt pkt (40 + k + 2)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Fp.short⟩
      · rw [extPiece, ← dEq]; exact Fp.nonempty
      · intro nl
        have ne : (piece6 pkt pkt.length (40 + k)).finish ≠ req.payload.length - k :=
          fun h => nl (hl.mpr h)
        have more := Fp.more.mpr (by have := Fp.finish; omega)
        have := Fp.align more
        rw [extLen]
        rw [dataLen pkt pm] at this
        exact this
      · rw [hst, gstart]; omega
      · rw [hst, gstart]; omega
      · show ((p0.take 4 ++ orig0.drop 4).take (40 + k)).length - 40 + 8 + ext.length +
          piece.length ≤ 65535
        simp only [List.length_take, origLen]
        have := be16_lt pkt 4
        omega
      · have nhLt : (if k = 0 then req.protocol else byteAt req.payload f) < 256 := by
          rw [← Fp.next]; exact byteAt_lt' _ _
        have perV : per = overwrite (overwrite ((p0.take 4 ++ orig0.drop 4).take (40 + k))
            (if k = 0 then 6 else 40 + f) [44]) 4 (natBytes 2
              (((p0.take 4 ++ orig0.drop 4).take (40 + k)).length - 40 + 8 + ext.length +
                piece.length)) := rfl
        have fragV : fragHdr = [UInt8.ofNat firstNh, 0] ++
            natBytes 2 ((start / 8) * 8 + (if last then 0 else 1)) ++
            natBytes 4 (BitVec.ofNat 32 id).toNat := rfl
        have lenN : ((p0.take 4 ++ orig0.drop 4).take (40 + k)).length - 40 + 8 + ext.length +
            piece.length = pkt.length - 40 := by
          simp only [List.length_take, origLen]; omega
        have field : (start / 8) * 8 + (if last then 0 else 1) = be16 pkt (42 + k) := by
          rw [hst, gstart, show 40 + k + 2 = 42 + k by omega]
          have res := Fp.res
          by_cases la : last
          · rw [iteT la]
            have fin := hl.mp la
            have nm : (piece6 pkt pkt.length (40 + k)).more = false := by
              cases h : (piece6 pkt pkt.length (40 + k)).more
              · rfl
              · have := Fp.more.mp h; omega
            rw [gmore, show 40 + k + 2 = 42 + k by omega] at nm
            simp only [beq_eq_false_iff_ne, ne_eq] at nm
            omega
          · rw [iteF la]
            have ne : (piece6 pkt pkt.length (40 + k)).finish ≠ req.payload.length - k :=
              fun h => la (hl.mpr h)
            have more := Fp.more.mpr (by have := Fp.finish; omega)
            rw [gmore, show 40 + k + 2 = 42 + k by omega] at more
            simp only [beq_iff_eq] at more
            omega
        have head : ∀ j, j < 4 → byteAt pkt j = byteAt (p0.take 4 ++ orig0.drop 4) j := by
          intro j hj
          rw [ohead j hj]
          exact head4 pkt p0 (by rw [Fp.version, F0.version]) (by rw [Fp.tos, F0.tos])
            (flow pkt pm p0 p0m) j hj
        have perL := per_layout req.payload (p0.take 4 ++ orig0.drop 4) pkt k f req.protocol
          (req.hopLimit.getD s.hopLimit) req.source req.destination origLen origPay head
          (by rw [obyte 6 (by omega)]; exact o6) (by rw [obyte 7 (by omega)]; exact ohop)
          (by unfold source6; rw [oslice 8 16 (by omega)]; exact osrc)
          (by unfold destination6; rw [oslice 24 16 (by omega)]; exact odst) kn
          (fun k0 => (fk k0).1) Fp.long Fp.six Fp.seven Fp.src Fp.dst Fp.per plenP
        have fragL := frag_layout pkt k _ id Fp.long nhLt Fp.next Fp.reserved Fp.ident
        rw [perV, fragV, lenN, ← perL, field, hFirst, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt idlt, ← fragL, List.append_assoc, List.append_assoc, extPiece,
          show 48 + k = 40 + k + 8 by omega,
          show pkt.drop (40 + k + 8) = (pkt.drop (40 + k)).drop 8 by rw [List.drop_drop],
          List.take_append_drop,
          List.take_append_drop]

#print axioms fragments6_ipv6Fragmentation

end IpSpec

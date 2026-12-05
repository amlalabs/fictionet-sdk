import KeysProofs.Lemmas.ParseBase

open Aeneas Aeneas.Std Result fictionet_proto_keys
open KeysProofs.Effect KeysChecks KeysParseBase

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

noncomputable section

namespace KeysParseRsa

/-! ## Positive INTEGER helpers -/

theorem be_zero : ∀ (c : List UInt8) (a : Nat), be a c = 0 ↔ a = 0 ∧ ∀ x ∈ c, x = 0
  | [], a => by simp [be]
  | b :: c, a => by
    have := be_zero c (a * 256 + b.toNat)
    simp only [be, List.foldl] at this ⊢
    rw [this]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact UInt8.toNat_inj.mp (by simp; omega)
      · exact h2 x hx
    · rintro ⟨rfl, h2⟩
      have : b = 0 := h2 b (by simp); subst this
      exact ⟨by simp, fun x hx => h2 x (by simp [hx])⟩

theorem int_positive {c : List UInt8} {i : Int} (hc : Asn1Spec.IntegerContentOk c)
    (ht : Asn1Spec.twosComplement c = i) :
    ((c.headD 0).toNat < 128 ∧ c.any (· != 0)) ↔ 0 < i := by
  obtain ⟨hne, -⟩ := hc
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hlt := be_lt 0 (a :: rest)
  have hbe : Asn1Spec.bigEndian (a :: rest) = be 0 (a :: rest) := rfl
  have hpow : ((2 : Int) ^ (8 * (a :: rest).length)) = ((256 ^ (a :: rest).length : Nat) : Int) := by
    rw [pow_mul]; push_cast; norm_num
  subst ht
  simp only [Asn1Spec.twosComplement, hbe, List.headD_cons]
  by_cases ha : 128 ≤ a.toNat
  · simp only [ha, ↓reduceIte, hpow]
    constructor <;> intro h <;> omega
  · simp only [ha, ↓reduceIte, sub_zero]
    have hz := be_zero (a :: rest) 0
    constructor
    · rintro ⟨-, hany⟩
      have : be 0 (a :: rest) ≠ 0 := by
        intro h0
        obtain ⟨x, hx, hx0⟩ := List.any_eq_true.mp hany
        have hx1 := (hz.mp h0).2 x hx
        simp [hx1] at hx0
      omega
    · intro h
      refine ⟨by omega, ?_⟩
      apply List.any_eq_true.mpr
      by_contra hno
      simp only [not_exists, not_and, Bool.not_eq_true, bne_eq_false_iff_eq] at hno
      have : be 0 (a :: rest) = 0 := hz.mpr ⟨rfl, fun x hx => hno x hx⟩
      omega

/-! ## Running INTEGERs and OtherPrimeInfos -/

structure Agree (g g' : keys.Get) (p : Nat) (P' : keys.Frame) : Prop where
  depth : g'.depth = g.depth
  done : g'.done = false
  parent : g'.frames.val[p]? = some P'
  below : ∀ i, i < p → g'.frames.val[i]? = g.frames.val[i]?

theorem agree_trans {g g1 g2 : keys.Get} {p : Nat} {P1 P2 : keys.Frame} (h1 : Agree g g1 p P1)
    (h2 : Agree g1 g2 p P2) : Agree g g2 p P2 :=
  ⟨by rw [h2.depth, h1.depth], h2.done, h2.parent, fun i hi => by rw [h2.below i hi, h1.below i hi]⟩

theorem agree_refl (g : keys.Get) (p : Nat) (P : keys.Frame) (hd : g.done = false)
    (hp : g.frames.val[p]? = some P) : Agree g g p P := ⟨rfl, hd, hp, fun _ _ => rfl⟩

/-- Outcome of running a single INTEGER inside frame `p`. -/
structure IntRunOutcome (g : keys.Get) (h : Hdr) (sp : Span) (c : List UInt8) (i : Int)
    (p d : Usize) (P1 : keys.Frame) where
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  run : (primEvents h sp d c).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔ 0 < i
  afterOk : r = .Ok () → ∃ fs, Agree g g' p.val { P1 with fields := fs }

theorem run_int (g : keys.Get) (h : Hdr) (sp : Span) (c : List UInt8) (i : Int)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) c) i) (hl : c.length ≤ Usize.max)
    (p d d1 : Usize) (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1) (hlt : d1.val < 33)
    (hd : g.depth = d) (hdone : g.done = false) (P : keys.Frame) (hpar : g.frames.val[p.val]? = some P)
    (slot : Usize) (hslot : slot.val < 10) (P1 : keys.Frame)
    (hadv : keys.Frame.advance_tag P h.tag = ok (.Ok (.Integer, slot), P1)) :
    Nonempty (IntRunOutcome g h sp c i p d P1) := by
  obtain ⟨hok, htw⟩ := uint_contents hv
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (c.map octet) p d d1 hp hd1 hlt hd hdone P hpar .Integer slot P1
    hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Integer := hrf.kind
  have hfin := finish_integer_effect f hfk
  have hpos : (128 ≤ f.first.val ∨ f.nonzero = false) ↔ ¬ 0 < i := by
    rw [← int_positive hok htw]
    have hf : f.first.val = (c.headD 0).toNat := by rw [hrf.first]; cases c <;> simp [octet_val]
    have key : ∀ x : UInt8, (octet x != 0#u8) = (x != 0) := by
      intro x
      by_cases hx : x = 0
      · subst hx; rfl
      · have h1 : octet x ≠ 0#u8 := fun he => hx (UInt8.toNat_inj.mp (by
          have := congrArg UScalar.val he; rw [octet_val] at this; simpa using this))
        rw [(bne_iff_ne).mpr h1, (bne_iff_ne).mpr hx]
    have hn : f.nonzero = c.any (· != 0) := by
      rw [hrf.nonzero]; simp [fresh, List.any_map, Function.comp_def, key]
    rw [hf, hn]
    generalize c.any (fun x => x != 0) = b
    generalize (c.headD 0).toNat = n
    cases b <;> simp <;> omega
  have hpd : p.val ≠ d.val := by omega
  have hpar1 : ({ g with frames := (g.frames.set p P1).set d f, depth := d } : keys.Get).frames.val[p.val]? =
      some P1 := by
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len, hpd]; omega
  obtain ⟨fs, hfc⟩ := fc_plain_effect _ sp p d hp (by omega) _ f hpar1
    (by rw [hrf.slot]; simpa [fresh] using hslot) (hfk ▸ .integer)
  by_cases hb : 128 ≤ f.first.val ∨ f.nonzero = false
  · rw [if_pos hb] at hfin
    have hrun' := hrun (.Err .Integer) (.Ok f) g hfin (fun h => absurd h (by simp))
    exact ⟨{
      r := .Err .Integer, g' := _, run := hrun'
      okIff := ⟨fun h => absurd h (by simp), fun h => absurd h (hpos.mp hb)⟩
      afterOk := fun h => absurd h (by simp)
    }⟩
  · rw [if_neg hb] at hfin
    have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
    refine ⟨{
      r := .Ok (), g' := _, run := hrun'
      okIff := ⟨fun _ => by by_contra hh; exact hb (hpos.mpr hh), fun _ => rfl⟩
      afterOk := fun _ => ⟨fs,
        { depth := by simp [hd]
          done := rfl
          parent := by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len, hpd]; omega
          below := ?_ }⟩
    }⟩
    intro j hj
    simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
    split_ifs <;> first | omega | rfl

/-- Outcome of running a list of INTEGERs inside frame `p`. -/
structure IntsRunOutcome (sp : Span) (p d : Usize) (P : keys.Frame)
    (items : List (Hdr × List UInt8)) (values : List Int) (g : keys.Get) (j : Usize) where
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  run : (items.flatMap (fun it => primEvents it.1 sp d it.2)).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔ ∀ i ∈ values, 0 < i
  afterOk : r = .Ok () → ∃ fs' j', j'.val = j.val + items.length ∧
    Agree g g' p.val { P with next := j', fields := fs' }

theorem run_ints (sp : Span) (p d d1 : Usize) (hp : d.val = p.val + 1) (hd1 : d1.val = d.val + 1)
    (hlt : d1.val < 33) (P : keys.Frame) (lo hi : Nat) (hhi : hi < 10)
    (hadvF : ∀ (fs : Std.Array Span 10#usize) (j : Usize) (h : Hdr), h.tag = univ 2#u32 → lo ≤ j.val → j.val ≤ hi →
      ∃ j1 : Usize, j1.val = j.val + 1 ∧
        keys.Frame.advance_tag { P with next := j, fields := fs } h.tag =
          ok (.Ok (.Integer, j), { P with next := j1, fields := fs })) :
    ∀ (items : List (Hdr × List UInt8)) (values : List Int),
      List.Forall₂ (fun it i => it.1.tag = univ 2#u32 ∧
        Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) items values →
      ∀ (g : keys.Get) (fs : Std.Array Span 10#usize) (j : Usize), g.depth = d → g.done = false →
        g.frames.val[p.val]? = some { P with next := j, fields := fs } → lo ≤ j.val →
        j.val + items.length ≤ hi + 1 →
        Nonempty (IntsRunOutcome sp p d P items values g j)
  | [], [], .nil, g, fs, j, _, hdone, hpar, _, _ =>
    ⟨{ r := .Ok (), g' := g, run := rfl, okIff := by simp,
       afterOk := fun _ => ⟨fs, j, by simp, agree_refl g _ _ hdone hpar⟩ }⟩
  | it :: items, i :: values, .cons ⟨ht, hv, hl⟩ hrest, g, fs, j, hd, hdone, hpar, hlo, hle => by
    obtain ⟨j1, hj1, hadv⟩ := hadvF fs j it.1 ht hlo (by simp at hle; omega)
    obtain ⟨o1⟩ := run_int g it.1 sp it.2 i hv hl p d d1 hp hd1 hlt hd hdone _ hpar j
      (by simp at hle; omega) _ hadv
    by_cases hr1 : o1.r = .Ok ()
    · obtain ⟨fs1, hag1⟩ := o1.afterOk hr1
      have hrun1 := o1.run; rw [hr1] at hrun1
      obtain ⟨o2⟩ := run_ints sp p d d1 hp hd1 hlt P lo hi hhi hadvF items values hrest o1.g' fs1
        j1 (by rw [hag1.depth, hd]) hag1.done hag1.parent (by omega) (by simp at hle; omega)
      refine ⟨{
        r := o2.r, g' := o2.g'
        run := by simp only [List.flatMap_cons]; rw [fold_app_ok _ _ g o1.g' hrun1, o2.run]
        okIff := ?_
        afterOk := fun h => by
          obtain ⟨fs2, j2, hj2, hag2⟩ := o2.afterOk h
          exact ⟨fs2, j2, by simp; omega, agree_trans hag1 hag2⟩
      }⟩
      rw [o2.okIff]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact o1.okIff.mp hr1
        · exact h x hx
      · intro h x hx; exact h x (List.mem_cons_of_mem _ hx)
    · exact ⟨{
        r := o1.r, g' := o1.g'
        run := by simp only [List.flatMap_cons]; exact fold_app_err _ _ g o1.g' o1.r hr1 o1.run
        okIff := ⟨fun h => absurd h hr1, fun h => absurd (o1.okIff.mpr (h i (by simp))) hr1⟩
        afterOk := fun h => absurd h hr1
      }⟩

theorem usize_succ (j : Usize) (hj : j.val ≤ 16) : ∃ j1 : Usize, j1.val = j.val + 1 := by
  obtain ⟨z, -, hzv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := j) (y := 1#usize) (by have := usize_max_ge'; simp; omega))
  exact ⟨z, by scalar_tac⟩

theorem rsa_adv (P : keys.Frame) (hk : P.kind = .RsaPrivateKey) (fs : Std.Array Span 10#usize) (j : Usize)
    (h : Hdr) (ht : h.tag = univ 2#u32) (h1 : 1 ≤ j.val) (h8 : j.val ≤ 8) :
    ∃ j1 : Usize, j1.val = j.val + 1 ∧
      keys.Frame.advance_tag { P with next := j, fields := fs } h.tag =
        ok (.Ok (.Integer, j), { P with next := j1, fields := fs }) := by
  obtain ⟨j1, hj1⟩ := usize_succ j (by omega)
  refine ⟨j1, hj1, ?_⟩
  rw [adv_rsa_int_effect _ _ (by simp [hk]) (by simpa using h1) (by simpa using h8)]
  rw [finish_tag_effect _ _ _ _ j1 (by simpa using hj1)]
  simp [kindTag, ht]

theorem opi_adv (P : keys.Frame) (hk : P.kind = .OtherPrimeInfo) (fs : Std.Array Span 10#usize) (j : Usize)
    (h : Hdr) (ht : h.tag = univ 2#u32) (h0 : 0 ≤ j.val) (h2 : j.val ≤ 2) :
    ∃ j1 : Usize, j1.val = j.val + 1 ∧
      keys.Frame.advance_tag { P with next := j, fields := fs } h.tag =
        ok (.Ok (.Integer, j), { P with next := j1, fields := fs }) := by
  obtain ⟨j1, hj1⟩ := usize_succ j (by omega)
  refine ⟨j1, hj1, ?_⟩
  rw [adv_opi_int_effect _ _ (by simp [hk]) (by simpa using h2)]
  rw [finish_tag_effect _ _ _ _ j1 (by simpa using hj1)]
  simp [kindTag, ht]

def opiEvents (ho : Hdr) (sp : Span) (ints : List (Hdr × List UInt8)) : List Ev :=
  ([((.More (.Header ho sp 2#usize), none) : Ev)] ++ ints.flatMap (fun it => primEvents it.1 sp 3#usize it.2)) ++
    [((.More (.End ho.tag sp 2#usize), none) : Ev)]

/-- Outcome of running one OtherPrimeInfo. -/
structure OpiRunOutcome (g : keys.Get) (S : keys.Frame) (ho : Hdr) (sp : Span)
    (ints : List (Hdr × List UInt8)) (o : Keys.OtherPrimeInfo) where
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  run : (opiEvents ho sp ints).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔ 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient
  afterOk : r = .Ok () → ∃ fs, Agree g g' 1 { S with next := 1#usize, fields := fs }

theorem run_opi (g : keys.Get) (S : keys.Frame) (hS : S.kind = .OtherPrimeInfos)
    (hd : g.depth = 2#usize) (_hdone : g.done = false) (hpar : g.frames.val[1]? = some S)
    (ho : Hdr) (hto : ho.tag = univ 16#u32 true) (sp : Span) (ints : List (Hdr × List UInt8))
    (o : Keys.OtherPrimeInfo)
    (hints : List.Forall₂ (fun it i => it.1.tag = univ 2#u32 ∧
        Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) ints
      [o.prime, o.exponent, o.coefficient]) :
    Nonempty (OpiRunOutcome g S ho sp ints o) := by
  have hadv : keys.Frame.advance_tag S ho.tag =
      ok (.Ok (.OtherPrimeInfo, 0#usize), { S with next := 1#usize }) := by
    rw [adv_opis_effect _ _ hS, finish_tag_effect _ _ _ _ 1#usize (by simp)]
    simp [kindTag, hto]
  have he := event_child_effect g ho sp 1#usize 2#usize 3#usize hd (by simp) (by simp) (by simp) S hpar _ _ _
    hadv (by decide)
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { g with frames := (g.frames.set 1#usize { S with next := 1#usize }).set 2#usize (fresh .OtherPrimeInfo 0#usize),
                    depth := 3#usize, done := false } := ⟨_, rfl⟩
  have h1 : [((.More (.Header ho sp 2#usize), none) : Ev)].foldlM stepBase (.Ok (), g) = ok (.Ok (), g1) := by
    rw [fold_one]; simp [stepBase, he, hg1]
  have hlen3 : ints.length = 3 := by have := hints.length_eq; simpa using this
  obtain ⟨o2⟩ := run_ints sp 2#usize 3#usize 4#usize (by simp) (by simp) (by simp)
    (fresh .OtherPrimeInfo 0#usize) 0 2 (by decide)
    (fun fs j h ht h0 h2 => opi_adv _ rfl fs j h ht h0 h2) ints _ hints g1
    (fresh .OtherPrimeInfo 0#usize).fields 0#usize (by rw [hg1]) (by rw [hg1])
    (by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]; rfl) (by simp) (by simp [hlen3])
  have hpos : (∀ i ∈ [o.prime, o.exponent, o.coefficient], 0 < i) ↔
      (0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient) := by simp
  by_cases hr2 : o2.r = .Ok ()
  · obtain ⟨fs2, j2, hj2, hag2⟩ := o2.afterOk hr2
    have hrun2 := o2.run; rw [hr2] at hrun2
    have hp1 := o2.okIff.mp hr2
    have hO : o2.g'.frames.val[2]? = some { fresh .OtherPrimeInfo 0#usize with next := j2, fields := fs2 } :=
      hag2.parent
    have hfin := finish_opi_effect { fresh .OtherPrimeInfo 0#usize with next := j2, fields := fs2 } rfl
    have hj3 : j2.val = 3 := by simp [hlen3] at hj2; omega
    simp only [hj3, ↓reduceIte] at hfin
    have hS1 : ({ o2.g' with depth := 2#usize } : keys.Get).frames.val[(1#usize).val]? =
        some { S with next := 1#usize } := by
      have := hag2.below 1 (by decide)
      have h11 : (1#usize : Usize).val = 1 := by simp
      simp only [h11] at this ⊢
      rw [this]; simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]
    obtain ⟨fs3, hfc3⟩ := fc_plain_effect _ sp 1#usize 2#usize (by simp) (by simp) _
      { fresh .OtherPrimeInfo 0#usize with next := j2, fields := fs2 } hS1 (by simp [fresh])
      .otherPrimeInfo
    have hd2 : o2.g'.depth = 3#usize := by rw [hag2.depth, hg1]
    have he3 := step_end_child o2.g' ho.tag sp 2#usize 3#usize hd2 (by simp) (by simp) (by simp) _ hO _ hfin _ _
      (fun _ => hfc3)
    obtain ⟨g3, hs3, hag3⟩ : ∃ g3, stepBase (.Ok (), o2.g') (.More (.End ho.tag sp 2#usize), none) = ok (.Ok (), g3) ∧
        Agree g g3 1 { S with next := 1#usize, fields := fs3 } := by
      refine ⟨_, he3,
        { depth := by simp [hd]
          done := rfl
          parent := by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
          below := ?_ }⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 := hag2.below 0 (by decide)
      simp [Std.Array.set_val_eq, List.getElem?_set, frames_len] at h0 ⊢
      rw [h0]; simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]
    exact ⟨{
      r := .Ok (), g' := g3
      run := by unfold opiEvents; rw [fold_app_ok _ _ g o2.g' (by rw [fold_app_ok _ _ g g1 h1, hrun2]), fold_one, hs3]
      okIff := ⟨fun _ => hpos.mp hp1, fun _ => rfl⟩
      afterOk := fun _ => ⟨fs3, hag3⟩
    }⟩
  · exact ⟨{
      r := o2.r, g' := o2.g'
      run := by unfold opiEvents; exact fold_app_err _ _ g o2.g' o2.r hr2 (by rw [fold_app_ok _ _ g g1 h1, o2.run])
      okIff := ⟨fun h => absurd h hr2, fun h => absurd (o2.okIff.mpr (hpos.mpr h)) hr2⟩
      afterOk := fun h => absurd h hr2
    }⟩

def OpiItem (it : Hdr × List (Hdr × List UInt8)) (o : Keys.OtherPrimeInfo) : Prop :=
  it.1.tag = univ 16#u32 true ∧
    List.Forall₂ (fun it i => it.1.tag = univ 2#u32 ∧
      Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) it.2
      [o.prime, o.exponent, o.coefficient]

/-- Outcome of running a list of OtherPrimeInfo items. -/
structure OpiListOutcome (sp : Span) (items : List (Hdr × List (Hdr × List UInt8)))
    (os : List Keys.OtherPrimeInfo) (g : keys.Get) (n : Usize) where
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  run : (items.flatMap (fun it => opiEvents it.1 sp it.2)).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔ ∀ o ∈ os, 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient
  afterOk : r = .Ok () → ∃ fs', Agree g g' 1
    { fresh .OtherPrimeInfos 9#usize with next := if items = [] then n else 1#usize, fields := fs' }

theorem run_opi_list (sp : Span) :
    ∀ (items : List (Hdr × List (Hdr × List UInt8))) (os : List Keys.OtherPrimeInfo),
      List.Forall₂ OpiItem items os →
      ∀ (g : keys.Get) (n : Usize) (fs : Std.Array Span 10#usize), g.depth = 2#usize → g.done = false →
        g.frames.val[1]? = some { fresh .OtherPrimeInfos 9#usize with next := n, fields := fs } →
        Nonempty (OpiListOutcome sp items os g n)
  | [], [], .nil, g, n, fs, _, hdone, hpar =>
    ⟨{ r := .Ok (), g' := g, run := rfl, okIff := by simp,
       afterOk := fun _ => ⟨fs, by simpa using agree_refl g 1 _ hdone hpar⟩ }⟩
  | it :: items, o :: os, .cons ⟨hto, hints⟩ hrest, g, n, fs, hd, hdone, hpar => by
    obtain ⟨o1⟩ := run_opi g _ rfl hd hdone hpar it.1 hto sp it.2 o hints
    by_cases hr1 : o1.r = .Ok ()
    · obtain ⟨fs1, hag1⟩ := o1.afterOk hr1
      have hrun1 := o1.run; rw [hr1] at hrun1
      obtain ⟨o2⟩ := run_opi_list sp items os hrest o1.g' 1#usize fs1 (by rw [hag1.depth, hd])
        hag1.done hag1.parent
      refine ⟨{
        r := o2.r, g' := o2.g'
        run := by simp only [List.flatMap_cons]; rw [fold_app_ok _ _ g o1.g' hrun1, o2.run]
        okIff := ?_
        afterOk := fun h => by
          obtain ⟨fs2, hag2⟩ := o2.afterOk h
          exact ⟨fs2, by simpa using agree_trans hag1 hag2⟩
      }⟩
      rw [o2.okIff]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact o1.okIff.mp hr1
        · exact h x hx
      · intro h x hx; exact h x (List.mem_cons_of_mem _ hx)
    · exact ⟨{
        r := o1.r, g' := o1.g'
        run := by simp only [List.flatMap_cons]; exact fold_app_err _ _ g o1.g' o1.r hr1 o1.run
        okIff := ⟨fun h => absurd h hr1, fun h => absurd (o1.okIff.mpr (h o (by simp))) hr1⟩
        afterOk := fun h => absurd h hr1
      }⟩

def opisEvents (hs : Hdr) (sp : Span) (items : List (Hdr × List (Hdr × List UInt8))) : List Ev :=
  ([((.More (.Header hs sp 1#usize), none) : Ev)] ++ items.flatMap (fun it => opiEvents it.1 sp it.2)) ++
    [((.More (.End hs.tag sp 1#usize), none) : Ev)]

/-- Outcome of running otherPrimeInfos at depth 1. -/
structure OpisRunOutcome (g : keys.Get) (R : keys.Frame) (hs : Hdr) (sp : Span)
    (items : List (Hdr × List (Hdr × List UInt8))) (os : List Keys.OtherPrimeInfo) where
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  run : (opisEvents hs sp items).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔ os ≠ [] ∧ ∀ o ∈ os, 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient
  afterOk : r = .Ok () → ∃ fs, At g' { R with next := 10#usize, fields := fs }

theorem run_opis (g : keys.Get) (R : keys.Frame) (hat : At g R) (hk : R.kind = .RsaPrivateKey)
    (hn : R.next = 9#usize) (hs : Hdr) (hts : hs.tag = univ 16#u32 true) (sp : Span)
    (items : List (Hdr × List (Hdr × List UInt8))) (os : List Keys.OtherPrimeInfo)
    (hitems : List.Forall₂ OpiItem items os) :
    Nonempty (OpisRunOutcome g R hs sp items os) := by
  have hadv : keys.Frame.advance_tag R hs.tag =
      ok (.Ok (.OtherPrimeInfos, 9#usize), { R with next := 10#usize }) := by
    rw [adv_rsa9_effect _ _ hk hn, finish_tag_effect _ _ _ _ 10#usize (by simp)]
    simp [kindTag, hts]
  have he := event_child_effect g hs sp 0#usize 1#usize 2#usize hat.depth (by simp) (by simp) (by simp)
    R hat.frame _ _ _ hadv (by decide)
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { g with frames := (g.frames.set 0#usize { R with next := 10#usize }).set 1#usize (fresh .OtherPrimeInfos 9#usize),
                    depth := 2#usize, done := false } := ⟨_, rfl⟩
  have h1 : [((.More (.Header hs sp 1#usize), none) : Ev)].foldlM stepBase (.Ok (), g) = ok (.Ok (), g1) := by
    rw [fold_one]; simp [stepBase, he, hg1]
  obtain ⟨o2⟩ := run_opi_list sp items os hitems g1 0#usize (fresh .OtherPrimeInfos 9#usize).fields
    (by rw [hg1]) (by rw [hg1]) (by simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]; rfl)
  have hlen := hitems.length_eq
  by_cases hr2 : o2.r = .Ok ()
  · obtain ⟨fs2, hag2⟩ := o2.afterOk hr2
    have hrun2 := o2.run; rw [hr2] at hrun2
    have hall := o2.okIff.mp hr2
    have hfin := finish_opis_effect
      { fresh .OtherPrimeInfos 9#usize with next := if items = [] then 0#usize else 1#usize, fields := fs2 } rfl
    have hR : ({ o2.g' with depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? =
        some { R with next := 10#usize } := by
      have := hag2.below 0 (by decide)
      have h00 : (0#usize : Usize).val = 0 := by simp
      simp only [h00] at this ⊢
      rw [this]; simp [hg1, Std.Array.set_val_eq, List.getElem?_set, frames_len]
    obtain ⟨fs3, hfc3⟩ := fc_plain_effect _ sp 0#usize 1#usize (by simp) (by simp) _
      { fresh .OtherPrimeInfos 9#usize with next := if items = [] then 0#usize else 1#usize, fields := fs2 } hR
      (by simp [fresh]) .otherPrimeInfos
    have hd2 : o2.g'.depth = 2#usize := by rw [hag2.depth, hg1]
    by_cases he0 : items = []
    · subst he0
      have hos : os = [] := by cases os <;> simp_all
      simp only [↓reduceIte] at hfin
      have h00 : (0#usize : Usize).val = 0 := by simp
      simp only [h00, ↓reduceIte] at hfin
      have he3 := step_end_child o2.g' hs.tag sp 1#usize 2#usize hd2 (by simp) (by simp) (by simp) _ hag2.parent _ hfin
        (.Ok { fresh .OtherPrimeInfos 9#usize with next := 0#usize, fields := fs2 }) o2.g' (fun h => absurd h (by simp))
      exact ⟨{
        r := .Err .Shape, g' := _
        run := by unfold opisEvents; rw [fold_app_ok _ _ g o2.g' (by rw [fold_app_ok _ _ g g1 h1, hrun2]), fold_one, he3]
        okIff := ⟨fun h => absurd h (by simp), fun h => absurd hos h.1⟩
        afterOk := fun h => absurd h (by simp)
      }⟩
    · simp only [he0, ↓reduceIte] at hfin hag2 hfc3
      have h11 : (1#usize : Usize).val = 1 := by simp
      simp only [h11] at hfin
      simp only [show ¬ (1 = 0) from by omega, ↓reduceIte] at hfin
      have he3 := step_end_child o2.g' hs.tag sp 1#usize 2#usize hd2 (by simp) (by simp) (by simp) _ hag2.parent _ hfin
        _ _ (fun _ => hfc3)
      have hos : os ≠ [] := by intro h; subst h; cases items <;> simp_all
      obtain ⟨g3, hs3, hat3⟩ : ∃ g3, stepBase (.Ok (), o2.g') (.More (.End hs.tag sp 1#usize), none) = ok (.Ok (), g3) ∧
          At g3 { R with next := 10#usize, fields := fs3 } :=
        ⟨_, he3, { depth := rfl, done := rfl, frame := by simp [Std.Array.set_val_eq, List.getElem?_set, frames_len] }⟩
      exact ⟨{
        r := .Ok (), g' := g3
        run := by unfold opisEvents; rw [fold_app_ok _ _ g o2.g' (by rw [fold_app_ok _ _ g g1 h1, hrun2]), fold_one, hs3]
        okIff := ⟨fun _ => ⟨hos, hall⟩, fun _ => rfl⟩
        afterOk := fun _ => ⟨fs3, hat3⟩
      }⟩
  · exact ⟨{
      r := o2.r, g' := o2.g'
      run := by unfold opisEvents; exact fold_app_err _ _ g o2.g' o2.r hr2 (by rw [fold_app_ok _ _ g g1 h1, o2.run])
      okIff := ⟨fun h => absurd h hr2, fun h => absurd (o2.okIff.mpr h.2) hr2⟩
      afterOk := fun h => absurd h hr2
    }⟩

/-- Outcome of running the version INTEGER of an RSAPrivateKey. -/
structure RsaVersionOutcome (g : keys.Get) (parent : keys.Frame) (h : Hdr) (sp : Span)
    (vc : List UInt8) (v : Int) where
  r : core.result.Result Unit keys.Error
  g' : keys.Get
  run : (primEvents h sp 1#usize vc).foldlM stepBase (.Ok (), g) = ok (r, g')
  okIff : r = .Ok () ↔ (v = 0 ∨ v = 1)
  afterOk : r = .Ok () → ∃ fs ver, (ver.val : Int) = v ∧
    At g' { parent with next := 1#usize, version := ver, fields := fs }

theorem run_version_rsa (g : keys.Get) (parent : keys.Frame) (hat : At g parent)
    (hk : parent.kind = .RsaPrivateKey) (hn : parent.next = 0#usize) (h : Hdr)
    (ht : h.tag = univ 2#u32) (sp : Span) (vc : List UInt8) (v : Int)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) v) (hl : vc.length ≤ Usize.max) :
    Nonempty (RsaVersionOutcome g parent h sp vc v) := by
  obtain ⟨hok, htw⟩ := uint_contents hv
  have hadv : keys.Frame.advance_tag parent h.tag =
      ok (.Ok (.Version, 0#usize), { parent with next := 1#usize }) := by
    rw [adv_rsa0_effect _ _ hk hn, finish_tag_effect _ _ _ _ 1#usize (by simp)]
    simp [kindTag, ht]
  obtain ⟨f, hrf, hrun⟩ := run_prim g h sp (vc.map octet) 0#usize 1#usize 2#usize (by simp) (by simp)
    (by simp) hat.depth hat.done parent hat.frame .Version 0#usize _ hadv (by decide) (by simpa using hl)
  have hfk : f.kind = .Version := hrf.kind
  have hlen : f.length.val = vc.length := by rw [hrf.length]; simp
  have hfirst : f.first = (vc.map octet).headD 0#u8 := hrf.first
  have hfin := finish_version_effect f hfk
  have hcond : (f.length.val = 1 ∧ f.first.val ≤ 1) ↔ (v = 0 ∨ v = 1) := by
    rw [← htw, version_contents hok, hlen]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      rw [hfirst] at h2; simp only [List.map_cons, List.map_nil, List.headD_cons, octet_val] at h2
      exact ⟨a, rfl, h2⟩
    · rintro ⟨a, rfl, ha⟩
      refine ⟨rfl, ?_⟩
      rw [hfirst]; simp only [List.map_cons, List.map_nil, List.headD_cons, octet_val]; exact ha
  by_cases hc : f.length.val = 1 ∧ f.first.val ≤ 1
  · rw [if_pos hc] at hfin
    have hpar : ({ g with
        frames := (g.frames.set 0#usize { parent with next := 1#usize }).set 1#usize f
        depth := 1#usize } : keys.Get).frames.val[(0#usize).val]? = some { parent with next := 1#usize } := by
      simp [Std.Array.set_val_eq, List.getElem?_set, frames_len]
    obtain ⟨fs, hfc⟩ := fc_version_effect _ sp 0#usize 1#usize (by simp) (by simp) _ f hpar
      (by rw [hrf.slot]; simp [fresh]) hfk (by simp [hk])
    have hrun' := hrun (.Ok ()) _ _ hfin (fun _ => hfc)
    refine ⟨{
      r := .Ok (), g' := _, run := hrun'
      okIff := ⟨fun _ => hcond.mp hc, fun _ => rfl⟩
      afterOk := fun _ => ⟨fs, f.first, ?_, ?_⟩
    }⟩
    · obtain ⟨a, he, ha⟩ := (version_contents hok).mp (by rw [htw]; exact hcond.mp hc)
      subst he; rw [← htw, hfirst]
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      simp only [Asn1Spec.twosComplement, Asn1Spec.bigEndian, List.foldl, List.length_singleton]
      rw [octet_val]; split <;> omega
    · exact at_after g parent _ f f hat (fun q => { q with fields := fs, version := f.first })
  · rw [if_neg hc] at hfin
    have hrun' := hrun (.Err .Version) (.Ok f) g hfin (fun h => absurd h (by simp))
    exact ⟨{
      r := .Err .Version, g' := _, run := hrun'
      okIff := ⟨fun h => absurd h (by simp), fun h => absurd (hcond.mpr h) hc⟩
      afterOk := fun h => absurd h (by simp)
    }⟩

theorem rsa_rules (k : Keys.RsaPrivateKey) :
    (∀ e, ¬ Keys.RsaKeyMust k e) ↔ ((k.version = 0 ∨ k.version = 1) ∧
      (k.version = 1 ↔ k.otherPrimeInfos ≠ none) ∧ k.otherPrimeInfos ≠ some []) := by
  constructor
  · intro h
    have h1 := h .unsupportedVersion
    have h2 := h .rsaOtherPrimes
    simp only [Keys.RsaKeyMust, not_and, not_or, not_not] at h1 h2
    obtain ⟨h2a, h2b, h2c⟩ := h2
    refine ⟨by omega, ⟨fun hv => fun hn => by simp_all, fun hn => ?_⟩, h2c⟩
    by_contra hv
    have h0 : k.version = 0 := by omega
    exact hn (h2a h0)
  · rintro ⟨hv, hiff, hne⟩ e he
    cases e <;> simp only [Keys.RsaKeyMust] at he
    · omega
    · rcases he with ⟨h0, hn⟩ | ⟨h1, hn⟩ | hn
      · have := hiff.mpr hn; omega
      · exact (hiff.mp h1) hn
      · exact hne hn

def rsaEvents (h0 h1 : Hdr) (sp : Span) (vc : List UInt8) (ints : List (Hdr × List UInt8))
    (opis : Option (Hdr × List (Hdr × List (Hdr × List UInt8)))) : List Ev :=
  ((([((.More (.Header h0 sp 0#usize), none) : Ev)] ++ primEvents h1 sp 1#usize vc) ++
    ints.flatMap (fun it => primEvents it.1 sp 1#usize it.2)) ++
    (match opis with | some o => opisEvents o.1 sp o.2 | none => [])) ++
    [((.Last (.End h0.tag sp 0#usize), none) : Ev)]

theorem step_end_root_rsa (g : keys.Get) (P : keys.Frame) (hat : At g P) (hk : P.kind = .RsaPrivateKey)
    (t : fictionet_proto_asn1.asn1.Tag) (sp : Span) :
    ∃ r g', stepBase (.Ok (), g) (.Last (.End t sp 0#usize), none) = ok (r, g') ∧
      (r = .Ok () ↔ ¬ P.next.val < 9 ∧ ((P.version.val = 1) ↔ (P.next.val = 10))) := by
  obtain ⟨g', h⟩ := step_end_root g t sp hat.depth P hat.frame _ (finish_rsa_effect P hk)
  refine ⟨_, g', h, ?_⟩
  split_ifs with h1 h2 <;> simp_all <;> tauto

/-- Every INTEGER of an RSAPrivateKey is positive. -/
structure RsaPositive (k : Keys.RsaPrivateKey) : Prop where
  modulusPos : 0 < k.modulus
  pubExpPos : 0 < k.publicExponent
  privExpPos : 0 < k.privateExponent
  prime1Pos : 0 < k.prime1
  prime2Pos : 0 < k.prime2
  exp1Pos : 0 < k.exponent1
  exp2Pos : 0 < k.exponent2
  coeffPos : 0 < k.coefficient
  otherPrimesPos : ∀ o ∈ k.otherPrimeInfos.getD [], 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient

theorem rsaPositive_of_list (k : Keys.RsaPrivateKey)
    (h8 : ∀ i ∈ [k.modulus, k.publicExponent, k.privateExponent, k.prime1, k.prime2,
      k.exponent1, k.exponent2, k.coefficient], 0 < i)
    (hopi : ∀ o ∈ k.otherPrimeInfos.getD [], 0 < o.prime ∧ 0 < o.exponent ∧ 0 < o.coefficient) :
    RsaPositive k where
  modulusPos := h8 _ (by simp)
  pubExpPos := h8 _ (by simp)
  privExpPos := h8 _ (by simp)
  prime1Pos := h8 _ (by simp)
  prime2Pos := h8 _ (by simp)
  exp1Pos := h8 _ (by simp)
  exp2Pos := h8 _ (by simp)
  coeffPos := h8 _ (by simp)
  otherPrimesPos := hopi

theorem rsaPositive_to_list (k : Keys.RsaPrivateKey) (h : RsaPositive k) :
    ∀ i ∈ [k.modulus, k.publicExponent, k.privateExponent, k.prime1, k.prime2,
      k.exponent1, k.exponent2, k.coefficient], 0 < i := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.modulusPos
  · exact h.pubExpPos
  · exact h.privExpPos
  · exact h.prime1Pos
  · exact h.prime2Pos
  · exact h.exp1Pos
  · exact h.exp2Pos
  · exact h.coeffPos

theorem rsa_run_impl (g0 : keys.Get) (hg0 : keys.Get.new .RsaPrivateKey = ok g0)
    (h0 h1 : Hdr) (sp : Span) (vc : List UInt8) (ints : List (Hdr × List UInt8))
    (opis : Option (Hdr × List (Hdr × List (Hdr × List UInt8)))) (k : Keys.RsaPrivateKey)
    (ht0 : h0.tag = univ 16#u32 true) (ht1 : h1.tag = univ 2#u32)
    (hv : Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) vc) k.version) (hlv : vc.length ≤ Usize.max)
    (hints : List.Forall₂ (fun it i => it.1.tag = univ 2#u32 ∧
        Asn1Spec.UIntNode (.prim (Asn1Spec.Tag.univ 2) it.2) i ∧ it.2.length ≤ Usize.max) ints
      [k.modulus, k.publicExponent, k.privateExponent, k.prime1, k.prime2, k.exponent1, k.exponent2,
        k.coefficient])
    (hopis : match k.otherPrimeInfos, opis with
      | none, none => True
      | some os, some o => o.1.tag = univ 16#u32 true ∧ List.Forall₂ OpiItem o.2 os
      | _, _ => False) :
    ∃ r g, (rsaEvents h0 h1 sp vc ints opis).foldlM stepBase (.Ok (), g0) = ok (r, g) ∧
      (r = .Ok () ↔ (∀ e, ¬ Keys.RsaKeyMust k e) ∧ RsaPositive k) := by
  rw [rsa_rules]
  obtain ⟨gn⟩ := get_new_effect .RsaPrivateKey
  have hge : g0 = gn.g := by rw [gn.call] at hg0; simpa using hg0.symm
  subst hge
  have ht : kindTag gn.g.root = some h0.tag := by rw [gn.rootEq, ht0]; rfl
  have he1 := event_root_effect gn.g h0 sp false gn.depthEq ht (by rw [gn.rootEq]; decide)
  simp only [Bool.false_eq_true, ite_false] at he1
  obtain ⟨g1, hg1⟩ : ∃ g1 : keys.Get,
      g1 = { gn.g with frames := Std.Array.set gn.g.frames 0#usize (fresh gn.g.root 0#usize),
                       depth := 1#usize, done := false } := ⟨_, rfl⟩
  have hH : [((.More (.Header h0 sp 0#usize), none) : Ev)].foldlM stepBase (.Ok (), gn.g) = ok (.Ok (), g1) := by
    rw [fold_one]; simp [stepBase, he1, hg1]
  have hat1 : At g1 (fresh .RsaPrivateKey 0#usize) :=
    ⟨by rw [hg1], by rw [hg1], by simp [hg1, gn.rootEq, Std.Array.set_val_eq, List.getElem?_set, frames_len]⟩
  obtain ⟨v1⟩ := run_version_rsa g1 _ hat1 rfl rfl h1 ht1 sp vc k.version hv hlv
  unfold rsaEvents
  have hlen8 : ints.length = 8 := by have := hints.length_eq; simpa using this
  by_cases hr1 : v1.r = .Ok ()
  · obtain ⟨fs1, ver, hver, hat2⟩ := v1.afterOk hr1
    have hv01 := v1.okIff.mp hr1
    have hHV := fold_app_ok _ (primEvents h1 sp 1#usize vc) gn.g g1 hH
    rw [v1.run, hr1] at hHV
    obtain ⟨i2⟩ := run_ints sp 0#usize 1#usize 2#usize (by simp) (by simp) (by simp)
      { fresh .RsaPrivateKey 0#usize with version := ver } 1 8 (by decide)
      (fun fs j h ht h1 h8 => rsa_adv _ rfl fs j h ht h1 h8) ints _ hints v1.g' fs1 1#usize
      hat2.depth hat2.done hat2.frame (by simp) (by simp [hlen8])
    by_cases hr2 : i2.r = .Ok ()
    · obtain ⟨fs2, j2, hj2, hag2⟩ := i2.afterOk hr2
      have hp8 := i2.okIff.mp hr2
      have hj9 : j2 = 9#usize := UScalar.eq_of_val_eq (by simp [hlen8] at hj2; simp; omega)
      subst hj9
      have hat3 : At i2.g' { fresh .RsaPrivateKey 0#usize with version := ver, next := 9#usize, fields := fs2 } :=
        ⟨by rw [hag2.depth, hat2.depth], hag2.done, hag2.parent⟩
      have hHVI := fold_app_ok _ (ints.flatMap (fun it => primEvents it.1 sp 1#usize it.2)) gn.g v1.g' hHV
      rw [i2.run, hr2] at hHVI
      cases hko : k.otherPrimeInfos with
      | none =>
        rw [hko] at hopis
        cases opis with
        | some o => exact absurd hopis (by simp)
        | none =>
        obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_rsa i2.g' _ hat3 rfl h0.tag sp
        refine ⟨r5, g5, by rw [fold_app_ok _ _ gn.g i2.g' (by rw [fold_app_ok _ _ gn.g i2.g' hHVI]; rfl), fold_one, hE], ?_⟩
        simp only at hr5
        have h9 : (9#usize : Usize).val = 9 := by simp
        rw [hr5, h9]
        constructor
        · rintro ⟨-, hvv⟩
          have hvn : ¬ (ver.val = 1) := fun h => by have := hvv.mp h; omega
          have hk1 : k.version ≠ 1 := fun h => hvn (by omega)
          refine ⟨⟨hv01, ⟨fun h => absurd h hk1, fun h => absurd rfl h⟩, by simp⟩, ?_⟩
          exact rsaPositive_of_list k hp8 (by rw [hko]; simp)
        · rintro ⟨⟨-, hvn, -⟩, -⟩
          have hk1 : k.version ≠ 1 := fun h => (hvn.mp h) rfl
          exact ⟨by simp, ⟨fun h => absurd (by omega) hk1, fun h => by simp at h⟩⟩
      | some os =>
        rw [hko] at hopis
        cases opis with
        | none => exact absurd hopis (by simp)
        | some o =>
        obtain ⟨hts, hitems⟩ := hopis
        obtain ⟨o4⟩ := run_opis i2.g' _ hat3 rfl rfl o.1 hts sp o.2 os hitems
        have hHVIO := fold_app_ok _ (opisEvents o.1 sp o.2) gn.g i2.g' hHVI
        rw [o4.run] at hHVIO
        by_cases hr4 : o4.r = .Ok ()
        · obtain ⟨fs4, hat4⟩ := o4.afterOk hr4
          rw [hr4] at hHVIO
          obtain ⟨hne, hpo⟩ := o4.okIff.mp hr4
          obtain ⟨r5, g5, hE, hr5⟩ := step_end_root_rsa o4.g' _ hat4 rfl h0.tag sp
          refine ⟨r5, g5, by rw [fold_app_ok _ _ gn.g o4.g' hHVIO, fold_one, hE], ?_⟩
          simp only at hr5
          have h10 : (10#usize : Usize).val = 10 := by simp
          rw [hr5, h10]
          constructor
          · rintro ⟨-, hvv⟩
            have h1 : ver.val = 1 := hvv.mpr rfl
            have hk1 : k.version = 1 := by omega
            refine ⟨⟨hv01, ⟨fun _ => by simp, fun _ => hk1⟩, by simpa using hne⟩, ?_⟩
            exact rsaPositive_of_list k hp8 (by rw [hko]; exact hpo)
          · rintro ⟨⟨-, hvn, -⟩, -⟩
            have hk1 : k.version = 1 := hvn.mpr (by simp)
            exact ⟨by simp, ⟨fun _ => rfl, fun _ => by omega⟩⟩
        · refine ⟨o4.r, o4.g', fold_app_err _ _ gn.g o4.g' o4.r hr4 hHVIO, ?_⟩
          simp only [hr4, false_iff]
          rintro ⟨⟨-, -, hne⟩, hpos⟩
          have hop := hpos.otherPrimesPos; rw [hko] at hop
          exact hr4 (o4.okIff.mpr ⟨by simpa using hne, hop⟩)
    · refine ⟨i2.r, i2.g', ?_, ?_⟩
      · exact fold_app_err _ _ gn.g i2.g' i2.r hr2 (fold_app_err _ _ gn.g i2.g' i2.r hr2
          (by rw [fold_app_ok _ _ gn.g v1.g' hHV, i2.run]))
      · simp only [hr2, false_iff]
        rintro ⟨-, hpos⟩
        exact hr2 (i2.okIff.mpr (rsaPositive_to_list k hpos))
  · refine ⟨v1.r, v1.g', ?_, ?_⟩
    · exact fold_app_err _ _ gn.g v1.g' v1.r hr1 (fold_app_err _ _ gn.g v1.g' v1.r hr1
        (fold_app_err _ _ gn.g v1.g' v1.r hr1 (by rw [fold_app_ok _ _ gn.g g1 hH, v1.run])))
    · simp only [hr1, false_iff]
      exact fun h => hr1 (v1.okIff.mpr h.1.1)

theorem math_positive (k : Keys.RsaPrivateKey) (h : k.MathValid) : RsaPositive k := by
  have hrs : ∀ x ∈ k.primes, 0 < x := by unfold Keys.RsaPrivateKey.MathValid at h; tauto
  have hpub : Keys.RsaPublicMath k.modulus k.publicExponent (k.primes.map Int.toNat) := by
    unfold Keys.RsaPrivateKey.MathValid at h; tauto
  have hpr : ∀ p ∈ k.primes.map Int.toNat, p.Prime ∧ p % 2 = 1 := by
    unfold Keys.RsaPublicMath at hpub
    exact hpub.2.2.1
  have hn : k.modulus = ((k.primes.map Int.toNat).prod : Int) := by
    unfold Keys.RsaPublicMath at hpub; tauto
  have he3 : 3 ≤ k.publicExponent := by
    unfold Keys.RsaPublicMath at hpub; tauto
  have hd : 0 < k.privateExponent := by unfold Keys.RsaPrivateKey.MathValid at h; tauto
  have he1 : 0 < k.exponent1 := by unfold Keys.RsaPrivateKey.MathValid at h; tauto
  have he2 : 0 < k.exponent2 := by unfold Keys.RsaPrivateKey.MathValid at h; tauto
  have hc : 0 < k.coefficient := by unfold Keys.RsaPrivateKey.MathValid at h; tauto
  have hopi : ∀ j (hj : j < (k.otherPrimeInfos.getD []).length),
      let o := (k.otherPrimeInfos.getD [])[j]
      o.exponent = k.privateExponent % (o.prime - 1) ∧
      k.publicExponent * o.exponent ≡ 1 [ZMOD (o.prime - 1)] ∧
      0 < o.coefficient := by
    intro j hj
    have hall : ∀ j (hj : j < (k.otherPrimeInfos.getD []).length),
        let o := (k.otherPrimeInfos.getD [])[j]
        let R := (k.primes.take (j + 2)).prod
        o.exponent = k.privateExponent % (o.prime - 1) ∧
        k.publicExponent * o.exponent ≡ 1 [ZMOD (o.prime - 1)] ∧
        0 < o.coefficient ∧ o.coefficient < o.prime ∧ R * o.coefficient ≡ 1 [ZMOD o.prime] := by
      unfold Keys.RsaPrivateKey.MathValid at h
      dsimp only at h
      repeat (first | exact h | exact h.1 | (rcases h with ⟨-, h⟩))
    have hoj := hall j hj
    exact ⟨hoj.1, hoj.2.1, hoj.2.2.1⟩
  have hp1 : 0 < k.prime1 := hrs _ (by simp [Keys.RsaPrivateKey.primes])
  have hp2 : 0 < k.prime2 := hrs _ (by simp [Keys.RsaPrivateKey.primes])
  have hprod : 0 < (k.primes.map Int.toNat).prod :=
    List.prod_pos (fun x hx => (hpr x hx).1.pos)
  refine {
    modulusPos := by rw [hn]; exact_mod_cast hprod
    pubExpPos := by omega
    privExpPos := hd
    prime1Pos := hp1
    prime2Pos := hp2
    exp1Pos := he1
    exp2Pos := he2
    coeffPos := hc
    otherPrimesPos := ?_
  }
  intro o ho
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
  obtain ⟨hexp, hcong, hco⟩ := hopi j hj
  set o := (k.otherPrimeInfos.getD [])[j] with ho_def
  have hop : 0 < o.prime := hrs _ (by
    simp only [Keys.RsaPrivateKey.primes, List.mem_append, List.mem_map]
    exact Or.inr ⟨o, List.getElem_mem hj, rfl⟩)
  have hodd : o.prime.toNat.Prime ∧ o.prime.toNat % 2 = 1 := hpr _ (by
    simp only [Keys.RsaPrivateKey.primes, List.map_append, List.mem_append, List.mem_map]
    exact Or.inr ⟨o.prime, ⟨o, List.getElem_mem hj, rfl⟩, rfl⟩)
  have h2 : 2 ≤ o.prime.toNat := hodd.1.two_le
  have h3 : 3 ≤ o.prime := by
    have : o.prime.toNat ≠ 2 := fun h2' => by rw [h2'] at hodd; simp at hodd
    omega
  refine ⟨hop, ?_, hco⟩
  have hm : 0 < o.prime - 1 := by omega
  have hnn : 0 ≤ o.exponent := by rw [hexp]; exact Int.emod_nonneg _ (by omega)
  rcases lt_or_eq_of_le hnn with hlt | heq
  · exact hlt
  · exfalso
    rw [← heq, mul_zero] at hcong
    have hc1 : (1 : Int) % (o.prime - 1) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hc0 : (0 : Int) % (o.prime - 1) = 0 := Int.zero_emod _
    unfold Int.ModEq at hcong
    rw [hc0, hc1] at hcong
    exact absurd hcong (by omega)

end KeysParseRsa

import DnsEngineRust.Loops
import DnsEngineSpec
import DnsMemory

/-! # The translated engine's values as the spec's values

Conversion only: each Rust value is read as the `DnsEngine` value it
stands for. Octets are `UInt8`, ports and IDs `Fin (2^16)`, clocks and keys
`Nat`. A name is read from its wire octets (`nameView`); octets that are not
a well-formed name read as a name with a 64-octet label, which no rule
accepts (`Dns.Name.Valid`), so the engine's own validity test decides the
same thing the spec's does (`valid_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

/-! ## Octets, addresses and endpoints -/

def octet (b : U8) : UInt8 := UInt8.ofNatLT b.val (lt_of_lt_of_eq (by scalar_tac : b.val < 256) rfl)

theorem octet_inj {x y : U8} (h : octet x = octet y) : x = y := by
  have hx : x.val < 256 := by scalar_tac
  have hy : y.val < 256 := by scalar_tac
  have := congrArg UInt8.toNat h
  simp only [octet, UInt8.toNat_ofNatLT] at this
  exact UScalar.eq_of_val_eq this

theorem map_octet_inj {xs ys : List U8} : xs.map octet = ys.map octet ↔ xs = ys := by
  constructor
  · intro h
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [octet_inj h.1, ih h.2]
  · intro h; rw [h]

def width (wide : Bool) : Nat := if wide then 16 else 4

def addrView (e : Endpoint) : Dns.Bytes := (e.addr.val.take (width e.wide)).map octet

def fin16 (x : U16) : Fin (2^16) := ⟨x.val, by scalar_tac⟩

def epView (e : Endpoint) : Dns.Endpoint := ⟨addrView e, fin16 e.port⟩

theorem addrView_length (e : Endpoint) : (addrView e).length = width e.wide := by
  simp only [addrView, List.length_map, List.length_take, array_length]
  cases e.wide <;> simp [width]

theorem epView_valid (e : Endpoint) :
    DnsEngine.Endpoint.Valid (epView e) ↔ 0 < e.port.val := by
  unfold DnsEngine.Endpoint.Valid epView
  simp only [addrView_length]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨?_, h⟩
    cases e.wide <;> simp [width]

/-! ## Equality of endpoints -/

theorem same_addr_loop_spec (a b : Array U8 16#usize) (count : Usize) (hc : count.val ≤ 16) :
    ∀ (n : Nat) (at' : Usize), count.val - at'.val = n → at'.val ≤ count.val →
      Endpoint.same_addr_loop a b count at' =
        ok (decide ((a.val.take count.val).drop at'.val = (b.val.take count.val).drop at'.val)) := by
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    have hnot : ¬ at' < count := by scalar_tac
    rw [Endpoint.same_addr_loop]
    have ha : (a.val.take count.val).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    have hb : (b.val.take count.val).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    simp [hnot, ha, hb]
  | succ n ih =>
    intro at' hn hle
    have hlt : at' < count := by scalar_tac
    have h16 : at'.val < (16#usize).val := by scalar_tac
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    have hla : at'.val < (a.val.take count.val).length := by simp [array_length]; omega
    have hlb : at'.val < (b.val.take count.val).length := by simp [array_length]; omega
    rw [Endpoint.same_addr_loop]
    simp only [hlt, ↓reduceIte, index_ok a at' h16, index_ok b at' h16, bind_ok]
    rw [List.drop_eq_getElem_cons hla, List.drop_eq_getElem_cons hlb]
    simp only [List.getElem_take, List.cons.injEq]
    by_cases he : a.val[at'.val]'(by rw [array_length]; exact h16) =
        b.val[at'.val]'(by rw [array_length]; exact h16)
    · simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, true_and]
      rw [ih at1 (by omega) (by omega), hv]
    · have hne : (a.val[at'.val]'(by rw [array_length]; exact h16) !=
          b.val[at'.val]'(by rw [array_length]; exact h16)) = true := by simp [he]
      simp [hne, he]

theorem addrView_eq (x y : Endpoint) :
    addrView x = addrView y ↔ x.wide = y.wide ∧
      x.addr.val.take (width x.wide) = y.addr.val.take (width x.wide) := by
  unfold addrView
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_map, List.length_take, array_length] at hl
    have hw : x.wide = y.wide := by
      cases hx : x.wide <;> cases hy : y.wide <;> simp_all [width]
    refine ⟨hw, ?_⟩
    rw [hw] at h ⊢
    exact map_octet_inj.mp h
  · rintro ⟨hw, ht⟩
    rw [← hw, ht]

theorem same_addr_spec (x y : Endpoint) :
    Endpoint.same_addr x y = ok (decide (addrView x = addrView y)) := by
  unfold Endpoint.same_addr
  by_cases hw : x.wide = y.wide
  · have hne : (x.wide != y.wide) = false := by simp [hw]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Endpoint.octets]
    have hcount : ∃ c : Usize, (if x.wide then ok 16#usize else ok 4#usize) = ok c ∧
        c.val = width x.wide := by
      cases x.wide <;> exact ⟨_, rfl, rfl⟩
    obtain ⟨c, hc, hcv⟩ := hcount
    rw [hc, bind_ok]
    rw [same_addr_loop_spec x.addr y.addr c (by rw [hcv]; cases x.wide <;> simp [width])
      (c.val - 0) 0#usize (by simp) (by simp)]
    simp only [List.drop_zero, hcv]
    congr 1
    exact decide_eq_decide.mpr ⟨fun h => (addrView_eq x y).mpr ⟨hw, h⟩,
      fun h => ((addrView_eq x y).mp h).2⟩
  · have hne : (x.wide != y.wide) = true := by simp [hw]
    simp only [hne, ↓reduceIte]
    congr 1
    symm
    exact decide_eq_false (fun h => hw ((addrView_eq x y).mp h).1)

theorem fin16_inj {x y : U16} : fin16 x = fin16 y ↔ x = y := by
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    exact congrArg Fin.val h
  · intro h; rw [h]

theorem same_spec (x y : Endpoint) : Endpoint.same x y = ok (decide (epView x = epView y)) := by
  unfold Endpoint.same
  have hiff : epView x = epView y ↔ x.port = y.port ∧ addrView x = addrView y := by
    simp only [epView, Dns.Endpoint.mk.injEq, fin16_inj]
    exact And.comm
  by_cases hp : x.port = y.port
  · have hne : (x.port != y.port) = false := by simp [hp]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, same_addr_spec]
    congr 1
    exact decide_eq_decide.mpr (by rw [hiff]; simp [hp])
  · have hne : (x.port != y.port) = true := by simp [hp]
    simp only [hne, ↓reduceIte]
    congr 1
    symm
    exact decide_eq_false (fun h => hp (hiff.mp h).1)

/-! ## Names -/

def badName : Dns.Name := [List.replicate 64 0]

/-- The labels a wire string reads as. Fuel bounds the recursion; each label
uses at least one octet. -/
def labels : Nat → List U8 → Dns.Name
  | 0, _ => badName
  | _ + 1, [] => badName
  | n + 1, t :: rest =>
    if t.val = 0 then (if rest = [] then [] else badName)
    else if 63 < t.val then badName
    else if rest.length < t.val then badName
    else (rest.take t.val).map octet :: labels n (rest.drop t.val)

def nameView (n : names.Name) : Dns.Name := labels 256 (n.wire.val.take n.len.val)

/-- The engine's test, on the octets from `at` on. -/
def wf : Nat → List U8 → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | n + 1, t :: rest =>
    if t.val = 0 then rest.isEmpty
    else if 63 < t.val then false
    else wf n (rest.drop t.val)

theorem badName_invalid : ¬ (∀ l ∈ badName, Dns.Label.Valid l) := by
  intro h
  have := (h _ (List.mem_singleton_self _)).2
  simp at this

theorem labels_facts : ∀ (n : Nat) (ys : List U8),
    (wf n ys = true → (∀ l ∈ labels n ys, Dns.Label.Valid l) ∧
      Dns.Name.wireLength (labels n ys) = ys.length) ∧
    (wf n ys = false → ¬ (∀ l ∈ labels n ys, Dns.Label.Valid l)) := by
  intro n
  induction n with
  | zero => intro ys; exact ⟨by simp [wf], fun _ => by simpa [labels] using badName_invalid⟩
  | succ n ih =>
    intro ys
    cases ys with
    | nil => exact ⟨by simp [wf], fun _ => by simpa [labels] using badName_invalid⟩
    | cons t rest =>
      by_cases h0 : t.val = 0
      · by_cases hr : rest = []
        · subst hr
          refine ⟨fun _ => ?_, fun hw => (by simp [wf, h0] at hw)⟩
          simp [labels, h0, Dns.Name.wireLength]
        · refine ⟨fun hw => (by simp [wf, h0, hr] at hw), fun _ => ?_⟩
          simpa [labels, h0, hr] using badName_invalid
      · by_cases h63 : 63 < t.val
        · refine ⟨fun hw => (by simp [wf, h0, h63] at hw), fun _ => ?_⟩
          simpa [labels, h0, h63] using badName_invalid
        · by_cases hl : rest.length < t.val
          · have hd : rest.drop t.val = [] := List.drop_eq_nil_of_le (by omega)
            have hwf : wf (n + 1) (t :: rest) = false := by
              cases n <;> simp [wf, h0, h63, hd]
            refine ⟨fun hw => (by rw [hwf] at hw; cases hw), fun _ => ?_⟩
            simpa [labels, h0, h63, hl] using badName_invalid
          · have hwf : wf (n + 1) (t :: rest) = wf n (rest.drop t.val) := by
              simp [wf, h0, h63]
            have hlab : labels (n + 1) (t :: rest) =
                (rest.take t.val).map octet :: labels n (rest.drop t.val) := by
              simp [labels, h0, h63, hl]
            obtain ⟨hgood, hbad⟩ := ih (rest.drop t.val)
            refine ⟨fun hw => ?_, fun hw => ?_⟩
            · rw [hwf] at hw
              obtain ⟨hall, hlen⟩ := hgood hw
              rw [hlab]
              refine ⟨?_, ?_⟩
              · intro l hm
                rcases List.mem_cons.mp hm with he | hm
                · subst he
                  refine ⟨?_, ?_⟩ <;> simp [List.length_take] <;> omega
                · exact hall l hm
              · simp only [Dns.Name.wireLength, List.foldr_cons] at hlen ⊢
                rw [hlen]
                simp [List.length_take, List.length_drop]
                omega
            · rw [hwf] at hw
              rw [hlab]
              intro hall
              exact hbad hw (fun l hm => hall l (List.mem_cons_of_mem _ hm))

theorem name_valid_iff (ys : List U8) (n : Nat) (hn : ys.length ≤ 255) :
    Dns.Name.Valid (labels n ys) ↔ wf n ys = true := by
  constructor
  · intro hv
    cases hw : wf n ys
    · exact absurd hv.1 ((labels_facts n ys).2 hw)
    · rfl
  · intro hw
    obtain ⟨hall, hlen⟩ := (labels_facts n ys).1 hw
    exact ⟨hall, by rw [hlen]; exact hn⟩

theorem drop_isEmpty {α : Type} (l : List α) (k : Nat) :
    (l.drop k).isEmpty = decide (l.length ≤ k) := by
  cases h : (l.drop k).isEmpty <;> simp_all [List.isEmpty_iff, List.drop_eq_nil_iff]

theorem valid_from_loop_spec (wire : Array U8 255#usize) (len : Usize) (hlen : len.val ≤ 255) :
    ∀ (n : Nat) (at' : Usize), len.val - at'.val < n → at'.val ≤ len.val →
      names.valid_from_loop wire len at' = ok (wf n ((wire.val.take len.val).drop at'.val)) := by
  intro n
  induction n with
  | zero => intro at' h; omega
  | succ n ih =>
    intro at' hn hle
    by_cases hlt : at' < len
    · have hltv : at'.val < len.val := by scalar_tac
      have h255 : at'.val < (255#usize).val := by scalar_tac
      have hl : at'.val < (wire.val.take len.val).length := by simp [array_length]; omega
      rw [names.valid_from_loop, List.drop_eq_getElem_cons hl]
      simp only [hlt, ↓reduceIte, index_ok wire at' h255, bind_ok, List.getElem_take]
      set t := wire.val[at'.val]'(by rw [array_length]; exact h255) with ht
      have tcast : ∃ c : Usize, lift (UScalar.cast .Usize t) = ok c ∧ c.val = t.val := by
        refine ⟨UScalar.cast .Usize t, rfl, ?_⟩
        rw [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        have : t.val < 256 := by scalar_tac
        have : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide)
          (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])
        omega
      obtain ⟨c, hc, hcv⟩ := tcast
      rw [hc]
      simp only [bind_ok]
      by_cases h0 : t.val = 0
      · have hz : c = 0#usize := by apply UScalar.eq_of_val_eq; rw [hcv, h0]; rfl
        obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
        simp only [hz, ↓reduceIte, hadd, bind_ok]
        simp only [wf, h0, ↓reduceIte]
        congr 1
        have htl : (wire.val.take len.val).length = len.val := by
          rw [List.length_take, array_length]
          exact Nat.min_eq_left (le_of_le_of_eq hlen rfl)
        have hrest : ((wire.val.take len.val).drop (at'.val + 1)).isEmpty = decide (at1 = len) := by
          rw [drop_isEmpty, htl]
          exact decide_eq_decide.mpr ⟨fun h => UScalar.eq_of_val_eq (by omega),
            fun h => by rw [← h, hv]⟩
        rw [← hrest]
      · have hnz : ¬ c = 0#usize := by
          intro he; apply h0; rw [← hcv, he]; rfl
        simp only [hnz, ↓reduceIte]
        by_cases h63 : 63 < t.val
        · have hgt : c > 63#usize := by scalar_tac
          simp [hgt, wf, h0, h63]
        · have hngt : ¬ c > 63#usize := by scalar_tac
          obtain ⟨i1, hadd1, hv1⟩ := add_one_ok c (by scalar_tac)
          obtain ⟨at1, hadd2, hv2⟩ := TableProofs.ok_of_spec
            (Usize.add_spec (x := at') (y := i1) (by scalar_tac))
          simp only [hngt, ↓reduceIte, hadd1, bind_ok, hadd2]
          simp only [wf, h0, h63, ↓reduceIte, List.drop_drop]
          have hidx : at1.val = at'.val + 1 + t.val := by rw [hv2, hv1, hcv]; omega
          by_cases hin : at1.val ≤ len.val
          · rw [ih at1 (by omega) hin, hidx]
          · have hnot : ¬ at1 < len := by scalar_tac
            rw [names.valid_from_loop]
            simp only [hnot, ↓reduceIte]
            have : (wire.val.take len.val).drop (at'.val + 1 + t.val) = [] := by
              apply List.drop_eq_nil_of_le; simp; omega
            rw [this]
            cases n <;> rfl
    · have hnot : ¬ at' < len := hlt
      have he : at'.val = len.val := by scalar_tac
      rw [names.valid_from_loop]
      simp only [hnot, ↓reduceIte]
      have : (wire.val.take len.val).drop at'.val = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [this]
      cases n <;> rfl

theorem valid_spec (n : names.Name) :
    names.Name.valid n = ok (decide (Dns.Name.Valid (nameView n))) := by
  have hlen : n.len.val ≤ 255 := by scalar_tac
  have cast : ∃ c : Usize, lift (UScalar.cast .Usize n.len) = ok c ∧ c.val = n.len.val := by
    refine ⟨UScalar.cast .Usize n.len, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide)
      (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])
    omega
  obtain ⟨c, hc, hcv⟩ := cast
  unfold names.Name.valid names.valid_from
  rw [hc]
  simp only [bind_ok]
  rw [valid_from_loop_spec n.wire c (by omega) 256 0#usize (by simp; omega) (by simp)]
  have hz : (0#usize).val = 0 := rfl
  rw [hz, List.drop_zero, hcv]
  congr 1
  unfold nameView
  have hl : (n.wire.val.take n.len.val).length ≤ 255 := by simp
  cases hw : wf 256 (n.wire.val.take n.len.val)
  · exact (decide_eq_false (fun hv => by rw [(name_valid_iff _ 256 hl).mp hv] at hw; cases hw)).symm
  · exact (decide_eq_true ((name_valid_iff _ 256 hl).mpr hw)).symm

end DnsEngineRust

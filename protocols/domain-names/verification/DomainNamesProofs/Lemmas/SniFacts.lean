module

public import DomainNames.Facts.Part

@[expose] public section

namespace DomainNameSniFacts

open DomainNames Wire

def payloadValid (n : ServerName) : Bool := n.nameType.val != 0 || sniHostName n.payload

def size (ns : List ServerName) : Nat := (ns.map (fun n => 3 + n.payload.length)).sum

def mark (seen : Wire.Byte → Bool) (kind : Wire.Byte) : Wire.Byte → Bool :=
  fun b => if b = kind then true else seen b

def tailValid (seen : Wire.Byte → Bool) (used : Nat) (ns : List ServerName) : Prop :=
  used + size ns ≤ 65535 ∧ (ns.map (fun n => n.nameType)).Nodup ∧
    ∀ n ∈ ns, seen n.nameType = false ∧ payloadValid n = true

instance (seen : Wire.Byte → Bool) (used : Nat) (ns : List ServerName) :
    Decidable (tailValid seen used ns) := by
  unfold tailValid
  infer_instance

theorem size_nil : size [] = 0 := rfl

theorem size_cons (n : ServerName) (ns : List ServerName) :
    size (n :: ns) = 3 + n.payload.length + size ns := rfl

/-- Conditions for the next entry of a valid SNI list tail. -/
structure TailHead (seen : Wire.Byte → Bool) (used : Nat) (n : ServerName) : Prop where
  unseen : seen n.nameType = false
  usedLe : used ≤ 65532
  payloadLe : n.payload.length ≤ 65532 - used
  payloadOk : payloadValid n = true

theorem tailValid_cons (seen : Wire.Byte → Bool) (used : Nat)
    (n : ServerName) (ns : List ServerName) :
    tailValid seen used (n :: ns) ↔ TailHead seen used n ∧
      tailValid (mark seen n.nameType) (used + (3 + n.payload.length)) ns := by
  simp only [tailValid, size_cons, List.map_cons, List.nodup_cons,
    List.mem_map, List.mem_cons, forall_eq_or_imp, mark]
  constructor
  · rintro ⟨hb, ⟨hn, hd⟩, ⟨hs, hp⟩, ht⟩
    refine ⟨{ unseen := hs, usedLe := by omega, payloadLe := by omega, payloadOk := hp },
      by omega, hd, ?_⟩
    intro m hm
    have he : m.nameType ≠ n.nameType := fun he => hn ⟨m, hm, he⟩
    simpa only [he, ↓reduceIte] using ht m hm
  · rintro ⟨head, hb, hd, ht⟩
    have hused := head.usedLe
    have hpay := head.payloadLe
    refine ⟨by omega, ⟨?_, hd⟩, ⟨head.unseen, head.payloadOk⟩, ?_⟩
    · rintro ⟨m, hm, he⟩
      have hx := (ht m hm).1
      simp only [he, ↓reduceIte] at hx
      contradiction
    · intro m hm
      have hx := ht m hm
      split at hx
      · simp at hx
      · exact hx

theorem tail_decision (seen : Wire.Byte → Bool) (used : Nat)
    (n : ServerName) (ns : List ServerName) :
    decide (tailValid seen used (n :: ns)) =
      if seen n.nameType then false
      else if used > 65532 then false
      else if n.payload.length > 65532 - used then false
      else if payloadValid n then
        decide (tailValid (mark seen n.nameType) (used + (3 + n.payload.length)) ns)
      else false := by
  have hhead : TailHead seen used n ↔
      seen n.nameType = false ∧ used ≤ 65532 ∧ n.payload.length ≤ 65532 - used ∧
        payloadValid n = true :=
    ⟨fun h => ⟨h.unseen, h.usedLe, h.payloadLe, h.payloadOk⟩,
     fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  by_cases hs : seen n.nameType = true
  · simp [tailValid_cons, hhead, hs]
  · have hs' : seen n.nameType = false := Bool.eq_false_iff.mpr hs
    by_cases hu : used > 65532
    · simp [tailValid_cons, hhead, hs', hu, show ¬ used ≤ 65532 by omega]
    · by_cases hl : n.payload.length > 65532 - used
      · simp [tailValid_cons, hhead, hs', hu, hl, show ¬ n.payload.length ≤ 65532 - used by omega]
      · simp [tailValid_cons, hhead, hs', hu, hl,
          show used ≤ 65532 by omega, show n.payload.length ≤ 65532 - used by omega]

theorem erase_types_length_le (ls : List Wire.Byte) : ls.eraseDups.length ≤ ls.length := by
  generalize hk : ls.length = k
  induction k using Nat.strong_induction_on generalizing ls with
  | _ k ih =>
    rw [← hk]
    cases ls with
    | nil => simp
    | cons b bs =>
      rw [List.eraseDups_cons]
      have hf := List.length_filter_le (fun c => !c == b) bs
      have ht := ih (bs.filter (fun c => !c == b)).length
        (by simp only [List.length_cons] at hk; omega) _ rfl
      simp only [List.length_cons]
      omega

theorem erase_types_length (ls : List Wire.Byte) :
    ls.eraseDups.length = ls.length ↔ ls.Nodup := by
  generalize hk : ls.length = k
  induction k using Nat.strong_induction_on generalizing ls with
  | _ k ih =>
    rw [← hk]
    cases ls with
    | nil => simp
    | cons b bs =>
      rw [List.eraseDups_cons]
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.nodup_cons]
      have hf := List.length_filter_le (fun c => !c == b) bs
      have ht := erase_types_length_le (bs.filter (fun c => !c == b))
      have hi := ih bs.length (by simp only [List.length_cons] at hk; omega) bs rfl
      constructor
      · intro he
        have hlen : (bs.filter (fun c => !c == b)).length = bs.length := by omega
        have hmem := List.length_filter_eq_length_iff.mp hlen
        have hn : b ∉ bs := by
          intro hm
          simpa using hmem b hm
        have hfilter : bs.filter (fun c => !c == b) = bs := by
          apply List.filter_eq_self.mpr
          intro c hc
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          intro he
          exact hn (he ▸ hc)
        rw [hfilter] at he
        exact ⟨hn, hi.mp he⟩
      · rintro ⟨hn, hd⟩
        have hfilter : bs.filter (fun c => !c == b) = bs := by
          apply List.filter_eq_self.mpr
          intro c hc
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          intro he
          exact hn (he ▸ hc)
        rw [hfilter]
        exact hi.mpr hd

theorem payload_length_le (ns : List ServerName) (n : ServerName) (hn : n ∈ ns) :
    n.payload.length ≤ size ns := by
  induction ns with
  | nil => simp at hn
  | cons m ms ih =>
    rw [size_cons]
    rcases List.mem_cons.mp hn with he | hm
    · subst n; omega
    · have ht := ih hm; omega

theorem list_valid (ns : List ServerName) :
    sniListValid ns = (!ns.isEmpty && decide (tailValid (fun _ => false) 0 ns)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sniListValid, tailValid, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, Nat.zero_add,
    List.all_eq_true, payloadValid]
  rw [show (ns.map (fun n => n.nameType)).eraseDups.length = ns.length ↔
      (ns.map (fun n => n.nameType)).Nodup by
    simpa only [List.length_map] using erase_types_length (ns.map (fun n => n.nameType))]
  change (((1 ≤ size ns ∧ size ns ≤ 65535) ∧ _) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨⟨hl, hb⟩, hd⟩, ht⟩
    refine ⟨?_, hb, hd, ?_⟩
    · intro he; subst ns; simp [size] at hl
    · intro n hn
      exact ⟨True.intro, (ht n hn).2⟩
  · rintro ⟨hn, hb, hd, ht⟩
    refine ⟨⟨⟨?_, hb⟩, hd⟩, ?_⟩
    · cases ns with
      | nil => contradiction
      | cons n ns => rw [size_cons]; omega
    · intro n hm
      exact ⟨Nat.le_trans (payload_length_le ns n hm) hb, (ht n hm).2⟩

end DomainNameSniFacts

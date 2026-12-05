import FictionetEngineDns
import DnsEngine.Effect.Lookup.RoundPlace
import DnsEngine.Effect.Lookup.AllInRound
import DnsEngine.Effect.Slots.ShiftDown
import DnsEngine.Record.Resolver

/-! # `lookup::rotate`

`nextRound`: the round restarts when every eligible server was tried
(`allIn`, `restarted`); `server` moves to the front of the round from its
place (`fronted`), the round growing by one when it was not in it; and the
round restarts again when that completes it. A server with no place inside
the table leaves the round as it is. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

variable {S A : Usize}

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_pred (a : Usize) (h : 0 < a.val) :
    ∃ c : Usize, a - 1#usize = ok c ∧ c.val = a.val - 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simp at hv; omega⟩

/-- The lookup with its round restarted when `allIn`. -/
def restarted (p : Pending S A) (allIn : Bool) : Pending S A :=
  if allIn then { p with round_count := 0#usize } else p

/-- The round with the entries before `place` moved down one. -/
def shiftedRound (p : Pending S A) (place : Nat) : Array U8 S :=
  Array.from (DnsEffect.Slots.shiftDown p.round.val place)
    (by rw [DnsEffect.Slots.shiftDown_length, p.round.property])

/-- The round with the entries before `place` moved down one and `server` first. -/
def fronted (p : Pending S A) (place : Nat) (server : Usize) : Array U8 S :=
  (shiftedRound p place).set 0#usize (UScalar.cast .U8 server)

/-- What `rotate` does. -/
inductive Rotate (p : Pending S A) (server : Usize) (retry : U32) (allIn : Bool) :
    Pending S A → Prop
  | placed {place c : Usize} {b : Bool}
      (find : lookup.round_place (restarted p allIn) server = ok place) (inside : place.val < S.val)
      (grow : place = (restarted p allIn).round_count →
        (restarted p allIn).round_count + 1#usize = ok c)
      (same : place ≠ (restarted p allIn).round_count → c = (restarted p allIn).round_count)
      (all : lookup.all_in_round
        { restarted p allIn with
          round := fronted (restarted p allIn) place.val server
          round_count := c } retry = ok b) :
      Rotate p server retry allIn
        { restarted p allIn with
          round := fronted (restarted p allIn) place.val server
          round_count := if b then 0#usize else c }
  | unplaced {place : Usize} {b : Bool}
      (find : lookup.round_place (restarted p allIn) server = ok place) (outside : S.val ≤ place.val)
      (all : lookup.all_in_round (restarted p allIn) retry = ok b) :
      Rotate p server retry allIn
        (if b then { restarted p allIn with round_count := 0#usize } else restarted p allIn)

private def downFrom {α : Type} (o : List α) (k place : Nat) : List α :=
  o.mapIdx fun i x => if k < i ∧ i ≤ place then o.getD (i - 1) x else x

private theorem downFrom_length {α : Type} (o : List α) (k place : Nat) :
    (downFrom o k place).length = o.length := by
  simp [downFrom]

private theorem downFrom_getElem? {α : Type} (o : List α) (k place i : Nat) :
    (downFrom o k place)[i]? =
      if k < i ∧ i ≤ place ∧ i < o.length then o[i - 1]? else o[i]? := by
  unfold downFrom
  rw [List.getElem?_mapIdx]
  by_cases hi : i < o.length
  · rw [List.getElem?_eq_getElem hi]
    simp only [Option.map_some]
    by_cases hc : k < i ∧ i ≤ place
    · simp [hc, hi, List.getD, List.getElem?_eq_getElem (show i - 1 < o.length by omega)]
    · simp [hc]; omega
  · rw [List.getElem?_eq_none_iff.mpr (by omega : o.length ≤ i)]
    simp [hi]

private theorem loop_eq (o cur : Array U8 S) (place k : Usize) (hp : place.val < S.val)
    (hk : k.val ≤ place.val) (hcur : cur.val = downFrom o.val k.val place.val) :
    lookup.rotate_loop cur k =
      ok (Array.from (DnsEffect.Slots.shiftDown o.val place.val)
        (by rw [DnsEffect.Slots.shiftDown_length, o.property])) := by
  unfold lookup.rotate_loop
  have hol : o.val.length = S.val := o.property
  have hlen : cur.val.length = S.val := cur.property
  by_cases hz : k > 0#usize
  · have hzv : 0 < k.val := by scalar_tac
    obtain ⟨km, hkm, hkmv⟩ := usize_pred k hzv
    have hl : km.val < cur.val.length := by omega
    have hko : km.val < o.val.length := by omega
    have hidx : Array.index_usize cur km = ok (cur.val[km.val]'hl) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hl]
    have hread : cur.val[km.val]'hl = o.val[km.val]'hko := by
      have h1 := downFrom_getElem? o.val k.val place.val km.val
      rw [← hcur] at h1
      simp only [show ¬ (k.val < km.val ∧ km.val ≤ place.val ∧ km.val < o.val.length) by omega,
        ↓reduceIte, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hko,
        Option.some.injEq] at h1
      exact h1
    obtain ⟨cur1, hu, hcur1⟩ := ok_of_spec (Array.update_spec cur k (cur.val[km.val]'hl)
      (by scalar_tac))
    simp only [hz, ↓reduceIte, hkm, hidx, bind_ok, hu]
    rw [hread] at hcur1
    apply loop_eq o cur1 place km hp (by omega)
    rw [hcur1, Array.set_val_eq]
    apply List.ext_getElem?; intro i
    rw [List.getElem?_set, hcur, downFrom_getElem?, downFrom_getElem?]
    by_cases hi : k.val = i
    · simp only [hi, ↓reduceIte, downFrom_length, show i < o.val.length by omega,
        show km.val < i ∧ i ≤ place.val ∧ i < o.val.length by omega, and_self]
      simp [List.getElem?_eq_getElem hko, show i - 1 = km.val by omega]
    · simp only [hi, ↓reduceIte]
      by_cases hcnd : k.val < i ∧ i ≤ place.val ∧ i < o.val.length
      · simp only [hcnd, and_self, ↓reduceIte,
          show km.val < i ∧ i ≤ place.val ∧ i < o.val.length by omega]
      · simp only [hcnd, ↓reduceIte,
          show ¬ (km.val < i ∧ i ≤ place.val ∧ i < o.val.length) by omega]
  · have hzv : k.val = 0 := by scalar_tac
    simp only [hz, ↓reduceIte]
    congr 1
    rw [Array.eq_iff, hcur, Array.from_val, hzv]
    apply List.ext_getElem?; intro i
    rw [downFrom_getElem?, DnsEffect.Slots.shiftDown_getElem?]
    by_cases hcnd : 0 < i ∧ i ≤ place.val ∧ i < o.val.length
    · simp only [hcnd, and_self, ↓reduceIte,
        show 1 ≤ i ∧ i ≤ place.val ∧ i < o.val.length by omega]
    · simp only [hcnd, ↓reduceIte, show ¬ (1 ≤ i ∧ i ≤ place.val ∧ i < o.val.length) by omega]
termination_by k.val
decreasing_by all_goals omega

private theorem rotate_loop_eq (p : Pending S A) (place : Usize) (hp : place.val < S.val) :
    lookup.rotate_loop p.round place = ok (shiftedRound p place.val) := by
  unfold shiftedRound
  apply loop_eq p.round p.round place place hp (le_refl _)
  apply List.ext_getElem?; intro i
  rw [downFrom_getElem?]
  simp only [show ¬ (place.val < i ∧ i ≤ place.val ∧ i < p.round.val.length) by omega, ↓reduceIte]

private theorem restart_eq (p : Pending S A) (allIn : Bool) :
    (if allIn then ok { p with round_count := 0#usize } else ok p : Result (Pending S A)) =
      ok (restarted p allIn) := by
  unfold restarted; split <;> rfl

/-- The effect of `lookup::rotate`. -/
theorem rotate_effect (p p' : Pending S A) (server : Usize) (retry : U32) (allIn : Bool) :
    lookup.rotate p server retry allIn = ok p' ↔ Rotate p server retry allIn p' := by
  unfold lookup.rotate
  rw [restart_eq, bind_ok]
  obtain ⟨place, hplace, -⟩ := round_place_spec (restarted p allIn) server
  rw [hplace, bind_ok]
  by_cases hin : place < S
  · have hinv : place.val < S.val := hin
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Array.update_spec (shiftedRound (restarted p allIn) place.val)
      0#usize (UScalar.cast .U8 server) (by scalar_tac))
    have hfront : a1 = fronted (restarted p allIn) place.val server := by rw [ha1v]; rfl
    simp only [hin, ↓reduceIte, rotate_loop_eq _ place hinv, bind_ok, lift, ha1, hfront]
    constructor
    · intro h
      obtain ⟨c, hc, h⟩ := bind_ok_inv h
      obtain ⟨b, hb, h⟩ := bind_ok_inv h
      have hgrow : place = (restarted p allIn).round_count →
          (restarted p allIn).round_count + 1#usize = ok c := by
        intro he; simp only [he, ↓reduceIte] at hc; exact hc
      have hsame : place ≠ (restarted p allIn).round_count → c = (restarted p allIn).round_count := by
        intro hne; simp only [hne, ↓reduceIte, ok.injEq] at hc; exact hc.symm
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        subst h
        exact .placed hplace hinv hgrow hsame hb
      · simp only [↓reduceIte, ok.injEq] at h
        subst h
        exact .placed hplace hinv hgrow hsame hb
    · intro h
      cases h with
      | @placed place' c b find inside grow same all =>
        rw [hplace, ok.injEq] at find
        subst find
        have hc : (if place = (restarted p allIn).round_count then
            (restarted p allIn).round_count + 1#usize else ok (restarted p allIn).round_count) =
            ok c := by
          split
          · rename_i he; exact grow he
          · rename_i hne; rw [same hne]
        rw [hc, bind_ok, all, bind_ok]
        cases b <;> rfl
      | unplaced find outside _ =>
        rw [hplace, ok.injEq] at find; subst find; omega
  · have hinv : S.val ≤ place.val := by scalar_tac
    simp only [hin, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨b, hb, h⟩ := bind_ok_inv h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        subst h
        exact .unplaced hplace hinv hb
      · simp only [↓reduceIte, ok.injEq] at h
        subst h
        exact .unplaced hplace hinv hb
    · intro h
      cases h with
      | placed find inside _ _ _ =>
        rw [hplace, ok.injEq] at find; subst find; omega
      | @unplaced place' b find outside all =>
        rw [hplace, ok.injEq] at find
        subst find
        rw [all, bind_ok]
        cases b <;> rfl

/-- What `rotate` keeps: it changes the round only. -/
structure RotateKeeps (p p' : Pending S A) : Prop where
  udp_sends : p'.udp_sends = p.udp_sends
  tcp_sends : p'.tcp_sends = p.tcp_sends
  remaining : p'.remaining = p.remaining
  tcp : p'.tcp = p.tcp

/-- `rotate` keeps the send counts, the work left and the transport. -/
theorem Rotate.keeps {p p' : Pending S A} {server : Usize} {retry : U32} {allIn : Bool}
    (run : Rotate p server retry allIn p') : RotateKeeps p p' := by
  cases run with
  | placed => cases allIn <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | @unplaced _ b _ _ _ => cases b <;> cases allIn <;> exact ⟨rfl, rfl, rfl, rfl⟩

open DnsResolverRecord in
/-- `rotate` changes the round only. -/
theorem Rotate.same {p p' : Pending S A} {server : Usize} {retry : U32} {allIn : Bool}
    (run : Rotate p server retry allIn p') :
    ∀ k, k ∉ [PendingPart.round, PendingPart.round_count] → k.Same p p' := by
  have hr : ∀ k, k ∉ [PendingPart.round, PendingPart.round_count] →
      k.Same p (restarted p allIn) := by
    unfold restarted
    split
    · pending_same
    · exact fun k _ => PendingPart.Same.refl k p
  have hc : ∀ (q : Pending S A) (c : Usize), ∀ k,
      k ∉ [PendingPart.round, PendingPart.round_count] → k.Same q { q with round_count := c } := by
    intro q c; pending_same
  have hb : ∀ (q : Pending S A) (r : Array U8 S) (c : Usize), ∀ k,
      k ∉ [PendingPart.round, PendingPart.round_count] →
        k.Same q { q with round := r, round_count := c } := by
    intro q r c; pending_same
  intro k hk
  cases run with
  | placed => exact (hr k hk).trans (hb _ _ _ k hk)
  | unplaced =>
    split
    · exact (hr k hk).trans (hc _ _ k hk)
    · exact hr k hk

end DnsEffect.Lookup

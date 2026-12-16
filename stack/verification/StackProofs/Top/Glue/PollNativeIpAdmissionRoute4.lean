import StackProofs.Top.Glue.PollEntryIpRevalidate6Static

/-! The IPv4 static route the native table scan selects, as a function of the
ordered route list, the destination and the clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- Native match predicate for an IPv4 static route entry at time `now`
(`expires_at > now`, `prefix_len ≤ 32`, nonzero gateway, masked prefix match). -/
def route4MatchesAt (now : U64) (dst : U32) (r : routes.Route4) : Bool :=
  decide (now.val < r.expires_at.val) && decide (r.prefix_len.val ≤ 32) &&
  decide (r.gateway ≠ 0#u32) &&
  decide ((r.«prefix».bv &&& maskOf r.prefix_len.val) = (dst.bv &&& maskOf r.prefix_len.val))

/-- Single left-to-right scan step of `routes.lookup4_loop`: replaces the best
match only on a strictly longer prefix, so earlier routes win ties. -/
def selectRoute4Step (now : U64) (dst : U32)
    (acc : Option (U8 × U32)) (r : routes.Route4) : Option (U8 × U32) :=
  if route4MatchesAt now dst r then
    match acc with
    | none => some (r.prefix_len, r.gateway)
    | some (bestLen, bestGw) =>
      if bestLen.val < r.prefix_len.val then some (r.prefix_len, r.gateway)
      else some (bestLen, bestGw)
  else acc

/-- Deterministic IPv4 static-route gateway selected by native `routes.lookup4`
over the ordered route list `rs` at time `now`. -/
def selectRoute4 (rs : List routes.Route4) (dst : U32) (now : U64) : Option U32 :=
  (rs.foldl (selectRoute4Step now dst) none).map Prod.snd

theorem selectRoute4_nil (dst : U32) (now : U64) : selectRoute4 [] dst now = none := rfl

private theorem selectRoute4Step_nonzero (now : U64) (dst : U32) :
    ∀ (rs : List routes.Route4) (acc : Option (U8 × U32)),
      (∀ p, acc = some p → p.2 ≠ 0#u32) →
      ∀ p, rs.foldl (selectRoute4Step now dst) acc = some p → p.2 ≠ 0#u32 := by
  intro rs
  induction rs with
  | nil => intro acc hacc p hp; exact hacc p hp
  | cons r rs ih =>
    intro acc hacc p hp
    apply ih (selectRoute4Step now dst acc r) _ p hp
    intro q hq; unfold selectRoute4Step at hq
    cases hm : route4MatchesAt now dst r with
    | false => simp only [hm, Bool.false_eq_true, ↓reduceIte] at hq; exact hacc q hq
    | true =>
      simp only [hm, ↓reduceIte] at hq
      have hgw : r.gateway ≠ 0#u32 := by
        unfold route4MatchesAt at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.2
      cases acc with
      | none => cases hq; exact hgw
      | some ab => dsimp only at hq; split at hq <;> (cases hq; first | exact hgw | exact hacc ab rfl)

theorem selectRoute4_nonzero (rs : List routes.Route4) (dst : U32) (now : U64) {gw : U32}
    (h : selectRoute4 rs dst now = some gw) : gw ≠ 0#u32 := by
  unfold selectRoute4 at h
  cases hfold : rs.foldl (selectRoute4Step now dst) none with
  | none => rw [hfold] at h; cases h
  | some p =>
    rw [hfold, Option.map_some, Option.some.injEq] at h; subst h
    exact selectRoute4Step_nonzero now dst rs none (fun _ hc => by cases hc) p hfold

theorem selectRoute4_expired_cons (r : routes.Route4) (rs : List routes.Route4)
    (dst : U32) (now : U64) (hexp : r.expires_at.val ≤ now.val) :
    selectRoute4 (r :: rs) dst now = selectRoute4 rs dst now := by
  have hfalse : route4MatchesAt now dst r = false := by
    unfold route4MatchesAt
    have hnot : ¬ (now.val < r.expires_at.val) := by omega
    simp [hnot]
  simp only [selectRoute4, List.foldl_cons, selectRoute4Step, hfalse, Bool.false_eq_true, ↓reduceIte]

theorem selectRoute4_tie_first_wins (r₁ r₂ : routes.Route4) (dst : U32) (now : U64)
    (hm₁ : route4MatchesAt now dst r₁ = true) (hm₂ : route4MatchesAt now dst r₂ = true)
    (hTie : r₂.prefix_len.val ≤ r₁.prefix_len.val) :
    selectRoute4 [r₁, r₂] dst now = some r₁.gateway := by
  have hnot : ¬ (r₁.prefix_len.val < r₂.prefix_len.val) := by omega
  simp [selectRoute4, selectRoute4Step, hm₁, hm₂, hnot]

private theorem foldl_selectRoute4Step_some (now : U64) (dst : U32) :
    ∀ (rs : List routes.Route4) (p : U8 × U32),
      ∃ q, rs.foldl (selectRoute4Step now dst) (some p) = some q := by
  intro rs; induction rs with
  | nil => intro p; exact ⟨p, rfl⟩
  | cons r rs ih =>
    intro p; simp only [List.foldl_cons, selectRoute4Step]
    split
    · split <;> exact ih _
    · exact ih p

private theorem lookup4_loop_eq_fold (table : Slice routes.Route4) (dst : U32) (now : U64)
    (limit : Usize) (hlim : limit.val ≤ table.length) :
    ∀ (n : Nat) (k : Usize) (found : Bool) (bestLen : U8) (bestGw : U32),
      limit.val - k.val ≤ n → k.val ≤ limit.val →
      let acc : Option (U8 × U32) := if found then some (bestLen, bestGw) else none
      let final := ((table.val.take limit.val).drop k.val).foldl (selectRoute4Step now dst) acc
      routes.lookup4_loop table dst now limit found bestLen bestGw k =
        match final with | none => ok (false, bestGw) | some (_, gw) => ok (true, gw) := by
  intro n; induction n with
  | zero =>
    intro k found bestLen bestGw hn hle
    have hlt : ¬ (k < limit) := fun h => by have : k.val < limit.val := h; omega
    have hdrop : (table.val.take limit.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; omega
    rw [routes.lookup4_loop]; simp only [hlt, ↓reduceIte, hdrop, List.foldl_nil]; cases found <;> rfl
  | succ n ih =>
    intro k found bestLen bestGw hn hle
    by_cases hlt : k < limit
    · have hklt : k.val < limit.val := hlt
      have hktab : k.val < table.length := lt_of_lt_of_le hklt hlim
      obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec table k hktab)
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
        (UScalar.add_spec (x := k) (y := 1#usize) (by have := table.property; scalar_tac))
      have hk1val : k1.val = k.val + 1 := by simpa using hk1v
      have hdrop : (table.val.take limit.val).drop k.val =
          r :: (table.val.take limit.val).drop k1.val := by
        rw [hk1val]
        have hlenT : k.val < (table.val.take limit.val).length := by
          rw [List.length_take]; exact Nat.lt_min.mpr ⟨hklt, by simpa [Slice.length] using hktab⟩
        rw [List.drop_eq_getElem_cons hlenT, List.getElem_take, hrv]
      let acc : Option (U8 × U32) := if found then some (bestLen, bestGw) else none
      have hcond : (((r.expires_at > now) && (r.prefix_len <= 32#u8)) && (r.gateway != 0#u32)) = true ↔
          (now.val < r.expires_at.val ∧ r.prefix_len.val ≤ 32 ∧ r.gateway ≠ 0#u32) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by scalar_tac, by scalar_tac, h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨⟨by scalar_tac, by scalar_tac⟩, h3⟩⟩
      by_cases hc : (((r.expires_at > now) && (r.prefix_len <= 32#u8)) && (r.gateway != 0#u32)) = true
      · obtain ⟨hexp, hplen, hgwne⟩ := hcond.mp hc
        obtain ⟨mask, hmaskRun, hmaskBv⟩ := ok_of_spec (mask4_spec r.prefix_len)
        have heq_iff : (r.«prefix» &&& mask) = (dst &&& mask) ↔
            (r.«prefix».bv &&& maskOf r.prefix_len.val) = (dst.bv &&& maskOf r.prefix_len.val) := by
          have h1 : (r.«prefix» &&& mask).bv = r.«prefix».bv &&& maskOf r.prefix_len.val := by
            rw [← hmaskBv]; rfl
          have h2 : (dst &&& mask).bv = dst.bv &&& maskOf r.prefix_len.val := by
            rw [← hmaskBv]; rfl
          rw [← h1, ← h2]
          exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
        by_cases hmeq : (r.«prefix» &&& mask) = (dst &&& mask)
        · have hmatch : route4MatchesAt now dst r = true := by
            unfold route4MatchesAt; simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨hexp, hplen⟩, hgwne⟩, heq_iff.mp hmeq⟩
          by_cases hbetter : ((¬ found) || (r.prefix_len > bestLen)) = true
          · have hstep : selectRoute4Step now dst acc r = some (r.prefix_len, r.gateway) := by
              unfold selectRoute4Step; simp only [hmatch, ↓reduceIte]
              cases found with
              | false => rfl
              | true =>
                simp only [acc, ↓reduceIte]
                have hgt : bestLen.val < r.prefix_len.val := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hbetter
                  rcases hbetter with hnf | hgt'
                  · exact absurd trivial hnf
                  · exact hgt'
                simp only [hgt, ↓reduceIte]
            have hrec := ih k1 true r.prefix_len r.gateway (by omega) (by omega)
            dsimp only at hrec; simp only [↓reduceIte] at hrec
            rw [routes.lookup4_loop]
            simp only [hlt, ↓reduceIte, hr, hc, hmaskRun, hmeq, hbetter, hk1, lift, bind_ok,
              uncurry_apply_pair]
            rw [hdrop, List.foldl_cons, hstep]
            obtain ⟨⟨_, gw⟩, hsome⟩ := foldl_selectRoute4Step_some now dst
              ((table.val.take limit.val).drop k1.val) (r.prefix_len, r.gateway)
            rw [hsome] at hrec ⊢; exact hrec
          · have hft : found = true := by cases found with | false => simp at hbetter | true => rfl
            have hnotlt : ¬ (bestLen.val < r.prefix_len.val) := by
              subst hft; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbetter
              intro h; exact hbetter.2 (by scalar_tac)
            have hstep : selectRoute4Step now dst acc r = acc := by
              unfold selectRoute4Step; simp only [hmatch, ↓reduceIte, acc, hft, ↓reduceIte, hnotlt]
            have hrec := ih k1 found bestLen bestGw (by omega) (by omega)
            rw [routes.lookup4_loop]
            simp only [hlt, ↓reduceIte, hr, hc, hmaskRun, hmeq, hbetter, Bool.false_eq_true, hk1,
              lift, bind_ok, uncurry_apply_pair]
            dsimp only at hrec ⊢; rw [hdrop, List.foldl_cons, hstep]; exact hrec
        · have hnomatch : route4MatchesAt now dst r = false := by
            unfold route4MatchesAt
            have hneq : ¬ ((r.«prefix».bv &&& maskOf r.prefix_len.val) =
                (dst.bv &&& maskOf r.prefix_len.val)) := fun h => hmeq (heq_iff.mpr h)
            simp [hneq]
          have hstep : selectRoute4Step now dst acc r = acc := by
            unfold selectRoute4Step; simp only [hnomatch, Bool.false_eq_true, ↓reduceIte]
          have hrec := ih k1 found bestLen bestGw (by omega) (by omega)
          rw [routes.lookup4_loop]
          simp only [hlt, ↓reduceIte, hr, hc, hmaskRun, hmeq, hk1, lift, bind_ok, uncurry_apply_pair]
          dsimp only at hrec ⊢; rw [hdrop, List.foldl_cons, hstep]; exact hrec
      · have hnomatch : route4MatchesAt now dst r = false := by
          cases hrm : route4MatchesAt now dst r with
          | false => rfl
          | true =>
            exfalso; unfold route4MatchesAt at hrm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrm
            exact hc (hcond.mpr ⟨hrm.1.1.1, hrm.1.1.2, hrm.1.2⟩)
        have hstep : selectRoute4Step now dst acc r = acc := by
          unfold selectRoute4Step; simp only [hnomatch, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih k1 found bestLen bestGw (by omega) (by omega)
        rw [routes.lookup4_loop]
        simp only [hlt, ↓reduceIte, hr, hc, Bool.false_eq_true, hk1, bind_ok, uncurry_apply_pair]
        dsimp only at hrec ⊢; rw [hdrop, List.foldl_cons, hstep]; exact hrec
    · have hdrop : (table.val.take limit.val).drop k.val = [] := by
        have : ¬ k.val < limit.val := hlt; rw [List.drop_eq_nil_iff, List.length_take]; omega
      rw [routes.lookup4_loop]; simp only [hlt, ↓reduceIte, hdrop, List.foldl_nil]; cases found <;> rfl

theorem lookup4_eq_selectRoute4 (table : Slice routes.Route4) (len : Usize) (dst : U32) (now : U64) :
    routes.lookup4 table len dst now = ok (selectRoute4 (table.val.take len.val) dst now) := by
  unfold routes.lookup4 selectRoute4; dsimp only
  let lim : Usize := if len < Slice.len table then len else Slice.len table
  have hlim_le : lim.val ≤ table.length := by dsimp only [lim]; split_ifs with h <;> [scalar_tac; exact le_refl _]
  have htake_eq : table.val.take lim.val = table.val.take len.val := by
    dsimp only [lim]; split_ifs with h
    · rfl
    · have hge : table.val.length ≤ len.val := by
        have : table.length ≤ len.val := by scalar_tac
        simpa [Slice.length] using this
      show table.val.take table.val.length = table.val.take len.val
      rw [List.take_length, List.take_of_length_le hge]
  have hlim_eq : (if len < Slice.len table then ok len else ok (Slice.len table)) = ok lim := by dsimp only [lim]; split_ifs <;> rfl
  rw [hlim_eq, bind_ok]
  have hloop := lookup4_loop_eq_fold table dst now lim hlim_le lim.val 0#usize false 0#u8 0#u32 (by simp) (Nat.zero_le _)
  dsimp only at hloop
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Bool.false_eq_true, ↓reduceIte, htake_eq] at hloop
  rw [hloop]
  cases (table.val.take len.val).foldl (selectRoute4Step now dst) none with
  | none => simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  | some p => simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Option.map_some]

/-- `selectRoute4` satisfies the RFC longest-prefix specification `LongestPrefixRoute4`. -/
theorem selectRoute4_longest_prefix (table : Slice routes.Route4) (len : Usize)
    (dst : U32) (now : U64) :
    LongestPrefixRoute4
      ((table.val.take len.val).map fun r =>
        ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst.bv now.val ((selectRoute4 (table.val.take len.val) dst now).map UScalar.bv) := by
  obtain ⟨res, hrun, hlong⟩ := IpLayerRoutes.lookup4_rfc table len dst now
  have hEq : res = selectRoute4 (table.val.take len.val) dst now :=
    Result.ok_injective (hrun.symm.trans (lookup4_eq_selectRoute4 table len dst now))
  rwa [hEq] at hlong

#print axioms lookup4_eq_selectRoute4
#print axioms selectRoute4_longest_prefix

end StackGlue.Poll

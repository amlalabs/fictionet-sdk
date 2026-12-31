import IpLayer.Top.Form.SelectRoute
import IpLayer.Top.Routes.DefaultPlace

/-! The IPv6 static route the native table scan selects, as a function of the
ordered route list, the destination and the clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

theorem selectRoute6_nil (dst : U128) (now : U64) : selectRoute6 [] dst now = none := rfl

private theorem selectRoute6Step_nonzero (now : U64) (dst : U128) :
    ∀ (rs : List routes.Route6) (acc : Option (U8 × U128)),
      (∀ p, acc = some p → p.2 ≠ 0#u128) →
      ∀ p, rs.foldl (selectRoute6Step now dst) acc = some p → p.2 ≠ 0#u128 := by
  intro rs
  induction rs with
  | nil => intro acc hacc p hp; exact hacc p hp
  | cons r rs ih =>
    intro acc hacc p hp
    apply ih (selectRoute6Step now dst acc r) _ p hp
    intro q hq; unfold selectRoute6Step at hq
    cases hm : route6MatchesAt now dst r with
    | false => simp only [hm, Bool.false_eq_true, ↓reduceIte] at hq; exact hacc q hq
    | true =>
      simp only [hm, ↓reduceIte] at hq
      have hgw : r.gateway ≠ 0#u128 := by
        unfold route6MatchesAt at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.2
      cases acc with
      | none => cases hq; exact hgw
      | some ab => dsimp only at hq; split at hq <;> (cases hq; first | exact hgw | exact hacc ab rfl)

theorem selectRoute6_nonzero (rs : List routes.Route6) (dst : U128) (now : U64) {gw : U128}
    (h : selectRoute6 rs dst now = some gw) : gw ≠ 0#u128 := by
  unfold selectRoute6 at h
  cases hfold : rs.foldl (selectRoute6Step now dst) none with
  | none => rw [hfold] at h; cases h
  | some p =>
    rw [hfold, Option.map_some, Option.some.injEq] at h; subst h
    exact selectRoute6Step_nonzero now dst rs none (fun _ hc => by cases hc) p hfold

theorem selectRoute6_expired_cons (r : routes.Route6) (rs : List routes.Route6)
    (dst : U128) (now : U64) (hexp : r.expires_at.val ≤ now.val) :
    selectRoute6 (r :: rs) dst now = selectRoute6 rs dst now := by
  have hfalse : route6MatchesAt now dst r = false := by
    unfold route6MatchesAt
    have hnot : ¬ (now.val < r.expires_at.val) := by omega
    simp [hnot]
  simp only [selectRoute6, List.foldl_cons, selectRoute6Step, hfalse, Bool.false_eq_true, ↓reduceIte]

theorem selectRoute6_tie_first_wins (r₁ r₂ : routes.Route6) (dst : U128) (now : U64)
    (hm₁ : route6MatchesAt now dst r₁ = true) (hm₂ : route6MatchesAt now dst r₂ = true)
    (hTie : r₂.prefix_len.val ≤ r₁.prefix_len.val) :
    selectRoute6 [r₁, r₂] dst now = some r₁.gateway := by
  have hnot : ¬ (r₁.prefix_len.val < r₂.prefix_len.val) := by omega
  simp [selectRoute6, selectRoute6Step, hm₁, hm₂, hnot]

private theorem foldl_selectRoute6Step_some (now : U64) (dst : U128) :
    ∀ (rs : List routes.Route6) (p : U8 × U128),
      ∃ q, rs.foldl (selectRoute6Step now dst) (some p) = some q := by
  intro rs; induction rs with
  | nil => intro p; exact ⟨p, rfl⟩
  | cons r rs ih =>
    intro p; simp only [List.foldl_cons, selectRoute6Step]
    split
    · split <;> exact ih _
    · exact ih p

private theorem lookup6_loop_eq_fold (table : Slice routes.Route6) (dst : U128) (now : U64)
    (limit : Usize) (hlim : limit.val ≤ table.length) :
    ∀ (n : Nat) (k : Usize) (found : Bool) (bestLen : U8) (bestGw : U128),
      limit.val - k.val ≤ n → k.val ≤ limit.val →
      let acc : Option (U8 × U128) := if found then some (bestLen, bestGw) else none
      let final := ((table.val.take limit.val).drop k.val).foldl (selectRoute6Step now dst) acc
      routes.lookup6_loop table dst now limit found bestLen bestGw k =
        match final with | none => ok (false, bestLen, bestGw) | some (len, gw) => ok (true, len, gw) := by
  intro n; induction n with
  | zero =>
    intro k found bestLen bestGw hn hle
    have hlt : ¬ (k < limit) := fun h => by have : k.val < limit.val := h; omega
    have hdrop : (table.val.take limit.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; omega
    rw [routes.lookup6_loop]; simp only [hlt, ↓reduceIte, hdrop, List.foldl_nil]; cases found <;> rfl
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
      let acc : Option (U8 × U128) := if found then some (bestLen, bestGw) else none
      have hcond : (((r.expires_at > now) && (r.prefix_len <= 128#u8)) && (r.gateway != 0#u128)) = true ↔
          (now.val < r.expires_at.val ∧ r.prefix_len.val ≤ 128 ∧ r.gateway ≠ 0#u128) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by scalar_tac, by scalar_tac, h3⟩,
               fun ⟨h1, h2, h3⟩ => ⟨⟨by scalar_tac, by scalar_tac⟩, h3⟩⟩
      by_cases hc : (((r.expires_at > now) && (r.prefix_len <= 128#u8)) && (r.gateway != 0#u128)) = true
      · obtain ⟨hexp, hplen, hgwne⟩ := hcond.mp hc
        obtain ⟨mask, hmaskRun, hmaskBv⟩ := ok_of_spec (mask6_spec r.prefix_len)
        have heq_iff : (r.«prefix» &&& mask) = (dst &&& mask) ↔
            (r.«prefix».bv &&& mask6Of r.prefix_len.val) = (dst.bv &&& mask6Of r.prefix_len.val) := by
          have h1 : (r.«prefix» &&& mask).bv = r.«prefix».bv &&& mask6Of r.prefix_len.val := by
            rw [← hmaskBv]; rfl
          have h2 : (dst &&& mask).bv = dst.bv &&& mask6Of r.prefix_len.val := by
            rw [← hmaskBv]; rfl
          rw [← h1, ← h2]
          exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
        by_cases hmeq : (r.«prefix» &&& mask) = (dst &&& mask)
        · have hmatch : route6MatchesAt now dst r = true := by
            unfold route6MatchesAt; simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨hexp, hplen⟩, hgwne⟩, heq_iff.mp hmeq⟩
          by_cases hbetter : ((¬ found) || (r.prefix_len > bestLen)) = true
          · have hstep : selectRoute6Step now dst acc r = some (r.prefix_len, r.gateway) := by
              unfold selectRoute6Step; simp only [hmatch, ↓reduceIte]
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
            rw [routes.lookup6_loop]
            simp only [hlt, ↓reduceIte, hr, hc, hmaskRun, hmeq, hbetter, hk1, lift, bind_ok,
              uncurry_apply_pair]
            rw [hdrop, List.foldl_cons, hstep]
            obtain ⟨⟨len, gw⟩, hsome⟩ := foldl_selectRoute6Step_some now dst
              ((table.val.take limit.val).drop k1.val) (r.prefix_len, r.gateway)
            rw [hsome] at hrec ⊢; exact hrec
          · have hft : found = true := by cases found with | false => simp at hbetter | true => rfl
            have hnotlt : ¬ (bestLen.val < r.prefix_len.val) := by
              subst hft; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbetter
              intro h; exact hbetter.2 (by scalar_tac)
            have hstep : selectRoute6Step now dst acc r = acc := by
              unfold selectRoute6Step; simp only [hmatch, ↓reduceIte, acc, hft, ↓reduceIte, hnotlt]
            have hrec := ih k1 found bestLen bestGw (by omega) (by omega)
            rw [routes.lookup6_loop]
            simp only [hlt, ↓reduceIte, hr, hc, hmaskRun, hmeq, hbetter, Bool.false_eq_true, hk1,
              lift, bind_ok, uncurry_apply_pair]
            dsimp only at hrec ⊢; rw [hdrop, List.foldl_cons, hstep]; exact hrec
        · have hnomatch : route6MatchesAt now dst r = false := by
            unfold route6MatchesAt
            have hneq : ¬ ((r.«prefix».bv &&& mask6Of r.prefix_len.val) =
                (dst.bv &&& mask6Of r.prefix_len.val)) := fun h => hmeq (heq_iff.mpr h)
            simp [hneq]
          have hstep : selectRoute6Step now dst acc r = acc := by
            unfold selectRoute6Step; simp only [hnomatch, Bool.false_eq_true, ↓reduceIte]
          have hrec := ih k1 found bestLen bestGw (by omega) (by omega)
          rw [routes.lookup6_loop]
          simp only [hlt, ↓reduceIte, hr, hc, hmaskRun, hmeq, hk1, lift, bind_ok, uncurry_apply_pair]
          dsimp only at hrec ⊢; rw [hdrop, List.foldl_cons, hstep]; exact hrec
      · have hnomatch : route6MatchesAt now dst r = false := by
          cases hrm : route6MatchesAt now dst r with
          | false => rfl
          | true =>
            exfalso; unfold route6MatchesAt at hrm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrm
            exact hc (hcond.mpr ⟨hrm.1.1.1, hrm.1.1.2, hrm.1.2⟩)
        have hstep : selectRoute6Step now dst acc r = acc := by
          unfold selectRoute6Step; simp only [hnomatch, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih k1 found bestLen bestGw (by omega) (by omega)
        rw [routes.lookup6_loop]
        simp only [hlt, ↓reduceIte, hr, hc, Bool.false_eq_true, hk1, bind_ok, uncurry_apply_pair]
        dsimp only at hrec ⊢; rw [hdrop, List.foldl_cons, hstep]; exact hrec
    · have hdrop : (table.val.take limit.val).drop k.val = [] := by
        have : ¬ k.val < limit.val := hlt; rw [List.drop_eq_nil_iff, List.length_take]; omega
      rw [routes.lookup6_loop]; simp only [hlt, ↓reduceIte, hdrop, List.foldl_nil]; cases found <;> rfl

private theorem liveDefault6_eq (now : U64) (dst : U128) (row : routes.Route6) :
    liveDefault6 now.val row = (row.prefix_len = 0#u8 && route6MatchesAt now dst row) := by
  unfold liveDefault6 route6MatchesAt
  by_cases default : row.prefix_len = 0#u8
  · simp [default, RfcFormIpReading.ipMask6, Bool.and_comm]
  · simp [default]

/-- A step of the scan is the step that both families share. -/
theorem selectRoute6Step_eq (now : U64) (dst : U128) :
    selectRoute6Step now dst = longerStep (route6MatchesAt now dst) (·.prefix_len) (·.gateway) := by
  funext best row
  cases best <;> rfl

/-- `routes.lookup6` selects among the routes in the order they are tried: a longer route as the table has it, else
the default route in use. -/
theorem lookup6_eq_selectRoute6 (table : Slice routes.Route6) (len first : Usize) (dst : U128) (now : U64) :
    routes.lookup6 table len first dst now =
      ok (selectRoute6 (triedOrder (·.prefix_len) first.val (table.val.take len.val)) dst now) := by
  have limit : (if len < Slice.len table then ok len else ok (Slice.len table)) ⦃ limit =>
      limit.val ≤ table.length ∧ table.val.take limit.val = table.val.take len.val ⦄ := by
    split <;> simp <;> scalar_tac
  obtain ⟨limit, isLimit, bound, same⟩ := ok_of_spec limit
  obtain ⟨place, isPlace, used⟩ := ok_of_spec (default6_spec table len first now)
  have scan := lookup6_loop_eq_fold table dst now limit bound limit.val 0#usize false 0#u8 0#u128 (by simp) (Nat.zero_le _)
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Bool.false_eq_true, ↓reduceIte, same] at scan
  have longest := foldl_longest (fits := route6MatchesAt now dst) (width := (·.prefix_len)) (router := (·.gateway))
    (table.val.take len.val)
  have order := foldl_triedOrder (fits := route6MatchesAt now dst) (width := (·.prefix_len)) (router := (·.gateway))
    first.val (table.val.take len.val)
  rw [← selectRoute6Step_eq] at longest order
  unfold routes.lookup6 selectRoute6
  simp only [isLimit, bind_ok, scan, order]
  cases found : (table.val.take len.val).foldl (selectRoute6Step now dst) none with
  | none => simp
  | some best =>
    obtain ⟨length, gateway⟩ := best
    by_cases default : length = 0#u8
    · rw [found] at longest
      obtain ⟨row, inside, fit, wide, -⟩ := longest
      have live : liveDefault6 now.val row = true := by simp [liveDefault6_eq now dst, wide, default, fit]
      rcases used with ⟨-, nothing⟩ | used
      · simp [nothing row inside] at live
      · have first := used.find
        obtain ⟨row, at_, -⟩ := used.is_live
        rw [funext (liveDefault6_eq now dst), at_] at first
        obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
        have within : place.val < table.length := by simp at inside; scalar_tac
        obtain ⟨got, read, isGot⟩ := ok_of_spec (Slice.index_usize_spec table place within)
        rw [List.getElem_take] at is
        simp [default, isPlace, read, first, isGot, is]
    · simp [default]

/-- The scan's test of a row is the match of the rules. -/
theorem route6MatchesAt_iff {now : U64} {dst : U128} {r : routes.Route6} :
    route6MatchesAt now dst r = true ↔ routeMatches6 now.val dst.bv ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩ := by
  unfold route6MatchesAt routeMatches6
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨live, width⟩, named⟩, inside⟩
    exact ⟨live, width, fun zero => named (UScalar.eq_of_val_eq (congrArg BitVec.toNat zero)), inside⟩
  · rintro ⟨live, width, named, inside⟩
    exact ⟨⟨⟨live, width⟩, fun zero => named (congrArg UScalar.bv zero)⟩, inside⟩

/-- The route selected from `order` is a longest route of the table that has the same routes. -/
theorem selectRoute6_longest_of_mem {order rows : List routes.Route6} (same : ∀ row, row ∈ order ↔ row ∈ rows)
    (dst : U128) (now : U64) :
    LongestPrefixRoute6
      (rows.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst.bv now.val ((selectRoute6 order dst now).map UScalar.bv) := by
  have longest := foldl_longest (fits := route6MatchesAt now dst) (width := (·.prefix_len)) (router := (·.gateway)) order
  rw [← selectRoute6Step_eq] at longest
  unfold selectRoute6
  generalize List.foldl _ _ _ = best at longest ⊢
  simp only [same] at longest
  cases best with
  | none =>
    intro r member live
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp member
    exact absurd (route6MatchesAt_iff.mpr live) (by simp [longest row inside])
  | some best =>
    obtain ⟨row, inside, fit, wide, gateway, longest⟩ := longest
    refine ⟨_, List.mem_map_of_mem inside, route6MatchesAt_iff.mp fit, congrArg UScalar.bv gateway, fun r other live => ?_⟩
    obtain ⟨row', inside', rfl⟩ := List.mem_map.mp other
    show row'.prefix_len.val ≤ row.prefix_len.val
    rw [wide]
    exact longest row' inside' (route6MatchesAt_iff.mpr live)

end IpLayerTop

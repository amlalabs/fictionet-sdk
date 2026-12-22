module
public import Http1Engine.Effect.Rules.Row
public import Http1Engine.Effect.Rules.Blocks
import all FictionetEngineHttp1.Groups.connection_Rules_process_loop0
@[expose] public section

/-! # Effect lemma for `connection.Rules.process` (and `process_loop0`, `process_loop1`) -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok uadd_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Pure readiness check on the row selected by `connection.Rules.process`. -/
def processRowReady (w : connection.Info) : Bool :=
  (match w.work with | .Waiting => true | _ => false) && !core.option.Option.is_some w.error

/-- Helper stating `process_loop0` / `process_loop1` scans all rows `[offset, pending)`. -/
theorem process_loop0_ok (r : connection.Rules P) (hlim : r.process_limit = none)
    {number : U64} {rt : connection.RequestTraits} :
    ∀ (d : Nat) (allowed : Bool) (offset : Usize), r.pending.val - offset.val = d →
    connection.Rules.process_loop0 r.rows r.start r.pending r.first r.next_number r.errors
      r.unrepeatable r.stop_requests r.stop_processing r.recovery_gate number rt allowed offset =
      ok true →
    allowed = true ∧ ∀ o : Usize, offset.val ≤ o.val → o.val < r.pending.val →
      connection.Rules.blocks r o number rt.safe = ok false := by
  cases r with
  | mk rows start pending first next_number errors unrepeatable process_limit
      stop_requests stop_processing recovery_gate =>
    simp only at hlim
    subst hlim
    intro d
    induction d with
    | zero =>
      intro allowed offset hd h
      dsimp only at hd
      rw [connection.Rules.process_loop0] at h
      have : ¬ offset < pending := by intro c; have := (UScalar.lt_equiv _ _).mp c; omega
      simp only [this, ite_false] at h
      refine ⟨(ok_eq_ok.mp h), fun o h1 h2 => by dsimp only at h2; omega⟩
    | succ d ih =>
      intro allowed offset hd h
      dsimp only at hd
      rw [connection.Rules.process_loop0] at h
      have hlt : offset < pending := (UScalar.lt_equiv _ _).mpr (by omega)
      simp only [hlt, ite_true] at h
      ok_simp h
      obtain ⟨b3, hb3, h⟩ := h
      obtain ⟨o1, ho1, h⟩ := h
      have eo1 := uadd_ok ho1
      have := ih _ o1 (by dsimp only; simp at eo1; omega) h
      obtain ⟨h1, h2⟩ := this
      have h1' : allowed = true ∧ b3 = false := by simpa using h1
      refine ⟨h1'.1, fun o ho1' ho2 => ?_⟩
      by_cases e : o.val = offset.val
      · have : o = offset := UScalar.eq_of_val_eq e
        subst this; rw [hb3, h1'.2]
      · exact h2 o (by simp at eo1; omega) ho2

theorem process_loop1_ok (r : connection.Rules P) {limit : U64} (hlim : r.process_limit = some limit)
    {number : U64} {rt : connection.RequestTraits} :
    ∀ (d : Nat) (allowed : Bool) (offset : Usize), r.pending.val - offset.val = d →
    connection.Rules.process_loop1 r.rows r.start r.pending r.first r.next_number r.errors
      r.unrepeatable limit r.stop_requests r.stop_processing r.recovery_gate number rt allowed offset =
      ok true →
    allowed = true ∧ ∀ o : Usize, offset.val ≤ o.val → o.val < r.pending.val →
      connection.Rules.blocks r o number rt.safe = ok false := by
  cases r with
  | mk rows start pending first next_number errors unrepeatable process_limit
      stop_requests stop_processing recovery_gate =>
    simp only at hlim
    subst hlim
    intro d
    induction d with
    | zero =>
      intro allowed offset hd h
      dsimp only at hd
      rw [connection.Rules.process_loop1] at h
      have : ¬ offset < pending := by intro c; have := (UScalar.lt_equiv _ _).mp c; omega
      simp only [this, ite_false] at h
      refine ⟨(ok_eq_ok.mp h), fun o h1 h2 => by dsimp only at h2; omega⟩
    | succ d ih =>
      intro allowed offset hd h
      dsimp only at hd
      rw [connection.Rules.process_loop1] at h
      have hlt : offset < pending := (UScalar.lt_equiv _ _).mpr (by omega)
      simp only [hlt, ite_true] at h
      ok_simp h
      obtain ⟨b3, hb3, h⟩ := h
      obtain ⟨o1, ho1, h⟩ := h
      have eo1 := uadd_ok ho1
      have := ih _ o1 (by dsimp only; simp at eo1; omega) h
      obtain ⟨h1, h2⟩ := this
      have h1' : allowed = true ∧ b3 = false := by simpa using h1
      refine ⟨h1'.1, fun o ho1' ho2 => ?_⟩
      by_cases e : o.val = offset.val
      · have : o = offset := UScalar.eq_of_val_eq e
        subst this; rw [hb3, h1'.2]
      · exact h2 o (by simp at eo1; omega) ho2

/-- Running the block-check loop for `r` starting from `offset = 0`. -/
def processScan (r : connection.Rules P) (number : U64) (rt : connection.RequestTraits) : Result Bool :=
  match r.process_limit with
  | none =>
    connection.Rules.process_loop0 r.rows r.start r.pending r.first r.next_number r.errors
      r.unrepeatable r.stop_requests r.stop_processing r.recovery_gate number rt true 0#usize
  | some limit =>
    connection.Rules.process_loop1 r.rows r.start r.pending r.first r.next_number r.errors
      r.unrepeatable limit r.stop_requests r.stop_processing r.recovery_gate number rt true 0#usize

/-- Exact run relation of `connection.Rules.process`. -/
inductive ProcessRun (r : connection.Rules P) (n : U64) (okB : Bool) (r' : connection.Rules P) : Prop where
  | stopped (hsp : r.stop_processing = true) (hb : okB = false) (hr : r' = r)
  | overLimit (hsp : r.stop_processing = false) (limit : U64)
      (hlim : r.process_limit = some limit) (hgt : n > limit) (hb : okB = false) (hr : r' = r)
  | missed (hsp : r.stop_processing = false) (hlim : ∀ limit, r.process_limit = some limit → ¬ n > limit)
      (a : Usize) (ha : connection.Rules.row r n = ok a) (hge : a ≥ P)
      (hb : okB = false) (hr : r' = r)
  | notReady (hsp : r.stop_processing = false) (hlim : ∀ limit, r.process_limit = some limit → ¬ n > limit)
      (a : Usize) (ha : connection.Rules.row r n = ok a) (hlt : ¬ a ≥ P)
      (w : connection.Info) (hw : r.rows.val[a.val]? = some w)
      (hnr : processRowReady w = false) (hb : okB = false) (hr : r' = r)
  | blocked (hsp : r.stop_processing = false) (hlim : ∀ limit, r.process_limit = some limit → ¬ n > limit)
      (a : Usize) (ha : connection.Rules.row r n = ok a) (hlt : ¬ a ≥ P)
      (w : connection.Info) (hw : r.rows.val[a.val]? = some w)
      (hrdy : processRowReady w = true) (hscan : processScan r n w.traits = ok false)
      (hb : okB = false) (hr : r' = r)
  | started (hsp : r.stop_processing = false) (hlim : ∀ limit, r.process_limit = some limit → ¬ n > limit)
      (a : Usize) (ha : connection.Rules.row r n = ok a) (hlt : ¬ a ≥ P)
      (w : connection.Info) (hw : r.rows.val[a.val]? = some w)
      (hrdy : processRowReady w = true) (hscan : processScan r n w.traits = ok true)
      (hb : okB = true) (hr : r' = { r with rows := r.rows.set a { w with work := .Running } })

private theorem processRowReady_eq (w : connection.Info) :
    ((!(match w.work with | .Waiting => true | .Running => false | .Finished => false)) ||
      core.option.Option.is_some w.error) = !processRowReady w := by
  unfold processRowReady; cases w.work <;> cases w.error <;> rfl

/-- Two-way effect lemma for `connection.Rules.process`. -/
theorem process_iff (r : connection.Rules P) (n : U64) (okB : Bool) (r' : connection.Rules P) :
    connection.Rules.process r n = ok (okB, r') ↔ ProcessRun r n okB r' := by
  unfold connection.Rules.process
  constructor
  · intro h
    split at h
    · simp only [ok_eq_ok, Prod.mk.injEq] at h
      exact .stopped ‹_› h.1.symm h.2.symm
    · rename_i hsp
      have hsp' : r.stop_processing = false := by simpa using hsp
      cases hlim : r.process_limit with
      | none =>
        rw [hlim] at h; dsimp only at h
        have hlim_ok : ∀ limit, r.process_limit = some limit → ¬ n > limit := fun _ hc => by rw [hlim] at hc; cases hc
        ok_simp h
        obtain ⟨a, ha, h⟩ := h
        split at h
        · simp only [ok_eq_ok, Prod.mk.injEq] at h
          exact .missed hsp' hlim_ok a ha ‹_› h.1.symm h.2.symm
        · rename_i hlt
          ok_simp h
          obtain ⟨w, hw, h⟩ := h
          obtain ⟨b, hb, h⟩ := h
          have hwv := index_ok _ _ _ hw
          have hbeq : b = match w.work with | .Waiting => true | .Running => false | .Finished => false := by
            cases e : w.work <;> rw [e] at hb <;> exact (ok_eq_ok.mp hb).symm
          have hrdy_eq : (decide ¬b = true || core.option.Option.is_some w.error) = !processRowReady w := by
            rw [hbeq]; unfold processRowReady; cases w.work <;> cases w.error <;> rfl
          rw [hrdy_eq] at h
          split at h
          · rename_i hnr
            simp only [ok_eq_ok, Prod.mk.injEq] at h
            exact .notReady hsp' hlim_ok a ha hlt w hwv (by simpa using hnr) h.1.symm h.2.symm
          · rename_i hrdy
            have hrdy' : processRowReady w = true := by simpa using hrdy
            ok_simp h
            obtain ⟨al, hal, h⟩ := h
            split at h
            · rename_i halt; subst halt
              ok_simp h
              obtain ⟨x, h⟩ := h
              obtain ⟨back, hx, h⟩ := h
              obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
              rw [hwv, Option.some.injEq] at hxv; subst hxv
              simp only [Prod.mk.injEq] at h
              exact .started hsp' hlim_ok a ha hlt w hwv hrdy' (by rw [processScan, hlim]; exact hal) h.1.symm
                (by rw [← h.2, ← hlim])
            · rename_i half
              have half' : al = false := by simpa using half
              subst half'
              simp only [ok_eq_ok, Prod.mk.injEq] at h
              exact .blocked hsp' hlim_ok a ha hlt w hwv hrdy' (by rw [processScan, hlim]; exact hal) h.1.symm h.2.symm
      | some limit =>
        rw [hlim] at h; dsimp only at h
        split at h
        · simp only [ok_eq_ok, Prod.mk.injEq] at h
          exact .overLimit hsp' limit hlim ‹_› h.1.symm h.2.symm
        · rename_i hle
          have hlim_ok : ∀ l, r.process_limit = some l → ¬ n > l := fun l hl => by rw [hlim] at hl; cases hl; exact hle
          ok_simp h
          obtain ⟨a, ha, h⟩ := h
          split at h
          · simp only [ok_eq_ok, Prod.mk.injEq] at h
            exact .missed hsp' hlim_ok a ha ‹_› h.1.symm h.2.symm
          · rename_i hlt
            ok_simp h
            obtain ⟨w, hw, h⟩ := h
            obtain ⟨b, hb, h⟩ := h
            have hwv := index_ok _ _ _ hw
            have hbeq : b = match w.work with | .Waiting => true | .Running => false | .Finished => false := by
              cases e : w.work <;> rw [e] at hb <;> exact (ok_eq_ok.mp hb).symm
            have hrdy_eq : (decide ¬b = true || core.option.Option.is_some w.error) = !processRowReady w := by
              rw [hbeq]; unfold processRowReady; cases w.work <;> cases w.error <;> rfl
            rw [hrdy_eq] at h
            split at h
            · rename_i hnr
              simp only [ok_eq_ok, Prod.mk.injEq] at h
              exact .notReady hsp' hlim_ok a ha hlt w hwv (by simpa using hnr) h.1.symm h.2.symm
            · rename_i hrdy
              have hrdy' : processRowReady w = true := by simpa using hrdy
              ok_simp h
              obtain ⟨al, hal, h⟩ := h
              split at h
              · rename_i halt; subst halt
                ok_simp h
                obtain ⟨x, h⟩ := h
                obtain ⟨back, hx, h⟩ := h
                obtain ⟨hxv, rfl⟩ := index_mut_ok _ _ _ _ hx
                rw [hwv, Option.some.injEq] at hxv; subst hxv
                simp only [Prod.mk.injEq] at h
                exact .started hsp' hlim_ok a ha hlt w hwv hrdy' (by rw [processScan, hlim]; exact hal) h.1.symm
                  (by rw [← h.2, ← hlim])
              · rename_i half
                have half' : al = false := by simpa using half
                subst half'
                simp only [ok_eq_ok, Prod.mk.injEq] at h
                exact .blocked hsp' hlim_ok a ha hlt w hwv hrdy' (by rw [processScan, hlim]; exact hal) h.1.symm h.2.symm
  · intro h
    cases h with
    | stopped hsp hb hr => simp only [hsp, ↓reduceIte, hb, hr]
    | overLimit hsp limit hlim hgt hb hr =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte, hlim, hgt, hb, hr]
    | missed hsp hlim a ha hge hb hr =>
      cases hl : r.process_limit with
      | none =>
        simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ha]; simp only [bind_ok, hge, ↓reduceIte, hb, hr]
      | some limit =>
        simp only [hsp, Bool.false_eq_true, ↓reduceIte, hlim limit hl]; rw [ha]; simp only [bind_ok, hge, ↓reduceIte, hb, hr]
    | notReady hsp hlim a ha hlt w hw hnr hb hr =>
      cases hl : r.process_limit with
      | none =>
        simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ha]; simp only [bind_ok, hlt, ↓reduceIte]
        rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hw]; simp only [bind_ok]
        unfold processRowReady at hnr
        cases hw' : w.work <;> cases he' : w.error <;> simp [hw', he'] at hnr <;> simp [hb, hr]
      | some limit =>
        simp only [hsp, Bool.false_eq_true, ↓reduceIte, hlim limit hl]; rw [ha]; simp only [bind_ok, hlt, ↓reduceIte]
        rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hw]; simp only [bind_ok]
        unfold processRowReady at hnr
        cases hw' : w.work <;> cases he' : w.error <;> simp [hw', he'] at hnr <;> simp [hb, hr]
    | blocked hsp hlim a ha hlt w hw hrdy hscan hb hr =>
      unfold processRowReady at hrdy
      cases hw' : w.work <;> cases he' : w.error <;> simp [hw', he'] at hrdy
      cases hl : r.process_limit with
      | none =>
        simp only [processScan, hl, hsp] at hscan
        simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ha]; simp only [bind_ok, hlt, ↓reduceIte]
        rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hw]
        simp only [bind_ok, hw', he', core.option.Option.is_some, Option.isSome_none,
          not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hscan]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hb, hr]
      | some limit =>
        simp only [processScan, hl, hsp] at hscan
        simp only [hsp, Bool.false_eq_true, ↓reduceIte, hlim limit hl]; rw [ha]; simp only [bind_ok, hlt, ↓reduceIte]
        rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hw]
        simp only [bind_ok, hw', he', core.option.Option.is_some, Option.isSome_none,
          not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hscan]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hb, hr]
    | started hsp hlim a ha hlt w hw hrdy hscan hb hr =>
      unfold processRowReady at hrdy
      cases hw' : w.work <;> cases he' : w.error <;> simp [hw', he'] at hrdy
      cases hl : r.process_limit with
      | none =>
        simp only [processScan, hl, hsp] at hscan
        simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ha]; simp only [bind_ok, hlt, ↓reduceIte]
        rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hw]
        simp only [bind_ok, hw', he', core.option.Option.is_some, Option.isSome_none,
          not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hscan]; simp only [bind_ok, ↓reduceIte]
        rw [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hw]
        simp only [bind_ok, uncurry_apply_pair, hb, hr, hsp, hl]
      | some limit =>
        simp only [processScan, hl, hsp] at hscan
        simp only [hsp, Bool.false_eq_true, ↓reduceIte, hlim limit hl]; rw [ha]; simp only [bind_ok, hlt, ↓reduceIte]
        rw [Http1EngineLengthBody.array_index_usize_of_getElem? _ _ _ hw]
        simp only [bind_ok, hw', he', core.option.Option.is_some, Option.isSome_none,
          not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hscan]; simp only [bind_ok, ↓reduceIte]
        rw [Http1EngineLengthBody.array_index_mut_usize_of_getElem? _ _ _ hw]
        simp only [bind_ok, uncurry_apply_pair, hb, hr, hsp, hl]

/-- Postcondition when `connection.Rules.process` admits a request. -/
structure ProcessPost (r r' : connection.Rules P) (n : U64)
    (info : connection.Info) (rows' : Array connection.Info P) : Prop where
  was_open : r.stop_processing = false
  in_range : offOf r n < r.pending.val
  row : rowAt r (offOf r n) = some info
  waiting : info.work = connection.Work.Waiting
  no_error : info.error = none
  safe_concurrent : ∀ o < r.pending.val, ∀ inf, rowAt r o = some inf →
    inf.work = connection.Work.Running → inf.traits.safe = true ∧ info.traits.safe = true
  state : r' = { r with rows := rows' }
  rows_eq : ∀ k < P.val, rowAt r' k = if k = offOf r n then
    some { info with work := connection.Work.Running } else rowAt r k

theorem process_ok (r : connection.Rules P) (n : U64) (p : Bool × connection.Rules P)
    (hs : r.start.val < P.val) (hp : r.pending.val ≤ P.val)
    (h : connection.Rules.process r n = ok p) :
    (p.1 = false ∧ p.2 = r) ∨
      (p.1 = true ∧ ∃ info rows', ProcessPost r p.2 n info rows') := by
  cases (process_iff r n p.1 p.2).mp h with
  | stopped _ hb hr | overLimit _ _ _ _ hb hr | missed _ _ _ _ _ hb hr
  | notReady _ _ _ _ _ _ _ _ hb hr | blocked _ _ _ _ _ _ _ _ _ hb hr =>
    exact Or.inl ⟨hb, hr⟩
  | started hsp _ a ha hlt w hw hrdy hscan hb hr =>
    have hlt' : a.val < P.val := by have := (UScalar.le_equiv _ _).not.mp hlt; omega
    obtain ⟨hoff, hav⟩ := row_found r n a hs hp ha hlt'
    have hrow : rowAt r (offOf r n) = some w := by rw [rowAt_off r a _ hav]; exact hw
    have hwait : w.work = .Waiting := by
      unfold processRowReady at hrdy; cases e : w.work <;> simp [e] at hrdy; rfl
    have herr : w.error = none := by
      unfold processRowReady at hrdy
      cases e : w.error <;> simp [e, core.option.Option.is_some] at hrdy; rfl
    have hblk : ∀ o : Usize, 0 ≤ o.val → o.val < r.pending.val →
        connection.Rules.blocks r o n w.traits.safe = ok false := by
      cases hl : r.process_limit with
      | none =>
        simp only [processScan, hl] at hscan
        exact (process_loop0_ok r hl _ _ _ rfl hscan).2
      | some limit =>
        simp only [processScan, hl] at hscan
        exact (process_loop1_ok r hl _ _ _ rfl hscan).2
    refine Or.inr ⟨hb, w, _, {
      was_open := hsp, in_range := hoff, row := hrow, waiting := hwait, no_error := herr
      safe_concurrent := fun o ho inf hinf hrun => by
        have hob : o < 2 ^ UScalarTy.Usize.numBits := by have := r.pending.hBounds; omega
        have hb' := hblk (Usize.ofNatCore o hob) (by simp) (by simp; omega)
        refine blocks_ok _ _ _ _ hs (by simp; omega) hb' inf ?_ hrun
        simpa [UScalar.ofNatCore_val_eq] using hinf
      state := hr
      rows_eq := fun k hk => by rw [hr]; exact rowAt_set_rows r a _ _ hs hav (by omega) k hk
    }⟩

end Http1EngineRules

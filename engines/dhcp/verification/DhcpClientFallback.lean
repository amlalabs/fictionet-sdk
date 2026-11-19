import DhcpClientView

/-! # The fallback parameters a client builds

`host_fallback_spec`: the translated `host_fallback` builds the spec's
`ClientConfig.fallback` (RFC 2131 section 3.5 and Appendix A): the
explicit defaults, then each Host Requirements default of the host
context (`DhcpHostDefaults.clientDefault`, by code) whose code no explicit
default has.

`configuration_codes_spec`: the translated `configuration_codes` is the
spec's `configurationCode` on every parameter (RFC 2132 sections 3 to
9). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- The row of the first parameter with code `code`, as a list
position: the count when none has it. -/
def rowOf (l : List Parameter) (code : U8) : Nat := l.findIdx fun q => q.code == code

/-- The loop of `fallback_row` from row `i`, nothing found yet, finds the
first row from `i` on with the code. -/
theorem fallback_row_loop_spec (fb : Slice Parameter) (code : U8) :
    ∀ (k : Nat) (i : Usize), fb.val.length - i.val ≤ k → i.val ≤ fb.val.length →
      ∃ r, fallback_row_loop fb code (Slice.len fb) (Slice.len fb) i = ok r ∧
        r.val = i.val + (fb.val.drop i.val).findIdx (fun q => q.code == code) := by
  have hlen : (Slice.len fb).val = fb.val.length := by simp
  intro k
  induction k with
  | zero =>
    intro i hk hle
    have hge : ¬ i < Slice.len fb := by rw [UScalar.lt_equiv, hlen]; omega
    refine ⟨Slice.len fb, by rw [fallback_row_loop]; simp only [hge, ↓reduceIte], ?_⟩
    have : fb.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [this, hlen]; simp; omega
  | succ k ih =>
    intro i hk hle
    have hp := fb.property
    by_cases hi : i.val < fb.val.length
    · have hlt : i < Slice.len fb := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec fb i hi)
      have hdrop : fb.val.drop i.val = x :: fb.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hxv]
      by_cases hc : x.code = code
      · refine ⟨i, ?_, ?_⟩
        · rw [fallback_row_loop]
          simp only [hlt, ↓reduceIte, hx, bind_ok, hc]
          rw [fallback_row_loop]
          simp
        · rw [hdrop, List.findIdx_cons]; simp [hc]
      · obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
        obtain ⟨r, hr, hrv⟩ := ih i2 (by omega) (by omega)
        refine ⟨r, ?_, ?_⟩
        · rw [fallback_row_loop]
          simp only [hlt, ↓reduceIte, hx, bind_ok, hc, hi2]
          exact hr
        · rw [hrv, hdrop, List.findIdx_cons, hi2']; simp [hc]; omega
    · have hge : ¬ i < Slice.len fb := by rw [UScalar.lt_equiv, hlen]; omega
      refine ⟨Slice.len fb, by rw [fallback_row_loop]; simp only [hge, ↓reduceIte], ?_⟩
      have : fb.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [this, hlen]; simp; omega

theorem fallback_row_spec (fb : Slice Parameter) (code : U8) :
    ∃ r, fallback_row fb code = ok r ∧ r.val = rowOf fb.val code := by
  obtain ⟨r, hr, hrv⟩ := fallback_row_loop_spec fb code fb.val.length 0#usize (by simp) (by simp)
  exact ⟨r, by unfold fallback_row; exact hr, by simpa [rowOf] using hrv⟩

theorem w8_lit (x : U8) (n : UInt8) : w8 x = n ↔ x = DhcpRead.toW n := DhcpRead.ofW_eq x n

/-- The spec's test of a code on a parameter is the Rust's. -/
theorem code_w8 (q : Parameter) (n : UInt8) :
    ((parameter q).code == n) = (q.code == DhcpRead.toW n) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, parameter]
  exact w8_lit q.code n

/-- `w8` is injective. -/
theorem w8_inj {x y : U8} (h : w8 x = w8 y) : x = y := by
  have := (w8_lit x (w8 y)).mp h
  rw [this]
  exact (DhcpRead.toW_ofW y)

/-! ## The Host Requirements catalog -/

/-- The codes the catalog can give a value, in increasing order. -/
def catalogCodes : List Nat := [19, 20, 30, 31, 32, 36, 38, 39]

/-- The catalog's default for `n` as a parameter (`defaultParameter`). -/
def hostRow (ctx : DhcpHostDefaults.Context) (n : Nat) : Option DhcpEngineSpec.Parameter :=
  (DhcpHostDefaults.clientDefault ctx n).map (DhcpEngineSpec.defaultParameter (UInt8.ofNat n))

/-- A filter that keeps every element `f` maps to a value leaves
`filterMap f` unchanged. -/
theorem filterMap_filter_of {α β : Type} (f : α → Option β) (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false → f x = none) : l.filterMap f = (l.filter p).filterMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x with
    | true =>
      cases hf : f x <;> simp [hp, hf, ih']
    | false =>
      have hf := h x List.mem_cons_self hp
      simp [hp, hf, ih']

/-- Codes outside the catalog have no default. -/
theorem clientDefault_off (ctx : DhcpHostDefaults.Context) (n : Nat) (hn : n ∉ catalogCodes) :
    DhcpHostDefaults.clientDefault ctx n = none := by
  simp only [catalogCodes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hn
  unfold DhcpHostDefaults.clientDefault DhcpHostDefaults.hostRequirement
  split
  all_goals try (exfalso; omega)
  split
  all_goals first | (exfalso; omega) | rfl

theorem range_catalog :
    (List.range 256).filter (fun n => decide (n ∈ catalogCodes)) = catalogCodes := by
  decide +kernel

/-- Only the catalog's codes have a default. -/
theorem catalog_eq (ctx : DhcpHostDefaults.Context) :
    DhcpEngineSpec.catalogParameters (DhcpHostDefaults.clientDefault ctx) =
      catalogCodes.filterMap (hostRow ctx) := by
  unfold DhcpEngineSpec.catalogParameters
  rw [filterMap_filter_of _ (fun n => decide (n ∈ catalogCodes)), range_catalog]
  · rfl
  · intro x _ hx
    simp only [decide_eq_false_iff_not] at hx
    simp [clientDefault_off ctx x hx]

/-- The Rust catalog's codes. -/
def catalogU8 : List U8 := [19#u8, 20#u8, 30#u8, 31#u8, 32#u8, 36#u8, 38#u8, 39#u8]

theorem catalog_val : CATALOG.val = catalogU8 := by
  unfold CATALOG
  rfl

/-- `client_default` is the catalog's default, for each catalog code. -/
theorem client_default_spec {h : HostContext} {ctx : DhcpHostDefaults.Context}
    (hh : HostCorresponds h ctx) (i : Nat) (hi : i < 8) :
    ∃ v, client_default h (catalogU8[i]'(by simp [catalogU8]; omega)) = ok v ∧
      v.map (fun x => parameter ⟨catalogU8[i]'(by simp [catalogU8]; omega), x⟩) =
        hostRow ctx (catalogCodes[i]'(by simp [catalogCodes]; omega)) := by
  obtain ⟨e1, t1, r1, m1, k1⟩ := h
  have he := hh.ethernet
  have ht := hh.tcpKeepalive
  have hr := hh.routerDiscovery
  have hm := hh.multicast
  have hk := hh.keepalive
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases e1 <;> cases t1 <;> cases r1 <;> cases m1 <;>
    refine ⟨_, rfl, ?_⟩ <;>
    simp [catalogU8, catalogCodes, hostRow, DhcpHostDefaults.clientDefault,
      DhcpHostDefaults.hostRequirement, he, ht, hr, hm, hk, parameter, value,
      DhcpEngineSpec.defaultParameter, w32] <;> rfl

/-- The parameters a list of codes gives under a test of explicit codes. -/
def keep (D : List DhcpEngineSpec.Parameter) (p : DhcpEngineSpec.Parameter) : Bool :=
  !(D.any fun q => q.code == p.code)

/-- The first row with `code` in `D ++ P` is past `D` exactly when no
row of `D` has it. -/
theorem rowOf_append_ge (D P : List Parameter) (code : U8) :
    D.length ≤ rowOf (D ++ P) code ↔ (D.any fun q => q.code == code) = false := by
  induction D with
  | nil => simp
  | cons x xs ih =>
    unfold rowOf at ih ⊢
    rw [List.cons_append, List.findIdx_cons]
    by_cases hc : (x.code == code) = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.any_cons,
        Bool.false_or]
      rw [← ih]
      omega

/-- The explicit-code test on the Rust rows is `keep` on their views. -/
theorem keep_row (D : List Parameter) (code : U8) (x : Value) :
    keep (D.map parameter) (parameter ⟨code, x⟩) = !(D.any fun q => q.code == code) := by
  have hw : ∀ a b : U8, (w8 a == w8 b) = (a == b) := by
    intro a b
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    exact ⟨w8_inj, fun h => by rw [h]⟩
  simp [keep, List.any_map, Function.comp_def, parameter, hw]

theorem filterMap_take_succ {α β : Type} (f : α → Option β) (l : List α) (i : Nat)
    (h : i < l.length) :
    (l.take (i + 1)).filterMap f = (l.take i).filterMap f ++ (f l[i]).toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.filterMap_append]
  cases hf : f l[i] <;> simp [hf]

/-- The loop of `host_fallback` from catalog row `i`: the rows so far are
the explicit defaults `D`, then the catalog's defaults for the first `i`
codes that `D` lacks. It ends with the defaults for every code. -/
theorem host_fallback_loop_spec {h : HostContext} {ctx : DhcpHostDefaults.Context}
    (hh : HostCorresponds h ctx) (D : List Parameter) (explicit : Usize)
    (hex : explicit.val = D.length) (hD : D.length + 8 ≤ Usize.max) :
    ∀ (k : Nat) (fb : alloc.vec.Vec Parameter) (i : Usize), 8 - i.val ≤ k → i.val ≤ 8 →
      fb.val.map parameter = D.map parameter ++
        ((catalogCodes.take i.val).filterMap (hostRow ctx)).filter (keep (D.map parameter)) →
      fb.val.take D.length = D → fb.val.length ≤ D.length + i.val →
      ∃ v, host_fallback_loop h fb explicit i = ok v ∧
        v.val.map parameter = D.map parameter ++
          (catalogCodes.filterMap (hostRow ctx)).filter (keep (D.map parameter)) := by
  have hcl : (Slice.len (Array.to_slice CATALOG)).val = 8 := by simp
  intro k
  induction k with
  | zero =>
    intro fb i hk hi hfb htake hlen
    have hi8 : i.val = 8 := by omega
    refine ⟨fb, ?_, ?_⟩
    · rw [host_fallback_loop]
      have : ¬ i < Slice.len (Array.to_slice CATALOG) := by
        rw [UScalar.lt_equiv, hcl]; omega
      simp [lift, hi8]
    · rw [hfb, hi8]; rfl
  | succ k ih =>
    intro fb i hk hi hfb htake hlen
    by_cases hi8 : i.val < 8
    · have hlt : i < Slice.len (Array.to_slice CATALOG) := by rw [UScalar.lt_equiv, hcl]; exact hi8
      obtain ⟨code, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec CATALOG i (by simpa using hi8))
      have hcode : code = catalogU8[i.val]'(by simp [catalogU8]; omega) := by
        rw [hcv]; simp [catalog_val]
      obtain ⟨r, hr, hrv0⟩ := fallback_row_spec (alloc.vec.Vec.deref fb) code
      have hrv : r.val = rowOf fb.val code := by simpa [alloc.vec.Vec.deref] using hrv0
      have hsplit : fb.val = D ++ fb.val.drop D.length := by
        conv_lhs => rw [← List.take_append_drop D.length fb.val]
        rw [htake]
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by clear ih hfb htake hlen hsplit hrv0; scalar_tac))
      have hi3' : i3.val = i.val + 1 := by rw [hi3v]; rfl
      have hstep := filterMap_take_succ (hostRow ctx) catalogCodes i.val
        (by simp [catalogCodes]; omega)
      by_cases hge : r ≥ explicit
      · have hge' : explicit.val ≤ r.val := (UScalar.le_equiv _ _).mp hge
        have hnone : (D.any fun q => q.code == code) = false := by
          rw [← rowOf_append_ge D (fb.val.drop D.length) code, ← hsplit, ← hex]
          have := (UScalar.le_equiv _ _).mp hge
          rw [← hrv]; exact this
        obtain ⟨v, hv, hvv⟩ := client_default_spec hh i.val hi8
        rw [← hcode] at hv hvv
        have hkeep : ∀ x, keep (D.map parameter) (parameter ⟨code, x⟩) = true := by
          intro x; rw [keep_row, hnone]; rfl
        cases v with
        | none =>
          obtain ⟨w, hw, hwv⟩ := ih fb i3 (by omega) (by omega) (by
            rw [hfb, hi3', hstep, ← hvv]; simp) htake (by omega)
          refine ⟨w, ?_, hwv⟩
          rw [host_fallback_loop]
          simp [lift, hi8, hc, hr, hv, hi3, hw]
        | some x =>
          have hDle : D.length ≤ fb.val.length := by
            have := congrArg List.length htake; simp at this; omega
          have hpl : fb.val.length < Usize.max := by omega
          obtain ⟨fb1, hp, hpv⟩ := ok_of_spec (alloc.vec.Vec.push_spec fb ⟨code, x⟩ hpl)
          obtain ⟨w, hw, hwv⟩ := ih fb1 i3 (by omega) (by omega) (by
            rw [hpv, hi3', hstep, ← hvv, List.map_append, hfb]
            simp [hkeep]) (by
            rw [hpv, List.take_append_of_le_length (by omega), htake]) (by
            rw [hpv]; simp; omega)
          refine ⟨w, ?_, hwv⟩
          rw [host_fallback_loop]
          simp [lift, hi8, hc, hr, hge', hv, hi3, hp, hw]
      · have hge' : ¬ explicit.val ≤ r.val := fun e => hge ((UScalar.le_equiv _ _).mpr e)
        have hsome : (D.any fun q => q.code == code) = true := by
          cases hb : (D.any fun q => q.code == code) with
          | true => rfl
          | false =>
            exfalso; apply hge
            have := (rowOf_append_ge D (fb.val.drop D.length) code).mpr hb
            rw [← hsplit] at this
            exact (UScalar.le_equiv _ _).mpr (by rw [hex, hrv]; exact this)
        obtain ⟨v, -, hvv⟩ := client_default_spec hh i.val hi8
        rw [← hcode] at hvv
        obtain ⟨w, hw, hwv⟩ := ih fb i3 (by omega) (by omega) (by
          rw [hfb, hi3', hstep, ← hvv]
          cases v <;> simp [keep_row, hsome]) htake (by omega)
        refine ⟨w, ?_, hwv⟩
        rw [host_fallback_loop]
        simp [lift, hi8, hc, hr, hge', hi3, hw]
    · have hi8' : i.val = 8 := by omega
      refine ⟨fb, ?_, ?_⟩
      · rw [host_fallback_loop]
        have : ¬ i < Slice.len (Array.to_slice CATALOG) := by
          rw [UScalar.lt_equiv, hcl]; omega
        simp [lift, hi8']
      · rw [hfb, hi8']; rfl

/-- `host_fallback` builds `ClientConfig.fallback` of every spec
configuration whose explicit defaults and host context are the Rust's. -/
theorem host_fallback_spec {h : HostContext} {c : DhcpEngineSpec.ClientConfig}
    (hh : HostCorresponds h c.hostContext) (defaults : alloc.vec.Vec Parameter)
    (hd : c.defaults = defaults.val.map parameter)
    (hD : defaults.val.length + 8 ≤ Usize.max) :
    ∃ v, host_fallback defaults h = ok v ∧ c.fallback = v.val.map parameter := by
  obtain ⟨v, hv, hvv⟩ := host_fallback_loop_spec hh defaults.val (alloc.vec.Vec.len defaults)
    (by simp) hD 8 defaults 0#usize (by simp) (by simp) (by simp) (by simp) (by simp)
  refine ⟨v, ?_, ?_⟩
  · unfold host_fallback
    simpa using hv
  · rw [hvv, DhcpEngineSpec.ClientConfig.fallback, catalog_eq, hd]
    rfl

/-! ## Configuration codes -/

/-- `configurationCode` on numbers: not 0, 255 or 50 to 61. -/
theorem configurationCode_nat : ∀ n, n < 256 →
    DhcpEngineSpec.configurationCode (UInt8.ofNat n) =
      (decide (n ≠ 0) && decide (n ≠ 255) && !(decide (50 ≤ n) && decide (n ≤ 61))) := by
  decide +kernel

theorem configuration_code_spec (code : U8) :
    values.configuration_code code = ok (DhcpEngineSpec.configurationCode (w8 code)) := by
  have hv : (w8 code).toNat = code.val := rfl
  have hb : code.val < 256 := by scalar_tac
  rw [← @UInt8.ofNat_toNat (w8 code), hv, configurationCode_nat _ hb]
  unfold values.configuration_code
  by_cases h0 : code = 0#u8
  · subst h0; rfl
  · have h0' : code.val ≠ 0 := fun h => h0 (by scalar_tac)
    by_cases h1 : code = 255#u8
    · subst h1; rfl
    · have h1' : code.val ≠ 255 := fun h => h1 (by scalar_tac)
      simp only [h0, h1, ↓reduceIte]
      by_cases h2 : code < 50#u8
      · have h2' : code.val < 50 := (UScalar.lt_equiv _ _).mp h2
        simp only [h2, ↓reduceIte]
        congr 1
        simp [h0', h1']
        omega
      · have h2' : ¬ code.val < 50 := fun h => h2 ((UScalar.lt_equiv _ _).mpr h)
        simp only [h2, ↓reduceIte]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [gt_iff_lt, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq]
        rw [UScalar.lt_equiv]
        simp
        omega

/-- The loop of `configuration_codes` from row `i`. -/
theorem configuration_codes_loop_spec (ps : Slice Parameter) :
    ∀ (k : Nat) (all : Bool) (i : Usize), ps.val.length - i.val ≤ k → i.val ≤ ps.val.length →
      configuration_codes_loop ps all i =
        ok (all && (ps.val.drop i.val).all fun p => DhcpEngineSpec.configurationCode (w8 p.code)) := by
  have hlen : (Slice.len ps).val = ps.val.length := by simp
  intro k
  induction k with
  | zero =>
    intro all i hk hle
    have hge : ¬ i < Slice.len ps := by rw [UScalar.lt_equiv, hlen]; omega
    rw [configuration_codes_loop]
    simp only [hge, ↓reduceIte]
    have : ps.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this]
  | succ k ih =>
    intro all i hk hle
    by_cases hi : i.val < ps.val.length
    · have hlt : i < Slice.len ps := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ps i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : ps.val.drop i.val = x :: ps.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hxv]
      rw [configuration_codes_loop]
      simp only [hlt, ↓reduceIte, hx, bind_ok, configuration_code_spec, hi2]
      rw [ih _ i2 (by omega) (by omega), hdrop, hi2', List.all_cons, Bool.and_assoc]
    · have hge : ¬ i < Slice.len ps := by rw [UScalar.lt_equiv, hlen]; omega
      rw [configuration_codes_loop]
      simp only [hge, ↓reduceIte]
      have : ps.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this]

/-- `configuration_codes`: every parameter has a configuration code. -/
theorem configuration_codes_spec (ps : Slice Parameter) :
    configuration_codes ps =
      ok (decide (∀ p ∈ ps.val.map parameter, DhcpEngineSpec.configurationCode p.code = true)) := by
  unfold configuration_codes
  rw [configuration_codes_loop_spec ps ps.val.length true 0#usize (by simp) (by simp)]
  congr 1
  simp [parameter, List.all_eq]

end DhcpClient

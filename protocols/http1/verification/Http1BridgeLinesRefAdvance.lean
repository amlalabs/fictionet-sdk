import Http1BridgeLinesRefLoop

/-! # The lines of a section: one move of the loop

`advance` of `Http1BridgeLinesModel` in each phase, against the reference:
the scan goes on with the invariant, settles the section as the reference
does, or stops at an LF with no CR before it. Imports no translation. -/

namespace Http1BridgeLinesModel

open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts
open Http1Bridge (fieldByte)

set_option autoImplicit false

/-- What one move of the loop gives. -/
def Moved (B : LB) (w : Bytes) (s : MS) (r : Out × MS) : Prop :=
  (r.1 = .more ∧ Inv B w r.2 ∧ s.pos ≤ r.2.pos ∧ muM w r.2 < muM w s) ∨
    (Final B w r ∧ r.1 ≠ .bareLF ∧ s.pos ≤ r.2.pos ∧ r.2.pos ≤ w.length) ∨
    (r.1 = .bareLF ∧ BareAt B w r.2 ∧ s.pos ≤ r.2.pos)

theorem moved_close (B : LB) (w : Bytes) (L : Nat) (s s0 : MS) (lf : Nat) (ls : List Bytes)
    (l : Bytes) (h : CloseCtx B w L s0 lf ls l) (hp : s.pos ≤ s0.pos) (hp2 : s0.pos ≤ w.length)
    (hlf : s.pos ≤ lf) (hv : Inv0 B w s0)
    (hbv : s0.phase = .bare → (w.take s0.pos).getLast? = some bCR → s0.line + s0.firstCr + 1 < s0.pos)
    (hlen : length s0 = if s0.bare = true then s0.firstCr else lf - 1 - s0.line) :
    Moved B w s (close B w L s0 lf) := by
  have hlfw := h.hlfw
  rcases close_ref B w L s0 lf ls l h hv hbv hlen with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨h1, h2, by omega, ?_⟩
    unfold muM
    rw [h3, h4]
    simp
    split <;> omega
  · right; left
    exact ⟨h1, h2, by rcases h3 with h | h <;> omega, by rcases h3 with h | h <;> omega⟩

theorem octet_range0 (w : Bytes) (a e : Nat) (hae : a < e) :
    octet (range w a e) 0 = octet w a := by
  unfold octet
  rw [range_getElem? w a e 0 (by omega), Nat.add_zero]

theorem toNat_lt (x : Http1Spec.Byte) : x.toNat < 256 := x.toNat_lt

/-- A CR's phase: the window reaches past the field section's limit only at a
CR that can still end the section. -/
theorem started_lt_e0 (B : LB) (w : Bytes) (s : MS) (hs : s.started = true)
    (hl : s.line + 1 < s.pos) (hlt : s.pos < window B w s) :
    s.pos + 1 ≤ s.sect + B.maxSection + 1 := by
  rw [window_eq, e0_limit B s (Or.inl hs)] at hlt
  split at hlt
  · rename_i hc
    obtain ⟨_, _, hme⟩ := hc
    unfold mayEnd at hme
    rw [hs] at hme
    cases hce : B.countsEnd <;> simp [hce] at hme
    omega
  · omega

/-- `advance` in the phase after a CR. -/
theorem adv_cr (B : LB) (hB : Shape B) (w : Bytes) (L : Nat) (hL : B.maxSection < 3 * L) (s : MS)
    (hinv : Inv B w s) (hlt : s.pos < window B w s) (hp : s.phase = .cr) :
    Moved B w s (advance B w L s (window B w s)) := by
  have hwl := window_le B w s
  have hposw : s.pos < w.length := by omega
  obtain ⟨x, hx, hox⟩ := octet_eq_of w s.pos hposw
  have hopen := open_of_lt_window B w s hinv.1 hlt
  have hinv0 := hinv.1
  obtain ⟨_, habs, _, _, _, _, _⟩ := hinv0
  rw [abs_iff] at habs
  obtain ⟨ls, t, hsplit, hpp, hl, hph0, hlso, hwo⟩ := habs
  have hph1 := hph0
  unfold PhaseOk at hph1
  rw [hp] at hph1
  obtain ⟨hlast, hfc, hdi, hba⟩ := hph1
  have hcrt : bCR ∈ t := List.mem_of_getLast? hlast
  unfold advance
  simp only [hp]
  rw [octet_range0 w _ _ hlt, hox]
  by_cases h10 : x.toNat = 10
  · rw [ite_t h10]
    have hxlf := (toNat_10 x).mp h10
    subst hxlf
    obtain ⟨ls', l, hctx⟩ := closeCtx_of B hB w L hL s s hinv.1 hp hopen hx
      (fun hs hl' => started_lt_e0 B w s hs hl' hlt) rfl rfl rfl (fun _ => rfl) (fun _ h => h)
      rfl rfl rfl rfl rfl rfl rfl
    refine moved_close B w L s s s.pos ls' l hctx le_rfl (by omega) le_rfl hinv.1
      (fun hb => by rw [hp] at hb; cases hb) ?_
    unfold length
    rw [hp]
    simp only
    split
    · rfl
    · rename_i hnb
      have hnb' : t.dropLast.contains bCR = false := by rw [← hba]; simpa using hnb
      obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.mp hlast
      have hsplit2 : t = t.dropLast ++ [bCR] := by rw [hu]; simp
      have hcr' : bCR ∉ t.dropLast := by simpa using hnb'
      have hfc' : s.firstCr = t.dropLast.length := by
        rw [hfc]; conv => lhs; rw [hsplit2]
        rw [beforeCr_cr _ hcr']
      have htl : (w.take s.pos).length = s.pos := by simp; omega
      rw [htl] at hl
      have h1 : t.dropLast.length = t.length - 1 := List.length_dropLast
      have h2 : 1 ≤ t.length := by rw [hu]; simp
      have h3 : t.length ≤ s.pos := by
        have := split_length _ _ _ hsplit; rw [htl] at this; omega
      rw [hfc', h1]
      omega
  · rw [ite_f h10]
    by_cases h13 : x.toNat = 13
    · rw [ite_t h13]
      have hxcr := (toNat_13 x).mp h13
      subst hxcr
      left
      refine ⟨rfl, ⟨?_, fun h => by simp at h⟩, by simp, ?_⟩
      · refine inv0_other B w s _ bCR hinv.1 hopen hx (by decide) rfl rfl (fun _ h => h) rfl rfl rfl
          rfl rfl rfl rfl ?_ ?_
        · unfold startLength; simp [hp]; omega
        · intro ls' t' hs' hp'
          rw [hsplit] at hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          obtain ⟨-, rfl⟩ := hs'
          unfold PhaseOk
          simp only
          refine ⟨by simp, ?_, ?_, ?_⟩
          · rw [beforeCr_append _ _ hcrt]; exact hfc
          · rw [beforeCr_append _ _ hcrt]; exact hdi
          · simp only [List.dropLast_concat]; simpa using hcrt
      · unfold muM; simp [hp]; omega
    · rw [ite_f h13]
      have h256 : x.toNat ≠ 256 := by have := toNat_lt x; omega
      rw [ite_t h256]
      have hxcr : x ≠ bCR := fun h => h13 ((toNat_13 x).mpr h)
      have hxlf : x ≠ bLF := fun h => h10 ((toNat_10 x).mpr h)
      left
      have hlen := split_length _ _ _ hsplit
      have htl : (w.take s.pos).length = s.pos := by simp; omega
      refine ⟨rfl, ⟨?_, fun _ hlc => ⟨fun h1 h2 => ?_, x, hx, hxlf, hxcr⟩⟩, le_rfl, ?_⟩
      · refine inv0_same B w s _ hinv.1 rfl rfl (fun _ h => h) rfl rfl rfl rfl rfl rfl rfl ?_ ?_
        · intro h1 h2
          obtain ⟨_, w2, _⟩ := hwo (by rw [← hlso.2.1]; exact h1) h2
          unfold startLength at w2 ⊢
          simp [hp] at w2 ⊢
          omega
        · intro ls' t' hs' _
          rw [hsplit] at hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          obtain ⟨-, rfl⟩ := hs'
          exact ⟨rfl, hcrt, hfc, hdi⟩
      · obtain ⟨_, w2, _⟩ := hwo (by rw [← hlso.2.1]; exact h1) h2
        unfold startLength at w2
        simp [hp] at w2
        show s.wordsAt < s.pos
        rw [htl] at hl
        have : t.length ≥ 1 := List.length_pos_iff.mpr (List.ne_nil_of_mem hcrt)
        omega
      · unfold muM; simp [hp]

/-- A CR after octets of the plain or control phase. -/
theorem inv0_cr_step (B : LB) (w : Bytes) (s : MS) (hinv : Inv0 B w s)
    (hph : s.phase = .plain ∨ s.phase = .control) (hopen : Open B (w.take s.pos) s)
    (hx : w[s.pos]? = some bCR) :
    Inv0 B w { s with pos := s.pos + 1, phase := .cr, firstCr := s.pos - s.line } := by
  have hncr : s.phase ≠ .cr := by rcases hph with h | h <;> rw [h] <;> decide
  have hinv' := hinv
  obtain ⟨hle, habs, _, _, _, _, _⟩ := hinv'
  rw [abs_iff] at habs
  obtain ⟨ls, t, hsplit, hp, hl, hph0, hlso, _⟩ := habs
  obtain ⟨hnocr, hbare⟩ := noCr_of_phase t s hph hph0
  refine inv0_other B w s _ bCR hinv hopen hx (by decide) rfl rfl (fun _ h => h) rfl rfl rfl
    rfl rfl rfl rfl ?_ ?_
  · unfold startLength; simp [hncr]; omega
  · intro ls' t' hs' hp'
    rw [hsplit] at hs'
    simp only [Option.some.injEq, Prod.mk.injEq] at hs'
    obtain ⟨-, rfl⟩ := hs'
    have hlen := split_length _ _ _ hsplit
    have htl : (w.take s.pos).length = s.pos := by simp; omega
    unfold PhaseOk at hp' ⊢
    simp only
    refine ⟨by simp, ?_, ?_, ?_⟩
    · rw [beforeCr_cr _ hnocr]; rw [htl] at hl; omega
    · rw [beforeCr_cr _ hnocr]
      rcases hph with h | h <;> rw [h] at hp' <;> simp only at hp'
      · rw [hp'.2.1, hp'.1]; rfl
      · rw [hp'.2.2.1, hp'.2.1]; rfl
    · simp only [List.dropLast_concat]; rw [hbare]; simpa using hnocr

/-- After a run in the plain or control phase, the octet that ends it. -/
theorem moved_stop (B : LB) (w : Bytes) (s sa : MS) (hinv : Inv0 B w sa)
    (hph : sa.phase = .plain ∨ sa.phase = .control) (hpe : sa.pos ≤ window B w sa)
    (hfx : sa.pos < window B w sa → ∀ x, w[sa.pos]? = some x → x ≠ bCR → x ≠ bLF →
      fieldByte x = false ∨ sa.phase = .control)
    (hp : s.pos ≤ sa.pos) (hmu : muM w sa ≤ muM w s)
    (hprog : muM w sa < muM w s ∨ sa.pos < window B w sa) :
    Moved B w s (stop w sa (window B w sa)) := by
  rcases stop_ref B w sa hinv hph hpe hfx with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨h1, h2, by omega, ?_⟩
    rcases hprog with h | h
    · omega
    · have := h5 h; omega
  · right; right
    exact ⟨h1, h2, by omega⟩

theorem phaseOk_plain_snoc (t : Bytes) (s : MS) (x : Http1Spec.Byte) (hp : s.phase = .plain)
    (hx : fieldByte x = true) (h : PhaseOk t s) : PhaseOk (t ++ [x]) s := by
  unfold PhaseOk at h ⊢
  rw [hp] at h ⊢
  exact ⟨by simp [h.1, hx], h.2.1, h.2.2⟩

theorem fieldByte_ne_lf (x : Http1Spec.Byte) (h : fieldByte x = true) : x ≠ bLF := by
  intro he; subst he; rw [fieldByte_lf] at h; cases h

/-- The scanner right after a CR read at `a`. -/
def crState (s : MS) (a : Nat) : MS := { s with pos := a + 1, phase := .cr, firstCr := a - s.line }

theorem window_ge (B : LB) (w : Bytes) (s : MS) : min (e0 B s) w.length ≤ window B w s := by
  rw [window_eq]; split <;> omega

/-- `advance` in the plain phase. -/
theorem adv_plain (B : LB) (hB : Shape B) (w : Bytes) (L : Nat) (hL : B.maxSection < 3 * L)
    (s : MS) (hinv : Inv B w s) (hlt : s.pos < window B w s) (hp : s.phase = .plain) :
    Moved B w s (advance B w L s (window B w s)) := by
  have hwl := window_le B w s
  have hncr : s.phase ≠ .cr := by rw [hp]; decide
  have hwp := window_pos B w s hncr
  unfold advance
  split
  rotate_left
  · rename_i h; rw [hp] at h; cases h
  · rename_i h; rw [hp] at h; cases h
  · rename_i h; rw [hp] at h; cases h
  dsimp only
  have hr := lead_bound fieldByte w s.pos (window B w s) hwl (by omega)
  generalize hrd : lead fieldByte (range w s.pos (window B w s)) = r at hr ⊢
  have hrun : Inv0 B w { s with pos := s.pos + r } := by
    refine inv0_run B w fieldByte fieldByte_ne_lf s hncr
      (fun x t hx h => phaseOk_plain_snoc t s x hp hx h) r ?_ ?_ hinv.1
    · intro j hj
      exact lead_mem fieldByte w s.pos (window B w s) j hwl (by rw [hrd]; exact hj)
    · intro j hj hi
      exact open_of_lt_window B w _ hi (by rw [hwp]; show s.pos + j < window B w s; omega)
  have hpa : ({ s with pos := s.pos + r } : MS).phase = .plain := hp
  by_cases hc : s.pos + r + 1 < window B w s ∧ octet w (s.pos + r) = 13 ∧
      octet w (s.pos + r + 1) = 10
  · rw [ite_t hc]
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨x, hx, hox⟩ := octet_eq_of w (s.pos + r) (by omega)
    obtain ⟨y, hy, hoy⟩ := octet_eq_of w (s.pos + r + 1) (by omega)
    rw [hox, toNat_13] at h2
    rw [hoy, toNat_10] at h3
    subst h2; subst h3
    have hopen := open_of_lt_window B w _ hrun (by rw [hwp]; show s.pos + r < window B w s; omega)
    have hc : Inv0 B w (crState s (s.pos + r)) := inv0_cr_step B w _ hrun (Or.inl hpa) hopen hx
    have hwc := window_ge B w (crState s (s.pos + r))
    have he0 : e0 B (crState s (s.pos + r)) = e0 B s := rfl
    have hws := window_ncr B w s hncr
    have hopen2 := open_of_lt_window B w _ hc (by
      show s.pos + r + 1 < _
      rw [he0] at hwc; omega)
    obtain ⟨ls, l, hctx⟩ := closeCtx_of B hB w L hL { s with pos := s.pos + r } _ hc rfl hopen2 hy
      (fun hs _ => by
        show s.pos + r + 1 + 1 ≤ s.sect + B.maxSection + 1
        rw [e0_limit B s (Or.inl hs)] at hws; omega)
      rfl rfl rfl (fun h => by
        have : s.bare = false := by
          have := hinv.1.2.1
          rw [abs_iff] at this
          obtain ⟨_, _, _, _, _, hph0, _, _⟩ := this
          unfold PhaseOk at hph0; rw [hp] at hph0; exact hph0.2.2
        simp [crState, this] at h)
      (fun _ h => h) rfl rfl rfl rfl rfl rfl rfl
    have hnb : s.bare = false := by
      have := hinv.1.2.1
      rw [abs_iff] at this
      obtain ⟨_, _, _, _, _, hph0, _, _⟩ := this
      unfold PhaseOk at hph0; rw [hp] at hph0; exact hph0.2.2
    refine moved_close B w L s _ _ ls l hctx (by simp) (by simp; omega)
      (by show s.pos ≤ s.pos + r + 1; omega) hrun (fun hb => by simp [hp] at hb) ?_
    simp only [length, hp, hnb]
    show s.pos + r - s.line = s.pos + r + 1 - 1 - s.line
    omega
  · rw [ite_f hc]
    rw [← hwp (s.pos + r)]
    refine moved_stop B w s { s with pos := s.pos + r } hrun (Or.inl hpa)
      (by rw [hwp]; show s.pos + r ≤ _; omega) ?_ (by show s.pos ≤ s.pos + r; omega) ?_ ?_
    · intro hlt2 x hx hxcr hxlf
      left
      rw [hwp] at hlt2
      obtain ⟨b, hb, hpb⟩ := lead_stop fieldByte w s.pos (window B w s) hwl
        (by rw [hrd]; exact hlt2)
      rw [hrd] at hb
      rw [hb] at hx
      cases hx
      exact hpb
    · unfold muM; simp [hp]; omega
    · by_cases hr0 : r = 0
      · right; rw [hwp]; show s.pos + r < _; omega
      · left; unfold muM; simp [hp]; omega

/-- `advance` in the control phase. -/
theorem adv_control (B : LB) (w : Bytes) (L : Nat) (s : MS) (hinv : Inv B w s)
    (hlt : s.pos < window B w s) (hp : s.phase = .control) :
    Moved B w s (advance B w L s (window B w s)) := by
  have hwl := window_le B w s
  have hncr : s.phase ≠ .cr := by rw [hp]; decide
  have hwp := window_pos B w s hncr
  unfold advance
  split
  · rename_i h; rw [hp] at h; cases h
  rotate_left
  · rename_i h; rw [hp] at h; cases h
  · rename_i h; rw [hp] at h; cases h
  dsimp only
  have hr := lead_bound (fun x => x != bCR && x != bLF) w s.pos (window B w s) hwl (by omega)
  generalize hrd : lead (fun x => x != bCR && x != bLF) (range w s.pos (window B w s)) = r at hr ⊢
  have hrun : Inv0 B w { s with pos := s.pos + r } := by
    refine inv0_run B w (fun x => x != bCR && x != bLF) (fun x h => by simp at h; exact h.2) s hncr
      (fun x t hx h => ?_) r ?_ ?_ hinv.1
    · unfold PhaseOk at h ⊢
      rw [hp] at h ⊢
      have hxc : x ≠ bCR := by simp at hx; exact hx.1
      refine ⟨?_, by simp [h.2.1], h.2.2⟩
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨h.1, fun he => hxc he.symm⟩
    · intro j hj
      exact lead_mem _ w s.pos (window B w s) j hwl (by rw [hrd]; exact hj)
    · intro j hj hi
      exact open_of_lt_window B w _ hi (by rw [hwp]; show s.pos + j < window B w s; omega)
  have hpa : ({ s with pos := s.pos + r } : MS).phase = .control := hp
  rw [← hwp (s.pos + r)]
  refine moved_stop B w s { s with pos := s.pos + r } hrun (Or.inr hpa)
    (by rw [hwp]; show s.pos + r ≤ _; omega) (fun _ _ _ _ _ => Or.inr hpa)
    (by show s.pos ≤ s.pos + r; omega) ?_ ?_
  · unfold muM; simp [hp]; omega
  · by_cases hr0 : r = 0
    · right; rw [hwp]; show s.pos + r < _; omega
    · left; unfold muM; simp [hp]; omega

theorem octet_13_iff (w : Bytes) (i : Nat) : octet w i = 13 ↔ w[i]? = some bCR := by
  unfold octet
  cases h : w[i]? with
  | none => simp
  | some x => simp [toNat_13]

theorem phaseOk_bare_snoc (t : Bytes) (s : MS) (x : Http1Spec.Byte) (hp : s.phase = .bare)
    (h : PhaseOk t s) : PhaseOk (t ++ [x]) s := by
  unfold PhaseOk at h ⊢
  rw [hp] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, List.mem_append_left _ h2, by rw [beforeCr_append _ _ h2]; exact h3,
    by rw [beforeCr_append _ _ h2]; exact h4⟩

theorem take_last (w : Bytes) (p : Nat) (hp : 1 ≤ p) (hpw : p ≤ w.length) :
    (w.take p).getLast? = w[p - 1]? := by
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_take, Nat.min_eq_left hpw]
  rw [List.getElem?_take, ite_t (by omega)]

theorem beforeCr_length_lt (t : Bytes) (h : bCR ∈ t) : (beforeCr t).length < t.length := by
  have := beforeCr_at t h
  rcases Nat.lt_or_ge (beforeCr t).length t.length with h1 | h1
  · exact h1
  · rw [List.getElem?_eq_none h1] at this; cases this

/-- A line whose first CR is its last octet ends with that CR. -/
theorem last_cr_of_first (t : Bytes) (h : bCR ∈ t) (hl : (beforeCr t).length + 1 = t.length) :
    t.getLast? = some bCR := by
  rw [List.getLast?_eq_getElem?, show t.length - 1 = (beforeCr t).length by omega]
  exact beforeCr_at t h

/-- `advance` in the phase after a bare CR. -/
theorem adv_bare (B : LB) (hB : Shape B) (w : Bytes) (L : Nat) (hL : B.maxSection < 3 * L)
    (s : MS) (hinv : Inv B w s) (hlt : s.pos < window B w s) (hp : s.phase = .bare) :
    Moved B w s (advance B w L s (window B w s)) := by
  have hwl := window_le B w s
  have hncr : s.phase ≠ .cr := by rw [hp]; decide
  have hwp := window_pos B w s hncr
  have hinv0 := hinv.1
  obtain ⟨hle, habs, _, _, _, _, _⟩ := hinv0
  rw [abs_iff] at habs
  obtain ⟨ls, t, hsplit, hpp, hl, hph0, hlso, hwo⟩ := habs
  have hph1 := hph0
  unfold PhaseOk at hph1
  rw [hp] at hph1
  obtain ⟨hba, hcrt, hfc, hdi⟩ := hph1
  have hlen := split_length _ _ _ hsplit
  have htl : (w.take s.pos).length = s.pos := by simp; omega
  rw [htl] at hl hlen
  have htpos : 1 ≤ t.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hcrt)
  unfold advance
  split
  · rename_i h; rw [hp] at h; cases h
  · rename_i h; rw [hp] at h; cases h
  · rename_i h; rw [hp] at h; cases h
  dsimp only
  have hr := lead_bound (· != bLF) w s.pos (window B w s) hwl (by omega)
  generalize hrd : lead (· != bLF) (range w s.pos (window B w s)) = r at hr ⊢
  have hrun : Inv0 B w { s with pos := s.pos + r } := by
    refine inv0_run B w (· != bLF) (fun x h => by simpa using h) s hncr
      (fun x t hx h => phaseOk_bare_snoc t s x hp h) r ?_ ?_ hinv.1
    · intro j hj
      exact lead_mem _ w s.pos (window B w s) j hwl (by rw [hrd]; exact hj)
    · intro j hj hi
      exact open_of_lt_window B w _ hi (by rw [hwp]; show s.pos + j < window B w s; omega)
  -- the transient state reads at least one octet
  have hr1 : (w.take s.pos).getLast? = some bCR → 1 ≤ r := by
    intro hlc
    obtain ⟨_, x, hx, hxlf, _⟩ := hinv.2 hp hlc
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      obtain ⟨b, hb, hpb⟩ := lead_stop (· != bLF) w s.pos (window B w s) hwl (by rw [hrd]; omega)
      rw [hrd, h0, Nat.add_zero, hx] at hb
      cases hb
      simp at hpb
      exact hxlf hpb
    · exact h0
  -- the unfinished line after the run
  have hsplita : split (w.take (s.pos + r)) = some (ls, t ++ range w s.pos (s.pos + r)) := by
    have : w.take (s.pos + r) = w.take s.pos ++ range w s.pos (s.pos + r) := by
      have := range_append w 0 s.pos (s.pos + r) (by omega) (by omega)
      simp only [range, List.drop_zero] at this
      rw [← this]
      rfl
    rw [this]
    apply split_append_run _ _ ls t hsplit
    intro hm
    have := (range_lead (· != bLF) w s.pos (window B w s) (by omega))
    rw [hrd] at this
    rw [this] at hm
    have := mem_takeWhile_imp' hm
    simp at this
  have hcra : bCR ∈ t ++ range w s.pos (s.pos + r) := List.mem_append_left _ hcrt
  have hlasta : (t ++ range w s.pos (s.pos + r)).getLast? = w[s.pos + r - 1]? :=
    last_t w _ ls _ hsplita (by omega) (List.ne_nil_of_mem hcra)
  have hdrop : 1 ≤ r → bCR ∈ (t ++ range w s.pos (s.pos + r)).dropLast := by
    intro h1
    have hne : range w s.pos (s.pos + r) ≠ [] := by
      intro he
      have := congrArg List.length he
      rw [range_length' w _ _ (by omega)] at this
      simp at this; omega
    rw [List.dropLast_append_of_ne_nil hne]
    exact List.mem_append_left _ hcrt
  -- the state after the CR the run may end with
  have hcrinv : 1 ≤ r → w[s.pos + r - 1]? = some bCR →
      Inv0 B w { s with pos := s.pos + r, phase := .cr } := by
    intro h1 h13
    refine inv0_same B w { s with pos := s.pos + r } _ hrun rfl rfl (fun _ h => h) rfl rfl rfl rfl
      rfl rfl rfl ?_ ?_
    · intro h1' h2'
      obtain ⟨_, w2, _⟩ := hwo (by rw [← hlso.2.1]; exact h1') h2'
      unfold startLength at w2 ⊢
      simp [hp] at w2 ⊢
      omega
    · intro ls' t' hs' _
      rw [hsplita] at hs'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs'
      obtain ⟨-, rfl⟩ := hs'
      exact ⟨by rw [hlasta, h13], by rw [beforeCr_append _ _ hcrt]; exact hfc,
        by rw [beforeCr_append _ _ hcrt]; exact hdi, by rw [hba]; simpa using (hdrop h1)⟩
  have hlastp : 1 ≤ s.pos := by omega
  by_cases hge : s.pos + r ≥ window B w s
  · rw [ite_t hge]
    have h1 : 1 ≤ r := by omega
    left
    by_cases h13 : octet w (s.pos + r - 1) = 13
    · rw [ite_t h13]
      rw [octet_13_iff] at h13
      refine ⟨rfl, ⟨hcrinv h1 h13, fun h => by simp at h⟩, by simp, ?_⟩
      unfold muM; simp; omega
    · rw [ite_f h13]
      refine ⟨rfl, ⟨hrun, fun _ hlc => ?_⟩, by simp, ?_⟩
      · exfalso; apply h13
        rw [octet_13_iff, ← take_last w (s.pos + r) (by omega) (by omega)]
        exact hlc
      · unfold muM; simp [hp]; omega
  · rw [ite_f hge]
    obtain ⟨b, hb, hpb⟩ := lead_stop (· != bLF) w s.pos (window B w s) hwl (by rw [hrd]; omega)
    rw [hrd] at hb
    have hblf : b = bLF := by simpa using hpb
    subst hblf
    by_cases h13 : octet w (s.pos + r - 1) = 13
    · rw [ite_t h13]
      rw [octet_13_iff] at h13
      have h1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · exfalso
          have hlc : (w.take s.pos).getLast? = some bCR := by
            rw [take_last w _ hlastp (by omega)]; rw [h0] at h13; simpa using h13
          obtain ⟨_, x, hx, hxlf, _⟩ := hinv.2 hp hlc
          rw [h0, Nat.add_zero, hx] at hb
          cases hb
          exact hxlf rfl
        · exact h0
      have hc := hcrinv h1 h13
      have hwc := window_ge B w { s with pos := s.pos + r, phase := .cr }
      have he0 : e0 B { s with pos := s.pos + r, phase := .cr } = e0 B s := rfl
      have hws := window_ncr B w s hncr
      have hopen := open_of_lt_window B w _ hc (by
        show s.pos + r < _
        rw [he0] at hwc; omega)
      obtain ⟨ls', l, hctx⟩ := closeCtx_of B hB w L hL { s with pos := s.pos + r } _ hc rfl hopen hb
        (fun hs _ => by
          show s.pos + r + 1 ≤ s.sect + B.maxSection + 1
          rw [e0_limit B s (Or.inl hs)] at hws; omega)
        rfl rfl rfl (fun _ => rfl) (fun _ h => h) rfl rfl rfl rfl rfl rfl rfl
      refine moved_close B w L s _ _ ls' l hctx (by show s.pos ≤ s.pos + r; omega)
        (by show s.pos + r ≤ _; omega) (by omega) hrun (fun _ _ => ?_) (by simp [length, hp, hba])
      -- the first CR is followed by an octet of the line
      show s.line + s.firstCr + 1 < s.pos + r
      have hfcl : s.firstCr < t.length := by
        rw [hfc]; exact beforeCr_length_lt t hcrt
      by_cases hend : s.line + s.firstCr + 1 = s.pos
      · have hlc : (w.take s.pos).getLast? = some bCR := by
          rw [take_last w _ hlastp (by omega), ← last_t w s.pos ls t hsplit hle
            (List.ne_nil_of_mem hcrt)]
          exact last_cr_of_first t hcrt (by rw [← hfc]; omega)
        have := hr1 hlc
        omega
      · omega
    · rw [ite_f h13]
      right; right
      refine ⟨rfl, ⟨hrun, open_of_lt_window B w _ hrun (by rw [hwp]; show s.pos + r < _; omega),
        hb, by simp [hp], ls, _, hsplita, ?_⟩, by simp⟩
      rw [hlasta]
      intro he
      exact h13 ((octet_13_iff w _).mpr he)

/-- `advance`, in whatever phase. -/
theorem adv_ref (B : LB) (hB : Shape B) (w : Bytes) (L : Nat) (hL : B.maxSection < 3 * L)
    (s : MS) (hinv : Inv B w s) (hlt : s.pos < window B w s) :
    Moved B w s (advance B w L s (window B w s)) := by
  cases hp : s.phase
  · exact adv_plain B hB w L hL s hinv hlt hp
  · exact adv_control B w L s hinv hlt hp
  · exact adv_cr B hB w L hL s hinv hlt hp
  · exact adv_bare B hB w L hL s hinv hlt hp

end Http1BridgeLinesModel

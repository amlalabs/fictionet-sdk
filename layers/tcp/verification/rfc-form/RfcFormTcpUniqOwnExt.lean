import RfcFormTcpCalls

import RfcFormTcpCalls.Bridge
/-! # Own extensions of a host log carry no received segment -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## Master extraction theorems from `HostCalls.form.Recoverable` -/

theorem subLog_append {Message : Type} (nm : Nat) (L₁ L₂ : List (HostEv Message)) :
    subLog nm (L₁ ++ L₂) = subLog nm L₁ ++ subLog nm L₂ := by
  induction L₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn m x => by_cases h : m = nm <;> simp [subLog, h, ih]
    | _ => simp [subLog, ih]

theorem names_append {Message : Type} (L₁ L₂ : List (HostEv Message)) :
    names (L₁ ++ L₂) = names L₁ ++ names L₂ := by
  induction L₁ with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [names, ih]

variable {settled : Nat → Nat → Prop}

theorem own_ext_no_received {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {L_pre : List (HostEv Message)} {ext : List (CallsEv Message)} {cs₂ : Nat → List (Inc Message)}
    (hR2 : HostReads cfgOf secret tolPpm cfg (L_pre ++ toHostLog ext) cs₂ cookies)
    (hown : ∀ e ∈ ext, (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).Own e)
    (nm : Nat) :
    ∀ e ∈ proj (entries ((subLog nm (toHostLog ext)).map Tagged.ev)),
      match e with | .received _ => False | _ => True := by
  intro ev hev
  obtain ⟨ent, hent, hev_eq⟩ := List.mem_filterMap.mp hev
  -- Trace `ent` back to some `x ∈ subLog nm (toHostLog ext)`.
  have hex_x : ∃ x ∈ subLog nm (toHostLog ext), x.ev = .entry ent ∨
      (∃ t s err, x.ev = .reset t s err ∧ ent = .optionReset t s.bytes err) ∨
      x.ev = .rebuilt ent := by
    have hgo : ∀ (xs : List (Tagged Message)), ent ∈ entries (xs.map Tagged.ev) →
        ∃ x ∈ xs, x.ev = .entry ent ∨
          (∃ t s err, x.ev = .reset t s err ∧ ent = .optionReset t s.bytes err) ∨
          x.ev = .rebuilt ent := by
      intro xs
      induction xs with
      | nil => intro h; cases h
      | cons x rest ih =>
        intro h
        cases hx : x.ev with
        | entry e0 =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inl hx⟩
          · obtain ⟨y, hy, hye⟩ := ih hr
            exact ⟨y, List.mem_cons_of_mem _ hy, hye⟩
        | dropped t s err =>
          simp only [List.map_cons, hx, entries] at h
          obtain ⟨y, hy, hye⟩ := ih h
          exact ⟨y, List.mem_cons_of_mem _ hy, hye⟩
        | reset t s err =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inr (Or.inl ⟨t, s, err, hx, rfl⟩)⟩
          · obtain ⟨y, hy, hye⟩ := ih hr
            exact ⟨y, List.mem_cons_of_mem _ hy, hye⟩
        | rebuilt e0 =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inr (Or.inr hx)⟩
          · obtain ⟨y, hy, hye⟩ := ih hr
            exact ⟨y, List.mem_cons_of_mem _ hy, hye⟩
    exact hgo _ hent
  obtain ⟨x, hx_sub, hx_ev⟩ := hex_x
  -- Show `HostEv.conn nm x ∈ toHostLog ext`.
  have hx_mem : HostEv.conn nm x ∈ toHostLog ext := by
    have hgo : ∀ (L : List (HostEv Message)), x ∈ subLog nm L → HostEv.conn nm x ∈ L := by
      intro L
      induction L with
      | nil => intro h; cases h
      | cons e rest ih =>
        intro h
        cases e with
        | conn m y =>
          by_cases hm : m = nm
          · subst hm
            simp only [subLog, ↓reduceIte, List.mem_cons] at h
            rcases h with rfl | hr
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hr)
          · simp only [subLog, hm, ↓reduceIte] at h
            exact List.mem_cons_of_mem _ (ih h)
        | _ => exact List.mem_cons_of_mem _ (ih h)
    exact hgo _ hx_sub
  -- Suppose `ev = .received r`.
  cases ev with
  | received r =>
    -- Then `ent = .received r m` (since `ShapeOk` rules out `.wire (.received r)` — wait,
    -- even simpler: `x` came from some `ce ∈ ext` with `ce.below = []`, and `HostReads` gives `TagOk`!).
    have hshape : ∀ e, (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).Own e →
        ∀ y, HostEv.conn nm y ∈ toHostLog [e] →
          y.below nm = [] := by
      intro e ho y hy
      cases e with
      | host he =>
        simp only [toHostLog, List.mem_singleton] at hy
        subst hy
        have hb : (CallsEv.host (HostEv.conn nm y)).below = [] := ho.1
        simp only [CallsEv.below, HostEv.below, List.map_eq_nil_iff] at hb
        exact hb
      | connRstOwe _ _ _ _ _ _ _ =>
        have hb := ho.1; simp [HostCalls.form, CallsEv.below] at hb
      | abortOwe _ _ _ _ _ | release _ _ _ =>
        have ha := ho.2; simp [HostCalls.form, CallsEv.above] at ha
      | keepAliveAbortOwe _ _ _ _ _ =>
        simp only [toHostLog, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with hy | hy | hy <;> cases hy <;> rfl
      | unsentSeg _ _ _ _ _ _ =>
        have hb := ho.1; simp [HostCalls.form, CallsEv.below] at hb
      | pathLimited _ _ _ _ _ _ _ =>
        have hb := ho.1; simp [HostCalls.form, CallsEv.below] at hb
      | queueReport nm' t' r' =>
        simp only [toHostLog, List.mem_singleton] at hy
        cases hy
        rfl
      | negativeAdvice nm' pair' t' =>
        simp only [toHostLog, List.mem_singleton] at hy
        cases hy
        rfl
      | _ => simp [toHostLog] at hy
    have belowNil : ∀ y, HostEv.conn nm y ∈ toHostLog ext → y.below nm = [] := by
      intro y hy
      have hfind : ∀ (es : List (CallsEv Message)), HostEv.conn nm y ∈ toHostLog es →
          (∀ e ∈ es, (HostCalls.form Message cfgOf secret tolPpm cfg cookies settled).Own e) →
          y.below nm = [] := by
        intro es
        induction es with
        | nil => intro h; cases h
        | cons e rest ih =>
          intro h ho
          have hsp : toHostLog (e :: rest) = toHostLog [e] ++ toHostLog rest := by
            rw [← List.singleton_append, toHostLog_append]
          rw [hsp, List.mem_append] at h
          rcases h with h1 | h2
          · exact hshape e (ho e List.mem_cons_self) y h1
          · exact ih h2 (fun e' he' => ho e' (List.mem_cons_of_mem _ he'))
      exact hfind ext hy hown
    have hbelow_nil : x.below nm = [] := belowNil x hx_mem
    -- From `hR2`, `x` satisfies `TagOk c.pair x` for some `c ∈ cs₂ nm`!
    have hnm_in : nm ∈ names (L_pre ++ toHostLog ext) := by
      have hgo : ∀ (L : List (HostEv Message)), HostEv.conn nm x ∈ L → nm ∈ names L := by
        intro L
        induction L with
        | nil => intro h; cases h
        | cons e rest ih =>
          intro h
          rcases List.mem_cons.mp h with rfl | hr
          · exact List.mem_cons_self
          · cases e <;> simp [names, ih hr]
      exact hgo _ (List.mem_append_right _ hx_mem)
    have hrec2 := hR2.1 nm hnm_in
    have hx_sub2 : x ∈ subLog nm (L_pre ++ toHostLog ext) := by
      rw [subLog_append]; exact List.mem_append_right _ hx_sub
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx_sub2
    obtain ⟨c, hc_at, htag⟩ := hrec2.2.2.2.2.2.2.2.1 k x hk
    -- Now check `ent`: `Entry.event? ent = some (.received r)` means `ent = .received r m` or `ent = .wire (.received r)`.
    rcases hx_ev with hx_ent | ⟨_, _, _, _, hent_opt⟩ | hx_reb
    · cases ent with
      | received r' m =>
        simp only [Entry.event?, Option.some.injEq, Event.received.injEq] at hev_eq
        subst hev_eq
        have hpair : x.pair = some c.pair := htag.2.1 (by simp [hx_ent, Ev.addressed])
        simp [Tagged.below, hx_ent, Ev.below, hpair] at hbelow_nil
      | wire w =>
        -- `ShapeOk` on `c` forbids `.wire (.received r)`!
        simp only [Entry.event?, Option.some.injEq] at hev_eq
        subst hev_eq
        have hc_mem : c ∈ cs₂ nm := incAt_mem _ _ _ hc_at
        obtain ⟨_, _, _, htr_c⟩ := hrec2.2.2.2.2.2.2.2.2 c hc_mem
        -- Show `Ev.entry (.wire (.received r)) ∈ c.own` (hence `.wire (.received r) ∈ entries c.log`)!
        have hev_in_own : Ev.entry (Entry.wire (.received r)) ∈ c.own := by
          have hfl := hrec2.2.2.2.2.2.1
          -- `x.ev` is at index `k` of `(subLog nm ...).map Tagged.ev = (cs₂ nm).map own |>.flatten`,
          -- and `incAt (cs₂ nm) k = some c`, so `x.ev ∈ c.own`!
          have hgo_inc : ∀ (cs : List (Inc Message)) (j : Nat) (e : Ev Message),
              ((cs.map fun d => d.own).flatten)[j]? = some e → incAt cs j = some c → e ∈ c.own := by
            intro cs
            induction cs with
            | nil => intro _ _ _ h; cases h
            | cons d rest ih =>
              intro j e hj hat
              simp only [incAt] at hat
              simp only [List.map_cons, List.flatten_cons] at hj
              by_cases hlt : j < d.own.length
              · simp only [hlt, ↓reduceIte, Option.some.injEq] at hat
                subst hat
                rw [List.getElem?_append_left hlt] at hj
                exact List.mem_of_getElem? hj
              · simp only [hlt, ↓reduceIte] at hat
                rw [List.getElem?_append_right (by omega)] at hj
                exact ih (j - d.own.length) e hj hat
          have hget_ev : ((cs₂ nm).map fun d => d.own).flatten[k]? = some x.ev := by
            rw [← hfl, List.getElem?_map, hk]; rfl
          rw [← hx_ent]
          exact hgo_inc (cs₂ nm) k x.ev hget_ev hc_at
        have hent_in : Entry.wire (.received r) ∈ entries c.log := by
          unfold Conn.log
          rw [entries_append]
          apply List.mem_append_right
          have hgo_ent : ∀ (l : List (Ev Message)), Ev.entry (Entry.wire (.received r)) ∈ l →
              Entry.wire (.received r) ∈ entries l := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons a r' ih =>
              intro h
              rcases List.mem_cons.mp h with rfl | hr
              · exact List.mem_cons_self
              · cases a <;> simp [entries, ih hr]
          exact hgo_ent c.own hev_in_own
        exact htr_c.1 _ hent_in
      | user _ uc => cases uc <;> simp [Entry.event?] at hev_eq
      | _ => simp [Entry.event?] at hev_eq
    · rw [hent_opt] at hev_eq; simp [Entry.event?] at hev_eq
    · -- A rebuilt <SYN> is followed, two events on, by the <ACK> it is rebuilt
      -- from (`CookieOpensOk`), which takes a segment from below.
      cases ent with
      | received r' m =>
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx_mem
        have hfull : (L_pre ++ toHostLog ext)[L_pre.length + j]? = some (.conn nm x) := by
          rw [List.getElem?_append_right (by omega)]
          simpa using hj
        obtain ⟨p, _, _, _, _, y, my, _, _, _, _, _, _, _, _, hy2, _⟩ :=
          hR2.2.cookieOpensOk.1 _ nm x r' m hfull hx_reb
        have hy2' : (toHostLog ext)[j + 2]? =
            some (.conn nm ⟨some p, none, .entry (.received y my)⟩) := by
          rw [show L_pre.length + j + 2 = L_pre.length + (j + 2) by omega,
            List.getElem?_append_right (by omega)] at hy2
          simpa using hy2
        have hb := belowNil _ (List.mem_of_getElem? hy2')
        simp [Tagged.below, Ev.below] at hb
      | wire w =>
        -- `ShapeOk` on `c` forbids `.wire (.received r)`!
        simp only [Entry.event?, Option.some.injEq] at hev_eq
        subst hev_eq
        have hc_mem : c ∈ cs₂ nm := incAt_mem _ _ _ hc_at
        obtain ⟨_, _, _, htr_c⟩ := hrec2.2.2.2.2.2.2.2.2 c hc_mem
        -- Show `Ev.entry (.wire (.received r)) ∈ c.own` (hence `.wire (.received r) ∈ entries c.log`)!
        have hev_in_own : Ev.rebuilt (Entry.wire (.received r)) ∈ c.own := by
          have hfl := hrec2.2.2.2.2.2.1
          -- `x.ev` is at index `k` of `(subLog nm ...).map Tagged.ev = (cs₂ nm).map own |>.flatten`,
          -- and `incAt (cs₂ nm) k = some c`, so `x.ev ∈ c.own`!
          have hgo_inc : ∀ (cs : List (Inc Message)) (j : Nat) (e : Ev Message),
              ((cs.map fun d => d.own).flatten)[j]? = some e → incAt cs j = some c → e ∈ c.own := by
            intro cs
            induction cs with
            | nil => intro _ _ _ h; cases h
            | cons d rest ih =>
              intro j e hj hat
              simp only [incAt] at hat
              simp only [List.map_cons, List.flatten_cons] at hj
              by_cases hlt : j < d.own.length
              · simp only [hlt, ↓reduceIte, Option.some.injEq] at hat
                subst hat
                rw [List.getElem?_append_left hlt] at hj
                exact List.mem_of_getElem? hj
              · simp only [hlt, ↓reduceIte] at hat
                rw [List.getElem?_append_right (by omega)] at hj
                exact ih (j - d.own.length) e hj hat
          have hget_ev : ((cs₂ nm).map fun d => d.own).flatten[k]? = some x.ev := by
            rw [← hfl, List.getElem?_map, hk]; rfl
          rw [← hx_reb]
          exact hgo_inc (cs₂ nm) k x.ev hget_ev hc_at
        have hent_in : Entry.wire (.received r) ∈ entries c.log := by
          unfold Conn.log
          rw [entries_append]
          apply List.mem_append_right
          have hgo_ent : ∀ (l : List (Ev Message)), Ev.rebuilt (Entry.wire (.received r)) ∈ l →
              Entry.wire (.received r) ∈ entries l := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons a r' ih =>
              intro h
              rcases List.mem_cons.mp h with rfl | hr
              · exact List.mem_cons_self
              · cases a <;> simp [entries, ih hr]
          exact hgo_ent c.own hev_in_own
        exact htr_c.1 _ hent_in
      | user _ uc => cases uc <;> simp [Entry.event?] at hev_eq
      | _ => simp [Entry.event?] at hev_eq
  | _ => trivial

end Uniq
end HostCalls
end TcpProtoSpec
